(*
 * Copyright (c) 2026 Apple Inc. All rights reserved.
 * Copyright (c) 1986-2026 University of Cambridge,
 *   Technische Universitaet Muenchen, and contributors.
 *
 * Parts of this file are derived from src/Pure/thm.ML.
 *
 * SPDX-License-Identifier: BSD-3-Clause
 *)

(*  Title:      Pure/derived_resolution.ML

Untrusted derivation for assumption and flex-flex resolution.  For
bicomposition the kernel checks the unifier and constructs the resolvent
directly.
*)

signature DERIVED_RESOLUTION =
sig
  val derive: Thm.derivation_args -> thm
end;

structure Derived_Resolution: DERIVED_RESOLUTION =
struct

exception DERIVE of string;


(** basics **)

fun eq_tpairs ((t, u), (t', u')) = t aconv t' andalso u aconv u';

fun cterm_of context t = Thm.global_cterm_of (Context.theory_of context) t;
fun ctyp_of context T = Thm.global_ctyp_of (Context.theory_of context) T;


(** beta equality for terms **)

val beta = Thm.beta_conversion true;

(** certified instantiation from the untrusted env **)

(* Thm.instantiate_beta contracts redexes created at heads of applications.
   Callers normalise the remaining parts. *)
fun instantiate context env th =
  let
    val tyenv = Envir.type_env env;
    val tenv = Envir.term_env env;
    val normT = Envir.norm_type tyenv;
    val ts = Thm.prop_of th :: Thm.terms_of_tpairs (Thm.tpairs_of th);
    val instT =
      if Vartab.is_empty tyenv then []
      else
        fold Term.add_tvars ts [] |> map_filter (fn v as (xi, _) =>
          if Vartab.defined tyenv xi then SOME (v, ctyp_of context (normT (TVar v))) else NONE);
    val inst =
      fold Term.add_vars ts [] |> map_filter (fn (xi, T) =>
        if Vartab.defined tenv xi then
          SOME ((xi, normT T), cterm_of context (Envir.norm_term env (Var (xi, T))))
        else NONE);
  in
    if null instT andalso null inst then th
    else Thm.instantiate_beta (TVars.make instT, Vars.make inst) th
  end;

(** equations from flex-flex pairs **)

(* the common (outermost) binders of a closed pair *)
fun binders (Abs (_, T, b), Abs (_, T', b')) =
      if T <> T' then [] else T :: binders (b, b')
  | binders _ = [];

(* dependent_binders: for each binder, whether at least one side depends on it *)
fun dependent_binders (l, r) =
  let
    val Ts = binders (l, r);
    val n = length Ts;
    fun body 0 t = t
      | body j (Abs (_, _, b)) = body (j - 1) b
      | body _ t = t;
    val (bl, br) = (body n l, body n r);
    fun used k = Term.loose_bvar1 (bl, k) orelse Term.loose_bvar1 (br, k);
  in map_index (fn (j, _) => used (n - 1 - j)) Ts end;

(* drop_vacuous: drop the binders neither side depends on.  derive_eq attempts to look
   up for each disagreement pair the expected flex-flex pair it corresponds to.
   The two can only be compared after removing vacuous binders: Unify stores a pair
   under the binders clean_ffpair keeps, or under all of them, while derive_eq uses
   all enclosing binders of a disagreement pair. *)
fun drop_vacuous deps (l, r) =
  let
    fun body (d :: ds) (Abs (x, T, b)) (Abs (_, _, b')) =
          let val (c, c') = body ds b b' in
            if d then (Abs (x, T, c), Abs (x, T, c'))
            else (Term.incr_boundvars ~1 c, Term.incr_boundvars ~1 c')
          end
      | body _ b b' = (b, b');
  in body deps l r end;

(* the expected flex-flex pairs, each as an assumed equation and with the vacuous binders
   dropped *)
type tpair_eq = {deps: bool list, nonvacuous: term * term, thm: thm};

fun tpair_eqs context pairs : tpair_eq list =
  pairs |> map (fn pair =>
    let val deps = dependent_binders pair in
      {deps = deps, nonvacuous = drop_vacuous deps pair,
       thm = Thm.assume_tpair (cterm_of context (Logic.mk_equals pair))}
    end);


(* |- s == t for eta-equal s, t *)
fun eta_eq cs ct =
  if Thm.term_of cs aconv Thm.term_of ct then Thm.reflexive cs
  else
    Thm.transitive (Thm.eta_conversion cs) (Thm.symmetric (Thm.eta_conversion ct))
      handle THM _ => raise DERIVE "eta_eq";

(* thE: |- (%ys. s0) == (%ys. t0); both sides are closed; deps: for each binder in ys
   (outermost first), whether it is non-vacuous; xs: frees for the non-vacuous binders.
   Instantiate ys (with xs at the non-vacuous binders, fresh frees at the others) and
   beta-reduce, yielding: |- s == t where s is the term of cs. *)
fun instance thE deps xs cs =
  let
    fun frees [] _ = []
      | frees (_ :: deps') cl =
          let val (cy, cb) = Thm.dest_abs_global cl in cy :: frees deps' cb end;
    (* a non-vacuous binder gets the next of xs, a vacuous one a fresh free *)
    fun args (true :: deps') (_ :: ys) (x :: xs') = x :: args deps' ys xs'
      | args (false :: deps') (y :: ys) xs' = y :: args deps' ys xs'
      | args [] _ [] = []
      | args _ _ _ = raise DERIVE "arity";
    val th1 =
      fold (fn x => fn th => Thm.combination th (Thm.reflexive x))
        (args deps (frees deps (Thm.lhs_of thE)) xs) thE;
    val th2 =
      Thm.transitive (Thm.symmetric (beta (Thm.lhs_of th1)))
        (Thm.transitive th1 (beta (Thm.rhs_of th1)));
  in Thm.transitive (eta_eq cs (Thm.lhs_of th2)) th2 end;

(* conversion of cs to |- s == t' with t' alpha-eta-equal to the target t.  Equal parts
   are decomposed by congruence down to the disagreements.  A disagreement pair with a
   flex left side, closed over the frees of the enclosing non-vacuous binders, is looked
   up in eqs (in either orientation).  If it's not found, it is assumed as a new flex-flex
   pair (fallback), weakening the theorem. *)
fun derive_eq context eqs t cs =
  let
    (* cfs: the frees of the enclosing binders, innermost first *)
    fun closed cfs (s, t) = fold (fn cx => apply2 (Term.lambda (Thm.term_of cx))) cfs (s, t);
    fun lookup cfs t cs =
      let val s = Thm.term_of cs in
        if null eqs orelse not (is_Var (Term.head_of s)) then NONE
        else
          let
            (* s is no abstraction: exactly the binders of cfs are common to both sides *)
            val c = closed cfs (s, t);
            val deps = dependent_binders c;
            val c' = drop_vacuous deps c;
            val xs = map_filter (fn (d, x) => if d then SOME x else NONE) (deps ~~ rev cfs);
            fun eq (s, t) (r, r') = Envir.aeconv (s, r) andalso Envir.aeconv (t, r');
            fun try ({deps = deps', nonvacuous, thm}: tpair_eq) =
              (if eq c' nonvacuous then SOME (instance thm deps' xs cs)
               else if eq (swap c') nonvacuous then
                 SOME (instance (Thm.symmetric thm) deps' xs cs)
               else NONE)
              handle DERIVE _ => NONE | THM _ => NONE | CTERM _ => NONE | TERM _ => NONE;
          in get_first try eqs end
      end;
    fun fallback cfs t cs =
      let
        val c = closed cfs (Thm.term_of cs, t);
        val thE = Thm.assume_tpair (cterm_of context (Logic.mk_equals c));
        val deps = map (K true) (binders c);
      in
        if length deps = length cfs then instance thE deps (rev cfs) cs
        else raise DERIVE "fallback binders"
      end;
    (* binders are opened with frees named by variant: variants of the bound names, fresh
       for names (defined at the end), which holds the free names of both sides.  That is
       enough for Thm.abstract_rule: the flex-flex pairs of a derived equation only contain
       frees of the two sides *)
    fun variant x = Name.variant (if x = "" then "x" else x);
    fun deq cfs names t cs =
      let val s = Thm.term_of cs in
        if s aconv t then Thm.reflexive cs
        else
          (case lookup cfs t cs of
            SOME th => th
          | NONE =>
              (case (s, t) of
                (Abs (x, T, _), Abs (_, U, b)) =>
                  if T <> U then fallback cfs t cs
                  else
                    let
                      val (y, names') = variant x names;
                      val (cy, cb) = Thm.dest_abs_fresh y cs;
                    in
                      Thm.abstract_rule x cy
                        (deq (cy :: cfs) names' (Term.subst_bound (Free (y, T), b)) cb)
                    end
              | (Abs (x, T, _), _) =>
                  (* eta-expand the target; its exact form does not matter *)
                  deq cfs names (Abs (x, T, Term.incr_boundvars 1 t $ Bound 0)) cs
              | (_, Abs (x, U, _)) =>
                  let
                    val y = #1 (variant x names);
                    val cy = cterm_of context (Free (y, U));
                    val cs' = Thm.lambda cy (Thm.apply cs cy);
                  in Thm.transitive (eta_eq cs cs') (deq cfs names t cs') end
              | _ =>
                  if Envir.aeconv (s, t) then Thm.eta_conversion cs
                  else
                    let val (h, ss) = strip_comb s and (h', ts) = strip_comb t in
                      if (is_Const h orelse is_Free h) andalso h aconv h'
                        andalso length ss = length ts
                      then comb cfs names t cs
                      else fallback cfs t cs
                    end))
      end
    and comb cfs names (f $ a) cs =
          let val (cf, ca) = Thm.dest_comb cs
          in Thm.combination (comb cfs names f cf) (deq cfs names a ca) end
      | comb _ _ _ cs = Thm.reflexive cs;
    val names =
      Name.build_context
        (Term.declare_free_names (Thm.term_of cs) #> Term.declare_free_names t);
  in deq [] names t cs end;

(* |- a == b for an extra flex-flex pair a =?= b of th (typically an instantiated
   pair inherited from rule or state, which Unify.unifiers simplified further):
   derive_eq between the beta-normal forms of a and b, using the expected pairs *)
fun derive_pair context eqs (a, b) =
  let
    val ea = beta (cterm_of context a) and eb = beta (cterm_of context b);
    val e = derive_eq context eqs (Thm.term_of (Thm.rhs_of eb)) (Thm.rhs_of ea);
    (* the right side of e is only alpha-eta-equal to that of eb *)
    val e' = Thm.transitive e (eta_eq (Thm.rhs_of e) (Thm.rhs_of eb));
  in Thm.transitive ea (Thm.transitive e' (Thm.symmetric eb)) end;

(* make the flex-flex pairs of th the list target: discharge the extra ones by derive_pair,
   then restore the order by cutting every expected pair with its own assumption (cut_tpair
   puts the pairs of its first argument first).  If that does not succeed (the kernel's
   list can contain a pair twice, when two pairs become equal after normalisation, but
   cut_tpair merges equal pairs), th keeps the pairs it has. *)
fun fix_tpairs context eqs target th =
  if eq_list eq_tpairs (Thm.tpairs_of th, target) then th
  else
    let
      val extra = filter_out (member eq_tpairs target) (Thm.tpairs_of th);
      val th1 = fold (fn p => Thm.cut_tpair (derive_pair context eqs p)) extra th;
    in
      if eq_list eq_tpairs (Thm.tpairs_of th1, target) then th1
      else fold (fn {thm, ...} => Thm.cut_tpair thm) (rev eqs) th1
    end;

(* rename to use the bound names of target (potentially after beta); or th unchanged *)
fun finish target th =
  if Thm.prop_of th aconv target then Thm.renamed_prop target th
  else
    let val th' = Thm.normalise th in
      if Thm.prop_of th' aconv target then Thm.renamed_prop target th' else th
    end;


(** targets for derive_eq **)

(* t with its conclusion (after the outer parameters and nasms assumptions; all
   assumptions if nasms = ~1) replaced by its j-th assumption (j >= 1) *)
fun concl_to_asm nasms j t =
  let
    fun params ((all as Const ("Pure.all", _)) $ Abs (x, T, b)) = all $ Abs (x, T, params b)
      | params t = imps nasms [] t
    and imps n hs (Const ("Pure.imp", _) $ A $ B) =
          if n <> 0 then Logic.mk_implies (A, imps (n - 1) (A :: hs) B) else nth (rev hs) (j - 1)
      | imps _ hs _ = nth (rev hs) (j - 1);
  in params t end;

(* premise i replaced by f of it *)
fun replace_prem i f t =
  let val (A, B) = Logic.dest_implies t in
    if i = 1 then Logic.mk_implies (f A, B)
    else Logic.mk_implies (A, replace_prem (i - 1) f B)
  end;


fun derive_assumption ({context, state, n, Bs, C, env, tpairs}: Thm.assumption_args) =
  let
    val i = length Bs + 1;
    val empty = Envir.is_empty env;
    val normt = Envir.norm_term env;
    val target = if empty then Logic.list_implies (Bs, C) else normt (Logic.list_implies (Bs, C));
    val ntpairs = if empty then tpairs else map (apply2 normt) tpairs;
    val eqs = tpair_eqs context ntpairs;
    (* assumption n of subgoal i alpha-eta-equal to its conclusion *)
    fun aligned st =
      let val (close, asms, concl) = Logic.assum_problems (~1, Logic.nth_prem (i, Thm.prop_of st))
      in Envir.aeconv (close (nth asms (n - 1)), close concl) end;
    val state_inst = if empty then state else instantiate context env state |> Thm.normalise;
    val state_norm = if aligned state_inst then state_inst else Thm.normalise state_inst;
    val state_aligned =
      if aligned state_norm then state_norm
      else
        let val prop = Thm.prop_of state_norm in
          Thm.equal_elim
            (derive_eq context eqs (replace_prem i (concl_to_asm ~1 n) prop)
              (Thm.cprop_of state_norm))
            state_norm
        end;
  in
    Thm.eq_assumption i state_aligned
    |> fix_tpairs context eqs ntpairs
    |> Thm.adjust_maxidx_thm (Envir.maxidx_of env)
    |> finish target
  end;

fun derive_flexflex ({context, th, env}: Thm.flexflex_args) =
  let
    val normt = Envir.norm_term env;
    val tpairs' = Thm.tpairs_of th |> map (apply2 normt) |> filter_out (op aconv);
    val prop' = normt (Thm.prop_of th);
    val eqs = tpair_eqs context tpairs';
  in
    instantiate context env th
    |> Thm.normalise
    |> fix_tpairs context eqs tpairs'
    |> Thm.adjust_maxidx_thm
        (fold Term.maxidx_term (Thm.terms_of_tpairs tpairs') (Term.maxidx_of_term prop'))
    |> finish prop'
  end;


fun derive (Thm.Assumption args) = derive_assumption args
  | derive (Thm.Flexflex args) = derive_flexflex args;

end;
