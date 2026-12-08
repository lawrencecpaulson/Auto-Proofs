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

Untrusted derivation of the results of Thm.bicompose, Thm.assumption and
Thm.flexflex_rule when unifiers do not come from the trusted lifted first-order
unifier.

Theorems are rebuilt as follows:

  1. normalise and certify the ranges of the environment;
  2. instantiate rule and state with the environment (Thm.instantiate_beta),
     renaming the rule's Vars that occur only in the new premises as
     Thm.bicompose does (rename_bvars); beta-normalise where the kernel does
     (Thm.beta_conversion);
  3. where the main pair is not yet alpha-eta-equal, rewrite the rule
     (Thm.equal_elim) with an equation derived by congruence, closing the
     disagreements with the flex-flex pairs (Thm.assume_tpair) or by eta;
  4. compose with the kernel's own bicompose with the trivial unifier
     (Thm.bicompose_unifier Thm.Trivial), which accepts only alpha-eta-equal
     main pairs, or with Thm.eq_assumption;
  5. adjust flex-flex pairs to match the kernel's (Thm.cut_tpair), set maxidx
     (Thm.adjust_maxidx_thm) and bound names (Thm.renamed_prop).
*)

(*The few conversions needed below are built directly from Thm primitives.
  This keeps the derivation independent of Conv, which is loaded after Drule.*)
structure Resolution_Conv =
struct
val all_conv = Thm.reflexive;

fun combination_conv cv1 cv2 ct =
  let val (f, x) = Thm.dest_comb ct
  in Thm.combination (cv1 f) (cv2 x) end;
fun arg_conv cv = combination_conv all_conv cv;

fun implies_conv cv1 cv2 ct =
  combination_conv (arg_conv cv1) cv2 ct;
fun implies_concl_conv cv = arg_conv cv;

fun implies_cong ct thA thB =
  let val cimp = Thm.dest_fun (Thm.dest_fun ct)
  in Thm.combination (Thm.combination (Thm.reflexive cimp) thA) thB end;

fun prems_conv 0 _ ct = all_conv ct
  | prems_conv n cv ct =
      (case try Thm.dest_implies ct of
        NONE => all_conv ct
      | SOME (A, B) => implies_cong ct (cv A) (prems_conv (n - 1) cv B));

fun concl_conv 0 cv ct = cv ct
  | concl_conv n cv ct =
      (case try Thm.dest_implies ct of
        NONE => cv ct
      | SOME (A, B) => implies_cong ct (all_conv A) (concl_conv (n - 1) cv B));

fun fconv_rule cv th =
  let val eq = cv (Thm.cprop_of th)
  in if Thm.is_reflexive eq then th else Thm.equal_elim eq th end;
end;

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


(** beta-normalisation of parts of a theorem **)

val beta = Thm.beta_conversion true;

(* premise i *)
fun prem_conv i cv =
  Resolution_Conv.concl_conv (i - 1)
    (Resolution_Conv.implies_conv cv Resolution_Conv.all_conv);

(* below parameters and the first n assumptions, like norm_term_skip *)
fun skip_conv 0 cv ct = cv ct
  | skip_conv n cv ct =
      (case Thm.term_of ct of
        Const ("Pure.all", _) $ Abs (x, _, _) =>
          let val (cy, cb) = Thm.dest_abs_global (Thm.dest_arg ct)
          in Resolution_Conv.arg_conv (K (Thm.abstract_rule x cy (skip_conv n cv cb))) ct end
      | Const ("Pure.imp", _) $ _ $ _ =>
          Resolution_Conv.implies_concl_conv (skip_conv (n - 1) cv) ct
      | _ => cv ct);

val beta_fix = Resolution_Conv.fconv_rule beta;
fun beta_concl n = Resolution_Conv.fconv_rule (Resolution_Conv.concl_conv n beta);
fun beta_prem i = Resolution_Conv.fconv_rule (prem_conv i beta);
fun beta_prems m skip = Resolution_Conv.fconv_rule (Resolution_Conv.prems_conv m (skip_conv skip beta));


(** certified instantiation from the untrusted env **)

(* Instantiate env (and the renaming rho of the rule Vars that occur only in the new
   premises) on the variables of th.  Thm.instantiate_beta only contracts redexes that the
   instantiation creates at the heads of applications.  Callers of this function are
   responsible for normalising the remaining parts. *)
fun instantiate context env rho th =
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
      fold Term.add_vars ts [] |> map_filter (fn (xi as (_, i), T) =>
        if Vartab.defined tenv xi then
          SOME ((xi, normT T), cterm_of context (Envir.norm_term env (Var (xi, T))))
        else
          (case AList.lookup (op =) rho xi of
            SOME y => SOME ((xi, normT T), cterm_of context (Var ((y, i), normT T)))
          | NONE => NONE));
  in
    if null instT andalso null inst then th
    else Thm.instantiate_beta (TVars.make instT, Vars.make inst) th
  end;

(* the renaming of rule Vars by rename_bvars (thm.ML), read off the premises As0
   against their renamed copy *)
fun var_renaming As0 As1 =
  let
    fun walk (Var (xi, _)) (Var ((y, _), _)) acc = if #1 xi = y then acc else (xi, y) :: acc
      | walk (t $ u) (t' $ u') acc = walk u u' (walk t t' acc)
      | walk (Abs (_, _, b)) (Abs (_, _, b')) acc = walk b b' acc
      | walk _ _ acc = acc;
  in distinct (op =) (fold2 walk As0 As1 []) end;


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
          Resolution_Conv.combination_conv (comb cfs names f) (deq cfs names a) cs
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
    let val th' = beta_fix th in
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

(* the conclusion after n premises replaced by B *)
fun replace_concl 0 B _ = B
  | replace_concl n B t =
      let val (A, t') = Logic.dest_implies t
      in Logic.mk_implies (A, replace_concl (n - 1) B t') end;

(* premise i replaced by f of it *)
fun replace_prem i f t =
  let val (A, B) = Logic.dest_implies t in
    if i = 1 then Logic.mk_implies (f A, B)
    else Logic.mk_implies (A, replace_prem (i - 1) f B)
  end;


(** the derivations **)

(* the kernel's norm_term_skip (not exported by Thm) *)
fun norm_term_skip env 0 t = Envir.norm_term env t
  | norm_term_skip env n (Const ("Pure.all", _) $ Abs (a, T, t)) =
      let val T' = Envir.norm_type (Envir.type_env env) T
      in Logic.all_const T' $ Abs (a, T', norm_term_skip env n t) end
  | norm_term_skip env n (Const ("Pure.imp", _) $ A $ B) =
      Logic.mk_implies (A, norm_term_skip env (n - 1) B)
  | norm_term_skip _ _ _ = raise DERIVE "norm_term_skip";

(* the flex-flex pairs and the proposition of the kernel's resolvent (addth in Thm.bicompose) *)
fun res_target env smax lifted nlift (Bs, As, C) tpairs =
  if Envir.is_empty env then (tpairs, Logic.list_implies (Bs @ As, C))
  else
    let
      val normt = Envir.norm_term env;
      val ntpairs = map (apply2 normt) tpairs;
    in
      if Envir.above env smax then
        (ntpairs,
          Logic.list_implies (Bs @ map (if lifted then norm_term_skip env nlift else normt) As, C))
      else (ntpairs, Logic.list_implies (map normt (Bs @ As), normt C))
    end;

(* the first result of Thm.bicompose after skip results, with the trivial unifier *)
fun compose opt_ctxt {flatten, eres, skip} (rule, nsubgoal) i state =
  (case
    Seq.pull (#2 (Seq.chop skip
      (Thm.bicompose_unifier Thm.Trivial opt_ctxt
        {flatten = flatten, match = false, incremented = true} (eres, rule, nsubgoal) i state))) of
    SOME (th, _) => th
  | NONE => raise DERIVE "compose");

fun derive_res ({context, opt_ctxt, flatten, match, lifted, eres, state, orule, nsubgoal,
    nlift, smax, Bs, C, As0, As, oldAs, n, env, tpairs}: Thm.res_args) =
  let
    val i = length Bs + 1;
    val empty = Envir.is_empty env;
    val above = Envir.above env smax;
    (* matching (match = true) must not instantiate the state *)
    val _ = if match andalso not above then raise DERIVE "match" else ();
    val (ntpairs, target) = res_target env smax lifted nlift (Bs, As, C) tpairs;
    val eqs = tpair_eqs context ntpairs;

    (* 1, 2: instantiate rule and state; beta-normalise where the kernel does *)
    val rho = var_renaming As0 oldAs;
    val rule_inst =
      if empty andalso null rho then orule
      else
        instantiate context env rho orule
        |> not empty ? beta_prems nsubgoal
            (if lifted andalso above then nlift + (if eres then 1 else 0) else 0);
    val state_inst =
      if empty orelse above then state
      else instantiate context env [] state |> beta_fix;

    (* 3: align the main pairs: the conclusion of the rule with subgoal i; for eres, also the
       conclusion of the major premise with its assumption n *)
    fun aligned rule state =
      let
        val prop = Thm.prop_of rule;
        val ok_B =
          Envir.aeconv (#2 (Logic.strip_prems (nsubgoal, [], prop)),
            Logic.nth_prem (i, Thm.prop_of state));
        val ok_A =
          not eres orelse
            let
              val (close, asms, concl) = Logic.assum_problems (nlift + 1, Logic.nth_prem (1, prop))
            in Envir.aeconv (close (nth asms (n - 1)), close concl) end;
      in (ok_B, ok_A) end;
    val (rule_norm, state_norm, (ok_B, ok_A)) =
      (case aligned rule_inst state_inst of
        (true, true) => (rule_inst, state_inst, (true, true))
      | _ =>
          let
            val rule' = rule_inst |> beta_concl nsubgoal |> eres ? beta_prem 1;
            val state' = beta_prem i state_inst;
          in (rule', state', aligned rule' state') end);
    val rule_aligned =
      if ok_B andalso ok_A then rule_norm
      else
        let
          val prop = Thm.prop_of rule_norm;
          val t1 =
            if ok_B then prop
            else replace_concl nsubgoal (Logic.nth_prem (i, Thm.prop_of state_norm)) prop;
          val t2 = if ok_A then t1 else replace_prem 1 (concl_to_asm (nlift + 1) n) t1;
        in Thm.equal_elim (derive_eq context eqs t2 (Thm.cprop_of rule_norm)) rule_norm end;

    (* 4: compose.  The kernel flattens the new premises (Logic.flatten_params) before it
       instantiates them.  If env assigns the Var at the head of a premise's conclusion
       (res only), instantiation can add parameters or premises there, which the kernel
       does not flatten.  If so, compose without flattening, and flatten each affected premise
       in the kernel's order (with an instance of |- flatten A ==> A). *)
    val tenv = Envir.term_env env;
    fun concl_assigned A =
      (case Term.head_of (Logic.strip_assums_concl A) of
        Var (xi, _) => Vartab.defined tenv xi
      | _ => false);
    fun is_flat (Const ("Pure.all", _) $ Abs (_, _, t)) = is_flat t
      | is_flat t = null (Logic.strip_params t);
    val unflattened =
      flatten andalso not empty andalso not eres andalso exists concl_assigned oldAs;
    (* eres: the inner call yields one result per assumption that is alpha-eta-equal to the
       major premise; take the one for assumption n *)
    val skip =
      if not eres then 0
      else
        let
          val (close, asms, concl) =
            Logic.assum_problems (nlift + 1, Logic.nth_prem (1, Thm.prop_of rule_aligned));
          val concl' = close concl;
        in
          length (filter (fn asm =>
              Term.could_unify (asm, concl) andalso Envir.aeconv (close asm, concl'))
            (take (n - 1) asms))
        end;
    val composed =
      compose opt_ctxt {flatten = flatten andalso not unflattened, eres = eres, skip = skip}
        (rule_aligned, nsubgoal) i state_norm;
    val result =
      if not unflattened then composed
      else
        let
          val rule_rho = if null rho then orule else instantiate context (Envir.empty 0) rho orule;
          val skip_rule = if lifted andalso above then nlift else 0;
          (* premise j (from 0) of the rule part: flattened *)
          fun flatten_prem j th =
            let
              val cA = Thm.cprem_of rule_rho (j + 1);
              val flat_imp =
                compose opt_ctxt {flatten = true, eres = false, skip = 0} (Thm.trivial cA, 1) 1
                  (Thm.trivial cA)
                |> instantiate context env []
                |> beta_prems 1 skip_rule
                |> Resolution_Conv.fconv_rule
                    (Resolution_Conv.concl_conv 1 (skip_conv skip_rule beta));
            in
              compose opt_ctxt {flatten = false, eres = false, skip = 0} (flat_imp, 1) (i + j) th
            end;
          val changed =
            filter (fn j => let val A = nth oldAs j in concl_assigned A orelse not (is_flat A) end)
              (0 upto length oldAs - 1);
        in fold flatten_prem changed composed end;

    (* 5: flex-flex pairs, maxidx, names *)
  in
    result
    |> fix_tpairs context eqs ntpairs
    |> Thm.adjust_maxidx_thm (Envir.maxidx_of env)
    |> finish target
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
    val state_inst = if empty then state else instantiate context env [] state |> beta_fix;
    val state_norm = if aligned state_inst then state_inst else beta_prem i state_inst;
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
    instantiate context env [] th
    |> beta_fix
    |> fix_tpairs context eqs tpairs'
    |> Thm.adjust_maxidx_thm
        (fold Term.maxidx_term (Thm.terms_of_tpairs tpairs') (Term.maxidx_of_term prop'))
    |> finish prop'
  end;


fun derive (Thm.Res args) = derive_res args
  | derive (Thm.Assumption args) = derive_assumption args
  | derive (Thm.Flexflex args) = derive_flexflex args;

end;
