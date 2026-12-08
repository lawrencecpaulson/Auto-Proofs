(*
 * Copyright (c) 2026 Apple Inc. All rights reserved.
 * Copyright (c) 1986-2026 University of Cambridge,
 *   Technische Universitaet Muenchen, and contributors.
 *
 * Parts of this file are derived from src/Pure/pattern.ML and src/Pure/unify.ML.
 *
 * SPDX-License-Identifier: BSD-3-Clause
 *)

(*  Title:      Pure/lifted_fo_unify.ML

The lifted first-order unifier.  Its fragment:

  - first-order unification (bare variables bound to subterms of the input);
  - the lifted rule: a variable applied to a run of distinct bound variables,
    ?F (Bound (d+m-1)) ... (Bound d) =?= t, is solved by
    ?F := %x(d+m-1) ... x(d). t', where t' is t with its loose bound variables
    lowered by d, provided that t mentions no other bound variable.  Lifting
    (Logic.lift_all) produces exactly such terms, nearly always with d = 0 and
    all enclosing binders, where t' = t.

For everything else the outer resolution layer runs Unify.unifiers.  The kernel
checks its candidate data before constructing a theorem.
*)

signature LIFTED_FO_UNIFY =
sig
  datatype result = Solved of Envir.env | Clash | Outside
  val unify: Context.generic -> Envir.env -> (term * term) list -> result
end;

structure Lifted_FO_Unify: LIFTED_FO_UNIFY =
struct

datatype result = Solved of Envir.env | Clash | Outside;

exception OUT;          (* not in the fragment *)
exception CLASH;        (* no unifier *)
exception NONPATTERN;   (* Pattern.unify would raise Pattern: Unify.unifiers runs Huet *)

(* ?v occurs in t, modulo assigned variables *)
fun occurs env v =
  let
    fun occ (Var (w, T)) = (case Envir.lookup env (w, T) of SOME u => occ u | NONE => v = w)
      | occ (t $ u) = occ t orelse occ u
      | occ (Abs (_, _, t)) = occ t
      | occ _ = false;
  in occ end;

(* %x_i1 ... x_im. t for is = [i1, ..., im] (indices into binders x_i) *)
fun abstract binders is t =
  fold_rev (fn i => fn b => let val (x, T) = nth binders i in Abs (x, T, b) end) is t;

(* SOME d iff is = [d+m-1, ..., d+1, d] *)
fun run is =
  let
    fun desc (i :: (rest as j :: _)) = i = j + 1 andalso desc rest
      | desc _ = true;
  in if desc is then SOME (if null is then 0 else List.last is) else NONE end;


(** pattern order: Pattern.unify on the fragment **)

(* arguments of a flex term (Pattern.ints_of') *)
fun bounds env ts =
  let
    val is = map (fn t => (case Envir.head_norm env t of Bound i => i | _ => raise NONPATTERN)) ts;
  in if has_duplicates (op =) is then raise NONPATTERN else is end;

(* t has no Var and no beta-redex, and its loose bound variables lie in [lo, hi);
   then Pattern.proj (pattern.ML:162) only renumbers them *)
fun plain lo hi =
  let
    fun ok k (Bound i) = i < k orelse lo <= i - k andalso i - k < hi
      | ok k (Abs (_, _, b)) = ok (k + 1) b
      | ok _ (Var _) = false
      | ok _ (Abs _ $ _) = false
      | ok k (t $ u) = ok k t andalso ok k u
      | ok _ _ = true;
  in ok 0 end;

(* ?F xs =?= t, t rigid (Pattern.flexrigid).  If xs are all the binders in order,
   Pattern.proj leaves t alone; otherwise t must be plain *)
fun flexrigid binders (F, T) is t env =
  (case run is of
    NONE => raise OUT
  | SOME d =>
      (*A self-occurrence below a flexible head may disappear after substitution;
         let the general unifier decide, as in the patched Pattern.flexrigid.*)
      if occurs env F t then raise OUT
      else if d = 0 andalso length is = length binders then
        Envir.update ((F, T), abstract binders is t) env
      else if plain d (d + length is) t then
        Envir.update ((F, T), abstract binders is (Term.incr_boundvars (~ d) t)) env
      else raise OUT);

(* ?F xs =?= ?G ys (Pattern.flexflex2): the larger variable is bound.  Only the case
   where ys is a subset of xs, which doesn't need a new variable. *)
fun flexflex binders (F, T, is) (G, U, js) env =
  let
    val ((X, XT, xs), (Y, YT, ys)) =
      if Term_Ord.indexname_ord (G, F) = LESS then ((F, T, is), (G, U, js))
      else ((G, U, js), (F, T, is));
  in
    (case run xs of
      NONE => raise OUT
    | SOME d =>
        if subset (op =) (ys, xs) then
          Envir.update ((X, XT),
            abstract binders xs (list_comb (Var (Y, YT), map (fn j => Bound (j - d)) ys))) env
        else raise OUT)
  end;

fun unif context binders (s, t) env =
  (case (Envir.head_norm env s, Envir.head_norm env t) of
    (Abs (x, T, s'), Abs (y, U, t')) =>
      unif context ((if x = "" then y else x, T) :: binders) (s', t')
        (Pattern.unify_types context (T, U) env)
  | (Abs (x, T, s'), t') =>
      unif context ((x, T) :: binders) (s', Term.incr_boundvars 1 t' $ Bound 0) env
  | (s', Abs (y, U, t')) =>
      unif context ((y, U) :: binders) (Term.incr_boundvars 1 s' $ Bound 0, t') env
  | (s', t') => cases context binders (s', t') env)

and cases context binders (s, t) env =
  (case (strip_comb s, strip_comb t) of
    ((Var (F, T), ss), (Var (G, U), ts)) =>
      let val is = bounds env ss and js = bounds env ts in
        if F = G then (if is = js then env else raise OUT)
        else flexflex binders (F, T, is) (G, U, js) env
      end
  | ((Var F, ss), _) => flexrigid binders F (bounds env ss) t env
  | (_, (Var F, ts)) => flexrigid binders F (bounds env ts) s env
  | ((Const (a, T), ss), (Const (b, U), ts)) =>
      if a = b then args context binders (ss, ts) (Pattern.unify_types context (T, U) env)
      else raise CLASH
  | ((Free (a, T), ss), (Free (b, U), ts)) =>
      if a = b then args context binders (ss, ts) (Pattern.unify_types context (T, U) env)
      else raise CLASH
  | ((Bound i, ss), (Bound j, ts)) =>
      if i = j then args context binders (ss, ts) env else raise CLASH
  | ((Abs _, _), _) => raise OUT
  | (_, (Abs _, _)) => raise OUT
  | _ => raise CLASH)

and args context binders (ss, ts) env =
  if length ss = length ts then fold2 (fn s => fn t => unif context binders (s, t)) ss ts env
  else raise OUT;


(** Huet order: Unify.hounifiers (unify.ML:593) on first-order problems **)

fun is_funT tyenv T = (case Type.devar tyenv T of Type ("fun", _) => true | _ => false);

(* Envir.head_norm on the fragment: only an assigned bare variable is replaced.
   An assigned head with arguments, or a beta-redex, is not in the fragment. *)
fun hnorm env (t as Var v) = (case Envir.lookup env v of SOME u => hnorm env u | NONE => t)
  | hnorm env (t as _ $ _) =
      (case head_of t of
        Var v => if is_some (Envir.lookup env v) then raise OUT else t
      | Abs _ => raise OUT
      | _ => t)
  | hnorm _ t = t;

fun changed env t = (case head_of t of Var v => is_some (Envir.lookup env v) | _ => false);

(* assignment at an empty binder (unify.ML:211) *)
fun assign context (v, T) u env =
  if occurs env v u then raise OUT
  else
    Envir.update ((v, T), u)
      (Pattern.unify_types context (Envir.body_type env T, Envir.fastype env [] u) env);

(* SIMPL0 (unify.ML:250): simplify t0 =?= u0 under binder types Ts
   (innermost first).  T0, U0 are the types of t0, u0.
   Flex-flex pairs are postponed as (t, u, T0, U0). *)
fun simpl0 context (Ts, t0, u0, T0, U0) (env as Envir.Envir {tyenv, ...}, ff) =
  let val t = hnorm env t0 and u = hnorm env u0 in
    if t aconv u then (env, ff)
    else
      (case (t, u) of
        (Abs (_, T, t'), Abs (_, U, u')) =>
          let
            val env' = Pattern.unify_types context (T, U) env;
            val B1 = #2 (dest_funT (Type.devar tyenv T0));
            val B2 = #2 (dest_funT (Type.devar tyenv U0));
          in simpl0 context (T :: Ts, t', u', B1, B2) (env', ff) end
      | (Abs _, _) => raise OUT
      | (_, Abs _) => raise OUT
      | _ =>
          if is_funT tyenv T0 orelse is_funT tyenv U0 then raise OUT
          else
            (case (head_of t, head_of u) of
              (Var (v, T), Var (w, U)) =>
                if null Ts andalso v <> w andalso (is_Var t orelse is_Var u) then
                  (Pattern.unify_types context (Envir.body_type env T, Envir.body_type env U) env,
                    (t, u, T0, U0) :: ff)
                else raise OUT
            | (Var v, _) =>
                if null Ts andalso is_Var t then (assign context v u env, ff) else raise OUT
            | (_, Var v) =>
                if null Ts andalso is_Var u then (assign context v t env, ff) else raise OUT
            | _ => #3 (rigid context Ts (t, u) (env, ff))))
  end

(* rigid-rigid pair: heads first, then the arguments from left to right
   (SIMRANDS, "simplify operands").  Result: the types of both sides and the new state. *)
and rigid context Ts (f $ a, g $ b) st =
      let
        val (Tf, Ug, st') = rigid context Ts (f, g) st;
        val (A, Ta) = dest_funT Tf and (B, Ub) = dest_funT Ug;
      in (Ta, Ub, simpl0 context (Ts, a, b, A, B) st') end
  | rigid _ _ (_ $ _, _) _ = raise OUT
  | rigid _ _ (_, _ $ _) _ = raise OUT
  | rigid context _ (Const (a, T), Const (b, U)) (env, ff) =
      if a = b then (T, U, (Pattern.unify_types context (T, U) env, ff)) else raise CLASH
  | rigid context _ (Free (a, T), Free (b, U)) (env, ff) =
      if a = b then (T, U, (Pattern.unify_types context (T, U) env, ff)) else raise CLASH
  | rigid _ Ts (Bound i, Bound j) st =
      if i = j then
        let val B = nth Ts i handle General.Subscript => raise OUT
        in (B, B, st) end
      else raise CLASH
  | rigid _ _ (Abs _, _) _ = raise OUT
  | rigid _ _ (_, Abs _) _ = raise OUT
  | rigid _ _ _ _ = raise CLASH;

(* SIMPL (unify.ML:293): SIMPL0 on every pair,
   repeated while a postponed pair's head variable gets assigned. *)
fun simpl context (env, dps) =
  let
    val (env', ff) = fold_rev (fn (t, u, T, U) => simpl0 context ([], t, u, T, U)) dps (env, []);
  in
    if exists (fn (t, u, _, _) => changed env' t orelse changed env' u) ff
    then simpl context (env', ff) else (env', ff)
  end;

(* clean_term [] keeps a flex term iff its variable gets all its arguments *)
fun full_app env t =
  (case strip_comb t of
    (Var (_, T), ts) => length (Envir.binder_types env T) = length ts
  | _ => false);

(* ff_assign (unify.ML:419) at an empty binder *)
fun ff_assign context env (Var (vT as (v, T)), u) =
      if occurs env v u then NONE
      else
        SOME (Envir.vupdate (vT, u)
          (Pattern.unify_types context (Envir.body_type env T, Envir.fastype env [] u) env))
  | ff_assign _ _ _ = NONE;

(* add_ffpair (unify.ML:556): solve ?v ts =?= ?w us for v <> w, ts and us closed and
   of base type, by binding a bare variable to the other side (larger variable first). *)
fun add_ffpair context (t0, u0, _, _) env =
  let val t = hnorm env t0 and u = hnorm env u0 in
    (case (head_of t, head_of u) of
      (Var (v, _), Var (w, _)) =>
        if v = w then (if t aconv u then env else raise OUT)
        else
          let val (t', u') = if Term_Ord.indexname_ord (v, w) = LESS then (u, t) else (t, u) in
            if full_app env t' andalso full_app env u' then
              (case get_first (ff_assign context env) [(t', u'), (u', t')] of
                SOME env' => env'
              | NONE => raise OUT)
            else raise OUT
          end
    | _ => raise OUT)
  end;

fun huet context env tus =
  let
    val dps = map (fn (t, u) => (t, u, Envir.fastype env [] t, Envir.fastype env [] u)) tus;
    val (env', ff) = simpl context (env, dps);
  in fold_rev (add_ffpair context) ff env' end;


(** lifted first-order unifier **)

(* try pattern order, and Huet order where Pattern.unify would raise Pattern *)
fun unify context env tus =
  Solved (fold (unif context []) tus env handle NONPATTERN => huet context env tus)
    handle
      OUT => Outside
    | CLASH => Clash
    | Pattern.Unif => Clash  (* only raised by Pattern.unify_types *)
    | exn => if Exn.is_interrupt exn then Exn.reraise exn else Outside;

end;
