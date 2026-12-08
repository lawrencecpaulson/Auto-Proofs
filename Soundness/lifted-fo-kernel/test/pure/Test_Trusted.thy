(*
 * Copyright (c) 2026 Apple Inc. All rights reserved.
 *
 * See LICENSE_BSD3 for license information.
 *
 * SPDX-License-Identifier: BSD-3-Clause
 *)

theory Test_Trusted
  imports Test_Results
begin

declare [[show_hyps]]

text \<open>The new trusted pieces of the patch: the trivial unifier
  (\<^ML>\<open>Thm.bicompose_unifier Thm.Trivial\<close>), \<^ML>\<open>Thm.assume_tpair\<close> and
  \<^ML>\<open>Thm.cut_tpair\<close>.\<close>

ML \<open>
(*the new trusted pieces*)
local
  fun out s =
    (case getenv "LFO_TEST_OUT" of "" => writeln s | f => File.append (Path.explode f) (s ^ "\n"));
  val st = Goal.init @{cprop "PROP K a b"};
  val rl = Thm.instantiate (TVars.empty, Vars.make [((("F", 0), @{typ "i \<Rightarrow> prop"}), @{cterm "\<lambda>x. PROP K x x"})]) @{thm gax};
  fun count f = (length (Seq.list_of (f ())) handle THM _ => ~1);
  val eq = @{cprop "PROP K a b \<equiv> PROP K b a"};
  val tp = Thm.assume_tpair eq;
in
(*the trivial unifier: K b b against K a b has no result in Trivial mode*)
val n = count (fn () =>
  Thm.bicompose_unifier Thm.Trivial NONE {flatten = true, match = false, incremented = true}
    (false, rl, 0) 1 st);
val _ = out ("trusted: trivial unifier on a non-equal pair: " ^ string_of_int n ^ " results");
val _ = @{assert} (n = 0);
val n' = count (fn () =>
  Thm.bicompose_unifier Thm.Trivial NONE {flatten = true, match = false, incremented = true}
    (false, Thm.instantiate (TVars.empty, Vars.make [((("F", 0), @{typ "i \<Rightarrow> prop"}), @{cterm "\<lambda>x. PROP K a x"})]) @{thm gax}, 0)
    1 st);
val _ = out ("trusted: trivial unifier on an equal pair: " ^ string_of_int n' ^ " results");
val _ = @{assert} (n' = 1);
(*assume_tpair: the pair is a premise*)
val _ = @{assert} (Thm.tpairs_of tp = [(@{term "PROP K a b"}, @{term "PROP K b a"})]);
val _ = @{assert} (Thm.prop_of tp = Thm.term_of eq andalso null (Thm.hyps_of tp));
val _ = @{assert} ((Thm.assume_tpair @{cprop "PROP K a b"}; false) handle THM _ => true);
(*cut_tpair: removes exactly that pair (oriented), adds the premises of the derivation*)
val c1 = Thm.cut_tpair tp tp;
val _ = @{assert} (Thm.tpairs_of c1 = Thm.tpairs_of tp);
val c2 = Thm.cut_tpair (Thm.reflexive @{cterm "PROP K a b"}) tp;
val _ = @{assert} (Thm.tpairs_of c2 = Thm.tpairs_of tp);
val c3 = Thm.cut_tpair (Thm.assume_tpair @{cprop "PROP K b a \<equiv> PROP K a b"}) tp;
val _ = @{assert} (length (Thm.tpairs_of c3) = 2);
val triv = Thm.assume_tpair @{cprop "PROP K a b \<equiv> PROP K a b"};
val c4 = Thm.cut_tpair (Thm.reflexive @{cterm "PROP K a b"}) triv;
val _ = @{assert} (null (Thm.tpairs_of c4) andalso Thm.prop_of c4 = Thm.prop_of triv);
val _ = out "trusted: assume_tpair, cut_tpair ok";
end
\<close>

ML \<open>
(*The kernel returns a request for higher-order unification.  The outer layer
  may produce several theorems from it; the first-order case needs no request.*)
local
  fun out s =
    (case getenv "LFO_TEST_OUT" of "" => writeln s | f => File.append (Path.explode f) (s ^ "\n"));
  fun run rl st = Seq.list_of (res rl (Goal.init st));
  fun attempts rl st =
    Seq.list_of (Kernel_Thm.biresolution_attempt NONE false [(false, rl)] 1 (Goal.init st));
  fun pending (Kernel_Thm.Needs_HO _) = true | pending _ = false;
in
val huet = run @{thm gax} @{cprop "PROP K a b"};
val huet_pending = attempts @{thm gax} @{cprop "PROP K a b"};
val fo = run @{thm kax} @{cprop "PROP K a a"};
val fo_attempts = attempts @{thm kax} @{cprop "PROP K a a"};
val _ = out ("trusted: dispatch: Huet " ^ string_of_int (length huet) ^ " results, " ^
  string_of_int (length huet_pending) ^ " pending problems; fast path " ^
  string_of_int (length fo) ^ " results, " ^ string_of_int (length fo_attempts) ^
  " kernel results");
val _ = @{assert} (length huet > 1 andalso length huet_pending = 1 andalso
  forall pending huet_pending);
val _ = @{assert} (length fo = 1 andalso length fo_attempts = 1 andalso
  not (exists pending fo_attempts));
(*The outer layer can supply candidates, but cannot claim an unproved equality
  or a cyclic substitution as a kernel result.*)
val (env0, pairs, resume) =
  (case huet_pending of
    [Kernel_Thm.Needs_HO {env, pairs, resume, ...}] => (env, pairs, resume)
  | _ => raise Fail "expected one higher-order resolution request");
val _ = @{assert} (not (Option.isSome (resume (env0, []))));
val _ = @{assert} (Option.isSome (resume (env0, pairs)));
val v = hd (Term.add_vars (#1 (hd pairs)) []);
val cyclic = Envir.update (v, Var v) env0;
val _ = @{assert} ((resume (cyclic, pairs); false) handle TERM _ => true);
val ill_typed = Envir.update (v, @{term a}) env0;
val _ = @{assert} ((resume (ill_typed, pairs); false) handle TERM _ => true);
end
\<close>

end
