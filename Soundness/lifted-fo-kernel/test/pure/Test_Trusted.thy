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

text \<open>The kernel checks higher-order candidates before constructing resolution results.\<close>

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

ML \<open>
(*Assumption and flex-flex resolution use the same checked boundary.*)
local
  val st = Goal.init (sprop "PROP ?A a \<Longrightarrow> PROP ?B b");
  val assumption_request = Seq.list_of (Kernel_Thm.assumption_attempt NONE 1 st);
  val (aenv, apairs, aresume) =
    (case assumption_request of
      [Kernel_Thm.Needs_HO {env, pairs, resume, ...}] => (env, pairs, resume)
    | _ => raise Fail "expected higher-order assumption request");
  val flex_request = Seq.list_of (Kernel_Thm.flexflex_attempt NONE (hd r_ff));
  val (fcontext, fenv, fpairs, fresume) =
    (case flex_request of
      [Kernel_Thm.Needs_Smash {context, env, pairs, resume}] =>
        (context, env, pairs, resume)
    | _ => raise Fail "expected flex-flex smashing request");
  val smashed = Seq.hd (Unify.smash_unifiers fcontext fpairs fenv);
in
  val _ = @{assert} (not (Option.isSome (aresume (aenv, []))));
  val _ = @{assert} (Option.isSome (aresume (aenv, apairs)));
  val _ = @{assert} (not (Option.isSome (fresume fenv)));
  val _ = @{assert} (Option.isSome (fresume smashed));
end
\<close>

end
