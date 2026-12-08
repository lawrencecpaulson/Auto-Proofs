(*
 * Copyright (c) 2026 Apple Inc. All rights reserved.
 *
 * See LICENSE_BSD3 for license information.
 *
 * SPDX-License-Identifier: BSD-3-Clause
 *)

theory Test_HOL
  imports Main
begin

ML \<open>
fun out s =
  (case getenv "LFO_TEST_OUT" of "" => writeln s | f => File.append (Path.explode f) (s ^ "\n"));
fun pr t = (XML.content_of o YXML.parse_body) (Syntax.string_of_term @{context} t);
fun report name th =
  out (name ^ ": " ^ pr (Thm.prop_of th) ^ "  tpairs=" ^ string_of_int (length (Thm.tpairs_of th)) ^
    implode (map (fn (t, u) => "\n    " ^ pr t ^ " =?= " ^ pr u) (Thm.tpairs_of th)));
fun sprop s = Thm.cterm_of @{context}
  (Syntax.read_prop (Proof_Context.set_mode Proof_Context.mode_schematic @{context}) s);
fun run name tac st = Seq.list_of (tac st) |> take 5 |> map (report name);
\<close>

ML \<open>
val _ = run "refl flexflex" (resolve_tac @{context} @{thms refl} 1) (Goal.init (sprop "?f (a::nat) = ?g b"));
val _ = run "refl flexflex smash"
  (resolve_tac @{context} @{thms refl} 1 THEN flexflex_tac @{context}) (Goal.init (sprop "?f (a::nat) = ?g b"));
val _ = run "exI back" (resolve_tac @{context} @{thms exI} 1) (Goal.init @{cprop "\<exists>h. P (h (a::nat)) (f (g a))"});
val _ = run "assumption ff" (assume_tac @{context} 1) (Goal.init (sprop "?P (a::nat) \<Longrightarrow> ?Q b"));
val _ = run "eres exE" (eresolve_tac @{context} @{thms exE} 1) (Goal.init @{cprop "\<exists>x. P x \<Longrightarrow> \<exists>y. P y"});
val _ = run "dres spec" (dresolve_tac @{context} @{thms spec} 1) (Goal.init (sprop "\<forall>x. P x (c::nat) \<Longrightarrow> ?Q"));
val _ = run "induct rule" (resolve_tac @{context} @{thms nat.induct} 1) (Goal.init @{cprop "P (n::nat) \<and> Q n"});
val _ = run "ffpair then res" (resolve_tac @{context} @{thms refl} 1 THEN resolve_tac @{context} @{thms refl} 1)
  (Goal.init (sprop "?f (a::nat) = ?g b \<Longrightarrow> ?h a = ?k (b::nat)"));
val _ = run "ff inherited"
  (Goal.conjunction_tac 1 THEN resolve_tac @{context} @{thms refl} 1 THEN resolve_tac @{context} @{thms refl} 1)
  (Goal.init (sprop "?f (a::nat) = ?g b &&& ?h a = (?k (b::nat)::nat)"));
val _ = out (pr (Thm.prop_of (@{thm allI} RS @{thm spec})));
val _ = run "conjI exI" (resolve_tac @{context} @{thms exI} 1 THEN resolve_tac @{context} @{thms conjI} 1) (Goal.init @{cprop "\<exists>x::nat. x = x \<and> 0 = x"});
\<close>

lemma "\<exists>f. \<forall>x::nat. f x = x"
  by (rule exI) (rule allI, rule refl)

schematic_goal "?f (a::nat) = ?g b"
  by (rule refl)

lemma "P a \<Longrightarrow> \<exists>x. P x"
  apply (rule exI)
  apply assumption
  done

lemma "\<exists>x. P x \<Longrightarrow> \<exists>y. P y"
  apply (erule exE)
  apply (rule exI)
  apply assumption
  done

lemma "P (f a a) \<Longrightarrow> \<exists>F. P (F a)"
  apply (rule exI)
  apply assumption
  back
  back
  done

lemma "(\<And>x. P x) \<Longrightarrow> P a \<and> P b"
  by (rule conjI)

lemma "\<forall>x. P x \<longrightarrow> Q x \<Longrightarrow> P a \<Longrightarrow> Q a"
  by blast

lemma "\<forall>x y. R x y \<longrightarrow> R y x \<Longrightarrow> R a b \<Longrightarrow> R b a"
  by metis

lemma "(\<Sum>i<n. (2::nat) * i + 1) = n * n"
  by (induct n) auto

lemma "inj f \<Longrightarrow> f x = f y \<Longrightarrow> x = y"
  by (auto dest: injD)

lemma "\<exists>F. \<forall>x::nat. F x (Suc x) = Suc x"
  by (rule exI[where x = "\<lambda>x y. y"]) simp

lemma "\<forall>x::nat. x < Suc x"
  apply (rule allI)
  apply (tactic \<open>flexflex_tac @{context}\<close>)
  apply simp
  done

end
