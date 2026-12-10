theory Forward_Calculation_Regression
  imports Main
begin

lemma f1: "A \<Longrightarrow> A" by assumption
lemma f2: True by simp
lemma r: "A \<Longrightarrow> True \<Longrightarrow> A" by assumption

ML_val \<open>
  val results = Seq.list_of
    (Drule.multi_resolve_forward (SOME @{context}) @{thms f1 f2} @{thm r});
  val _ =
    if exists (fn th => Thm.nprems_of th = 1) results then ()
    else error "forward resolution lost the premise of its first fact";
\<close>

lemma equality_first:
  fixes x y :: int
  assumes "x = y" and "y \<noteq> 0"
  shows "x \<noteq> 0"
proof -
  have "x = y" using assms(1) .
  also have "y \<noteq> 0" using assms(2) .
  finally show ?thesis .
qed

end
