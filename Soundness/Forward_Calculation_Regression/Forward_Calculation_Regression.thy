theory Forward_Calculation_Regression
  imports Main
begin

lemma first: "A \<Longrightarrow> A" by assumption
lemma second: "B \<Longrightarrow> B" by assumption
lemma rule: "A \<Longrightarrow> P \<Longrightarrow> A" by assumption

ML_val \<open>
  val [_, second] = Thm.prems_of @{thm rule};
  val _ =
    (case Logic.strip_assums_concl second of
      Const (_, _) $ Var _ => ()
    | _ => error "the second premise is not flexible-headed");
  val results = Seq.list_of
    (Drule.multi_resolve_prefer_rigid (SOME @{context})
      @{thms first second} @{thm rule});
  val _ =
    if exists (fn th => Thm.nprems_of th = 2) results then ()
    else error "forward resolution lost a fact premise";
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

lemma calculation_with_premises:
  fixes x y :: int
  assumes eq: "A \<Longrightarrow> x = y" and nz: "B \<Longrightarrow> y \<noteq> 0"
  shows "A \<Longrightarrow> B \<Longrightarrow> x \<noteq> 0"
proof -
  assume a: A and b: B
  have "A \<Longrightarrow> x = y" using eq .
  also have "B \<Longrightarrow> y \<noteq> 0" using nz .
  finally show ?thesis using a b by blast
qed

end
