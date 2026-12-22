section \<open>Definable subsets in a transitive model\<close>

theory Relative_Definability
  imports Definable_Powerset
begin

lemma extensionality_on:
  assumes "elts a \<subseteq> M" "elts b \<subseteq> M"
  shows "(\<forall>x\<in>M. x \<in> elts a \<longleftrightarrow> x \<in> elts b) \<longleftrightarrow> a = b"
  using assms by (auto intro: ZFC_in_HOL.ext)

locale transitive_separation =
  fixes M :: "V set"
  assumes transitive: "A \<in> M \<Longrightarrow> elts A \<subseteq> M"
    and separation: "\<lbrakk>A \<in> M; range e \<subseteq> M\<rbrakk> \<Longrightarrow>
      ZFC_in_HOL.set {x \<in> elts A. set_satisfies M (e(v := x)) p} \<in> M"
begin

text \<open>Only the variables occurring free need the values supplied by the
  parameter list. The set being separated supplies a default inside the model.\<close>

theorem definable_subset_closed:
  assumes "A \<in> M" "X \<in> elts (Def A)"
  shows "X \<in> M"
proof -
  obtain p bs where "defines_subset A p bs X" using assms by (auto simp: mem_Def_iff)
  then have params: "list.set bs \<subseteq> elts A" and support: "free_variables p \<subseteq> {..<Suc (length bs)}"
    and X: "elts X = {x \<in> elts A. set_satisfies (elts A) ((!) (x # bs)) p}"
    by (simp_all add: defines_subset_def)
  let ?b = "\<lambda>i. if i < length bs then bs!i else A"
  let ?e = "case_nat A (case_nat A ?b)"
  have "range ?e \<subseteq> M"
  proof
    fix a assume "a \<in> range ?e"
    then obtain n where "a = ?e n" by blast
    moreover have "?e n \<in> M"
      using params transitive[OF \<open>A \<in> M\<close>] \<open>A \<in> M\<close>
      by (cases n; simp; rename_tac i; case_tac i) (auto intro: nth_mem)
    ultimately show "a \<in> M" by simp
  qed
  then have closed: "ZFC_in_HOL.set {x \<in> elts A. set_satisfies M
                          (?e(1 := x)) (relativize p)} \<in> M"
    by (rule separation[OF \<open>A \<in> M\<close>])
  have update: "?e(1 := x) = case_nat A (case_nat x ?b)" for x
    by (rule HOL.ext, rename_tac n, case_tac n) (auto split: nat.splits)
  have agree: "set_satisfies (elts A) (case_nat x ?b) p =
               set_satisfies (elts A) ((!) (x # bs)) p" for x
  proof (rule satisfies_cong)
    fix i assume "i \<in> free_variables p"
    with support have "i < Suc (length bs)" by blast
    then show "case_nat x ?b i = (x # bs)!i" by (cases i) auto
  qed
  from closed show ?thesis
    by (simp only: update relativize_to_set[OF \<open>A \<in> M\<close> transitive] agree X[symmetric] set_of_elts)
qed

end

interpretation universe: transitive_separation UNIV
  by unfold_locales simp_all

end
