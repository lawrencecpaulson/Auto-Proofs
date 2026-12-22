section \<open>The definable powerset\<close>

theory Definable_Powerset
  imports Definable_Relations
begin

text \<open>Variable zero is the element tested for membership. The remaining
  free variables take their values from the finite parameter list.\<close>

definition defines_subset :: "V \<Rightarrow> membership_formula \<Rightarrow> V list \<Rightarrow> V \<Rightarrow> bool" where
  "defines_subset A p bs X \<longleftrightarrow>
     list.set bs \<subseteq> elts A \<and> free_variables p \<subseteq> {..<Suc (length bs)} \<and>
     elts X = {x \<in> elts A. set_satisfies (elts A) ((!) (x # bs)) p}"

definition Def :: "V \<Rightarrow> V" where
  "Def A = ZFC_in_HOL.set {X \<in> elts (VPow A). \<exists>p bs. defines_subset A p bs X}"

lemma defines_subset_le: "defines_subset A p bs X \<Longrightarrow> X \<le> A"
  by (auto simp: defines_subset_def less_eq_V_def)

theorem mem_Def_iff: "X \<in> elts (Def A) \<longleftrightarrow> (\<exists>p bs. defines_subset A p bs X)"
  unfolding Def_def by (simp only: elts_of_set small_Collect small_elts if_True mem_Collect_eq)
                       (auto dest: defines_subset_le)

lemma DefI:
  assumes "list.set bs \<subseteq> elts A" "free_variables p \<subseteq> {..<Suc (length bs)}"
    "elts X = {x \<in> elts A. set_satisfies (elts A) ((!) (x # bs)) p}"
  shows "X \<in> elts (Def A)"
  using assms by (auto simp: mem_Def_iff defines_subset_def)

lemma Def_le_VPow: "Def A \<le> VPow A"
  by (rule vsubsetI) (auto simp: mem_Def_iff defines_subset_def less_eq_V_def)

lemma self_in_Def: "A \<in> elts (Def A)"
  by (rule DefI[where p="Equal 0 0" and bs="[]"]) simp_all

lemma empty_in_Def: "0 \<in> elts (Def A)"
  by (rule DefI[where p="Neg (Equal 0 0)" and bs="[]"]) simp_all

lemma Def_empty [simp]: "Def 0 = VPow 0"
  by (rule antisym[OF Def_le_VPow]) (use empty_in_Def[of 0] in auto)

lemma singleton_in_Def:
  assumes "a \<in> elts A"
  shows "ZFC_in_HOL.set {a} \<in> elts (Def A)"
  by (rule DefI[where p="Equal 0 1" and bs="[a]"]) (use assms in auto)

lemma subset_member_in_Def:
  assumes "B \<in> elts A" "B \<le> A"
  shows "B \<in> elts (Def A)"
  by (rule DefI[where p="Member 0 1" and bs="[B]"]) (use assms in auto)

lemma Transset_le_Def: "Transset A \<Longrightarrow> A \<le> Def A"
  by (auto simp: Transset_def intro: subset_member_in_Def)

lemma Transset_Def: "Transset A \<Longrightarrow> Transset (Def A)"
  using Def_le_VPow[of A] Transset_le_Def[of A]
  by (auto simp: Transset_def intro: order_trans)

subsection \<open>Unary sections of the truth tables\<close>

definition table_section :: "V \<Rightarrow> V \<Rightarrow> V list \<Rightarrow> V" where
  "table_section A R bs =
    ZFC_in_HOL.set {x \<in> elts A. tuple_code (x # bs) \<in> elts R}"

lemma elts_table_section:
  assumes "list.set bs \<subseteq> elts A"
  shows "elts (table_section A (relation_table A (Suc (length bs)) t) bs) =
    {x \<in> elts A. in_relation (elts A) universe_membership (x # bs) t}"
  unfolding table_section_def
  by (simp only: elts_of_set small_Collect small_elts if_True mem_relation_table)
     (use assms in \<open>auto simp: tuples_def\<close>)

theorem Def_iff_table_section:
  "X \<in> elts (Def A) \<longleftrightarrow>
   (\<exists>bs t. list.set bs \<subseteq> elts A \<and> well_scoped (Suc (length bs)) t \<and>
      X = table_section A (relation_table A (Suc (length bs)) t) bs)" (is "_ \<longleftrightarrow> ?sections")
proof
  assume "X \<in> elts (Def A)"
  then obtain p bs where "defines_subset A p bs X" by (auto simp: mem_Def_iff)
  then have "well_scoped (Suc (length bs)) (relation_of id p)"
    by (intro well_scoped_relation_of) (auto simp: defines_subset_def)
  moreover have "X = table_section A (relation_table A (Suc (length bs)) (relation_of id p)) bs"
    using \<open>defines_subset A p bs X\<close>
    by (intro ZFC_in_HOL.ext) (simp add: defines_subset_def elts_table_section in_relation_of)
  ultimately show ?sections
    using \<open>defines_subset A p bs X\<close> unfolding defines_subset_def by blast
next
  assume ?sections
  then obtain bs t where "list.set bs \<subseteq> elts A" and scoped: "well_scoped (Suc (length bs)) t"
    and X: "X = table_section A (relation_table A (Suc (length bs)) t) bs" by blast
  let ?n = "Suc (length bs)"
  let ?vs = "[0..<?n]"
  show "X \<in> elts (Def A)"
  proof (rule DefI[OF \<open>list.set bs \<subseteq> elts A\<close>, where p="formula_of ?vs ?n t"])
    show "free_variables (formula_of ?vs ?n t) \<subseteq> {..<?n}"
      using free_variables_formula_of[of ?vs t ?n] scoped by (auto simp del: upt_Suc)
    have names: "well_scoped (length ?vs) t" "list.set ?vs \<subseteq> {..<?n}"
      using scoped by (auto simp del: upt_Suc)
    have recover: "map ((!) (x # bs)) ?vs = x # bs" for x :: V
      by (metis length_Cons map_nth)
    show "elts X = {x \<in> elts A. set_satisfies (elts A)
                                 ((!) (x # bs)) (formula_of ?vs ?n t)}"
      by (simp only: X elts_table_section[OF \<open>list.set bs \<subseteq> elts A\<close>]
                     satisfies_formula_of[OF names] recover)
  qed
qed

end
