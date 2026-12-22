section \<open>Scott's theorem\<close>

theory Scott
  imports Constructible_Ultrapower Measurability_Formula
begin

definition least_measurable_fm where
  "least_measurable_fm = Conj (measurable_fm 0 1) (fm_ball 2 0 (Neg (measurable_fm 2 1)))"

lemma satisfies_least_measurable:
  assumes "e 1 = \<omega>"
  shows "set_satisfies UNIV e least_measurable_fm \<longleftrightarrow>
    measurable_cardinal (e 0) \<and> (\<forall>b\<in>elts (e 0). \<not> measurable_cardinal b)"
  by (simp add: least_measurable_fm_def satisfies_measurable_fm assms[simplified] Ball_def)

text \<open>If every set is constructible, the ultrapower target contains every set.
  The least measurable cardinal and its image then satisfy the same
  first-order definition in the same universe. Omega is a fixed parameter
  in that definition because it lies below the critical point.\<close>

theorem Scott:
  assumes "measurable_cardinal m"
  shows "\<not> V_equals_L"
proof
  assume "V_equals_L"
  have ord: "Ord a" if "measurable_cardinal a" for a
    using that cardinal_measure.ordinal unfolding measurable_cardinal_def by blast
  from exists_Ord_Least_iff[where P=measurable_cardinal] assms ord
  obtain \<kappa> where measurable: "measurable_cardinal \<kappa>" and least: "\<forall>b<\<kappa>. Ord b \<longrightarrow> \<not> measurable_cardinal b"
    by blast
  then obtain U where "cardinal_measure \<kappa> U" unfolding measurable_cardinal_def by blast
  then interpret cardinal_measure \<kappa> U .
  let ?e = "(\<lambda>_. \<omega>)(0 := \<kappa>)"
  have omega: "ultrapower_embedding \<omega> = \<omega>"
    by (rule embedding_fixes_below) (use uncountable ordinal in \<open>simp add: Ord_mem_iff_lt\<close>)
  have "set_satisfies UNIV ?e least_measurable_fm" using measurable least ordinal
    by (simp add: satisfies_least_measurable) (meson Ord_in_Ord OrdmemD)
  with embedding_elementary[of ?e least_measurable_fm] target_eq_UNIV[OF \<open>V_equals_L\<close>]
  have "set_satisfies UNIV (ultrapower_embedding \<circ> ?e) least_measurable_fm" by simp
  then have "\<forall>b\<in>elts (ultrapower_embedding \<kappa>). \<not> measurable_cardinal b"
    by (simp add: satisfies_least_measurable omega comp_def)
  moreover have "\<kappa> \<in> elts (ultrapower_embedding \<kappa>)" using embedding_moves_measure ordinal
    by (simp add: Ord_mem_iff_lt)
  ultimately show False using measurable by blast
qed

corollary measurable_imp_nonconstructible:
  "measurable_cardinal k \<Longrightarrow> \<exists>x. \<forall>a. Ord a \<longrightarrow> x \<notin> elts (Llevel a)"
  using Scott unfolding V_equals_L_def constructible_def by blast

corollary constructibility_excludes_measurables:
  "V_equals_L \<Longrightarrow> \<not> measurable_cardinal k"
  using Scott by blast

end
