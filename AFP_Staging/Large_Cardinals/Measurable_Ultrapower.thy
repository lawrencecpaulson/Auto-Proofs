section \<open>Ultrapowers by measures\<close>

theory Measurable_Ultrapower
  imports Large_Cardinals Membership_Logic "HOL-Nonstandard_Analysis.Free_Ultrafilter"
begin

subsection \<open>The quotient by almost-everywhere equality\<close>

definition ultra_class :: "'i filter \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> ('i \<Rightarrow> 'a) set" where
  "ultra_class F f = {g. eventually (\<lambda>i. f i = g i) F}"

lemma ultra_class_eq_iff:
  "ultra_class F f = ultra_class F g \<longleftrightarrow> eventually (\<lambda>i. f i = g i) F"
  (is "?lhs \<longleftrightarrow> ?rhs")
proof
  assume ?lhs
  then have "g \<in> ultra_class F f \<longleftrightarrow> g \<in> ultra_class F g" by simp
  then show ?rhs by (simp add: ultra_class_def)
next
  assume ?rhs
  then have "eventually (\<lambda>i. f i = h i) F \<longleftrightarrow> eventually (\<lambda>i. g i = h i) F" for h
    by (rule eventually_cong) simp
  then show ?lhs by (simp add: ultra_class_def)
qed

definition ultrapower_rel where
  "ultrapower_rel F r =
     {(ultra_class F f, ultra_class F g) |f g. eventually (\<lambda>i. (f i, g i) \<in> r) F}"

lemma ultrapower_rel_iff:
  "(ultra_class F f, ultra_class F g) \<in> ultrapower_rel F r \<longleftrightarrow>
   eventually (\<lambda>i. (f i, g i) \<in> r) F" (is "?lhs \<longleftrightarrow> ?rhs")
proof
  assume ?lhs
  then obtain h k where "ultra_class F f = ultra_class F h"
    and "ultra_class F g = ultra_class F k"
    and "eventually (\<lambda>i. (h i, k i) \<in> r) F" by (auto simp: ultrapower_rel_def)
  then show ?rhs unfolding ultra_class_eq_iff by eventually_elim simp
qed (auto simp: ultrapower_rel_def)

subsection \<open>First-order truth in the ultrapower\<close>

abbreviation ultrapower_satisfies where
  "ultrapower_satisfies F r \<equiv> satisfies (range (ultra_class F)) (ultrapower_rel F r)"

text \<open>A formula holds in the ultrapower exactly when it holds at almost every
  index. For an existential quantifier, choice assembles the pointwise
  witnesses into one function representing a witness in the ultrapower.\<close>

theorem (in ultrafilter) Los_on:
  assumes domain: "D = v ` {f. eventually (\<lambda>i. f i \<in> C i) F}"
    and eq: "\<And>f g. v f = v g \<longleftrightarrow> eventually (\<lambda>i. f i = g i) F"
    and rel: "\<And>f g. (v f, v g) \<in> s \<longleftrightarrow> eventually (\<lambda>i. (f i, g i) \<in> r i) F"
  shows "satisfies D s (\<lambda>x. v (e x)) p \<longleftrightarrow>
    eventually (\<lambda>i. satisfies (C i) (r i) (\<lambda>x. e x i) p) F"
proof (induction p arbitrary: e)
  case (Exists x p)
  note update = fun_upd_comp[unfolded comp_def]
  have witnesses: "(\<exists>a\<in>D. P a) \<longleftrightarrow> (\<exists>f. eventually (\<lambda>i. f i \<in> C i) F \<and> P (v f))" for P
    unfolding domain by blast
  show ?case
    by (simp only: satisfies.simps witnesses, simp only: Bex_def eventually_ex eventually_conj_iff
        update[where f="\<lambda>h. h _"] Exists.IH flip: update[where f=v])
qed (simp_all add: eq rel eventually_not_iff eventually_conj_iff)

corollary (in ultrafilter) Los:
  "ultrapower_satisfies F r (\<lambda>x. ultra_class F (e x)) p
   \<longleftrightarrow> eventually (\<lambda>i. satisfies UNIV r (\<lambda>x. e x i) p) F"
  by (rule Los_on) (simp_all add: ultra_class_eq_iff ultrapower_rel_iff)

abbreviation diagonal where "diagonal F a \<equiv> ultra_class F (\<lambda>_. a)"

corollary (in ultrafilter) elementary_diagonal:
  "ultrapower_satisfies F r (\<lambda>x. diagonal F (e x)) p \<longleftrightarrow> satisfies UNIV r e p"
  using Los[where e="\<lambda>x i. e x" and r=r and p=p] by (simp add: proper)

subsection \<open>Well-foundedness\<close>

locale countably_complete_ultrafilter = ultrafilter F for F :: "'i filter" +
  assumes countable_complete:
    "(\<And>n::nat. eventually (P n) F) \<Longrightarrow> eventually (\<lambda>i. \<forall>n. P n i) F"
begin

theorem wf_ultrapower:
  assumes "wf r"
  shows "wf (ultrapower_rel F r)"
proof (unfold wf_iff_no_infinite_down_chain, clarify)
  fix X
  assume chain: "\<forall>n. (X (Suc n), X n) \<in> ultrapower_rel F r"
  obtain f where "\<forall>n. X n = ultra_class F (f n)"
    by (atomize_elim, rule choice) (use chain[unfolded ultrapower_rel_def] in blast)
  with chain have "eventually (\<lambda>i. (f (Suc n) i, f n i) \<in> r) F" for n
    by (simp add: ultrapower_rel_iff)
  then have "eventually (\<lambda>i. \<forall>n. (f (Suc n) i, f n i) \<in> r) F"
    by (rule countable_complete)
  then obtain i where "\<forall>n. (f (Suc n) i, f n i) \<in> r"
    using eventually_happens'[OF proper] by blast
  then show False using wf_no_infinite_down_chainE[OF assms, of "\<lambda>n. f n i"] by blast
qed

end

subsection \<open>The ultrapower of the set-theoretic universe\<close>

context cardinal_measure
begin

definition measure_filter :: "V filter" where
  "measure_filter = Abs_filter (\<lambda>P. {i\<in>elts \<kappa>. P i} \<in> U)"

lemma eventually_measure: "eventually P measure_filter \<longleftrightarrow> {i\<in>elts \<kappa>. P i} \<in> U"
proof (unfold measure_filter_def, rule eventually_Abs_filter, rule is_filter.intro)
  fix P Q :: "V \<Rightarrow> bool"
  assume "{i\<in>elts \<kappa>. P i} \<in> U" "{i\<in>elts \<kappa>. Q i} \<in> U"
  then show "{i\<in>elts \<kappa>. P i \<and> Q i} \<in> U"
    by (simp add: Collect_conj_eq2 measure_Int)
next
  fix P Q :: "V \<Rightarrow> bool"
  assume "\<forall>x. P x \<longrightarrow> Q x"
  assume "{i\<in>elts \<kappa>. P i} \<in> U"
  then show "{i\<in>elts \<kappa>. Q i} \<in> U" by (rule upward) (use \<open>\<forall>x. P x \<longrightarrow> Q x\<close> in auto)
qed (simp add: carrier)

sublocale measure: countably_complete_ultrafilter measure_filter
proof
  show "measure_filter \<noteq> bot" using eventually_measure[of "\<lambda>_. False"] proper
    by (simp add: eventually_False)
  have "elts \<kappa> - {i\<in>elts \<kappa>. P i} = {i\<in>elts \<kappa>. \<not> P i}" for P by blast
  then show "eventually P measure_filter \<or> eventually (\<lambda>i. \<not> P i) measure_filter" for P
    using decides[of "{i\<in>elts \<kappa>. P i}"] by (auto simp: eventually_measure)
  fix P :: "nat \<Rightarrow> V \<Rightarrow> bool"
  assume "\<And>n. eventually (P n) measure_filter"
  then have "{i\<in>elts \<kappa>. P n i} \<in> U" for n by (simp add: eventually_measure)
  moreover have "(UNIV :: nat set) \<prec> elts \<kappa>"
    using lt_Card_imp_lesspoll[OF uncountable cardinal Ord_\<omega>]
    by (simp add: \<omega>_def inj_ord_of_nat)
  ultimately show "eventually (\<lambda>i. \<forall>n. P n i) measure_filter"
    using indexed_intersection[where D="UNIV :: nat set" and F="\<lambda>n. {i\<in>elts \<kappa>. P n i}"]
    by (simp add: eventually_measure)
qed

lemma identity_class_not_diagonal:
  "ultra_class measure_filter id \<notin> range (diagonal measure_filter)"
proof
  assume "ultra_class measure_filter id \<in> range (diagonal measure_filter)"
  then obtain a where "{i\<in>elts \<kappa>. i = a} \<in> U"
    by (auto simp: ultra_class_eq_iff eventually_measure)
  then show False using proper nonprincipal[of a]
    by (cases "a \<in> elts \<kappa>") (simp_all add: Collect_conj_eq)
qed

end

theorem measurable_elementary_ultrapower:
  assumes "measurable_cardinal \<kappa>"
  obtains U F where "cardinal_measure \<kappa> U" "F = cardinal_measure.measure_filter \<kappa> U"
    "wf (ultrapower_rel F universe_membership)"
    "\<And>e p. ultrapower_satisfies F universe_membership (\<lambda>x. diagonal F (e x)) p
           \<longleftrightarrow> satisfies UNIV universe_membership e p"
    "ultra_class F id \<notin> range (diagonal F)"
proof -
  obtain U where "cardinal_measure \<kappa> U"
    using assms unfolding measurable_cardinal_def by blast
  then interpret cardinal_measure \<kappa> U .
  show thesis
    by (rule that[OF \<open>cardinal_measure \<kappa> U\<close> refl measure.wf_ultrapower[OF foundation]
                     measure.elementary_diagonal identity_class_not_diagonal])
qed

end
