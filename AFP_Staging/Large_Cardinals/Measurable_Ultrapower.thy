section \<open>Ultrapowers by measures\<close>

theory Measurable_Ultrapower
  imports Large_Cardinals "HOL-Nonstandard_Analysis.Free_Ultrafilter"
begin

subsection \<open>The quotient by almost-everywhere equality\<close>

definition ultra_class :: "'i filter \<Rightarrow> ('i \<Rightarrow> 'a) \<Rightarrow> ('i \<Rightarrow> 'a) set" where
  "ultra_class F f = {g. eventually (\<lambda>i. f i = g i) F}"

lemma ultra_class_eq_iff:
  "ultra_class F f = ultra_class F g \<longleftrightarrow> eventually (\<lambda>i. f i = g i) F"
proof
  assume "ultra_class F f = ultra_class F g"
  moreover have "g \<in> ultra_class F g" by (simp add: ultra_class_def)
  ultimately have "g \<in> ultra_class F f" by simp
  then show "eventually (\<lambda>i. f i = g i) F" by (simp add: ultra_class_def)
next
  assume "eventually (\<lambda>i. f i = g i) F"
  then have "eventually (\<lambda>i. f i = h i) F \<longleftrightarrow> eventually (\<lambda>i. g i = h i) F" for h
    by (rule eventually_cong) simp
  then show "ultra_class F f = ultra_class F g" by (simp add: ultra_class_def)
qed

definition ultrapower_rel where
  "ultrapower_rel F r =
     {(ultra_class F f, ultra_class F g) |f g. eventually (\<lambda>i. (f i, g i) \<in> r) F}"

lemma ultrapower_rel_iff:
  "(ultra_class F f, ultra_class F g) \<in> ultrapower_rel F r \<longleftrightarrow>
   eventually (\<lambda>i. (f i, g i) \<in> r) F"
proof
  assume "(ultra_class F f, ultra_class F g) \<in> ultrapower_rel F r"
  then obtain h k where "ultra_class F f = ultra_class F h"
    and "ultra_class F g = ultra_class F k"
    and "eventually (\<lambda>i. (h i, k i) \<in> r) F" by (auto simp: ultrapower_rel_def)
  then show "eventually (\<lambda>i. (f i, g i) \<in> r) F"
    unfolding ultra_class_eq_iff by eventually_elim simp
qed (auto simp: ultrapower_rel_def)

subsection \<open>First-order formulas in the language of membership\<close>

text \<open>Variables are numbered. An existential quantifier binds the given variable
  by updating its assignment. The domain argument lets the same semantics
  interpret quantifiers over the universe and over the quotient.\<close>

datatype membership_formula =
    Equal nat nat | Member nat nat
  | Neg membership_formula | Conj membership_formula membership_formula
  | Exists nat membership_formula

primrec satisfies ::
  "'a set \<Rightarrow> ('a \<times> 'a) set \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> membership_formula \<Rightarrow> bool" where
    "satisfies D r e (Equal x y) = (e x = e y)"
  | "satisfies D r e (Member x y) = ((e x, e y) \<in> r)"
  | "satisfies D r e (Neg p) = (\<not> satisfies D r e p)"
  | "satisfies D r e (Conj p q) = (satisfies D r e p \<and> satisfies D r e q)"
  | "satisfies D r e (Exists x p) = (\<exists>a\<in>D. satisfies D r (e(x := a)) p)"

abbreviation ultrapower_satisfies where
  "ultrapower_satisfies F r \<equiv> satisfies (range (ultra_class F)) (ultrapower_rel F r)"

text \<open>A formula holds in the ultrapower exactly when it holds at almost every
  index. For an existential quantifier, choice assembles the pointwise
  witnesses into one function representing a witness in the ultrapower.\<close>

theorem (in ultrafilter) Los:
  "ultrapower_satisfies F r (\<lambda>x. ultra_class F (e x)) p
   \<longleftrightarrow> eventually (\<lambda>i. satisfies UNIV r (\<lambda>x. e x i) p) F"
proof (induction p arbitrary: e)
  case (Exists x p)
  have classes: "(\<lambda>y. ultra_class F (e y))(x := ultra_class F g) =
                 (\<lambda>y. ultra_class F ((e(x := g)) y))" for g
    by (auto simp: fun_eq_iff)
  have update_at: "(\<lambda>y. (e(x := g)) y i) = (\<lambda>y. e y i)(x := g i)" for g i
    by (auto simp: fun_eq_iff)
  show ?case
    by (simp add: classes Exists.IH update_at eventually_ex del: fun_upd_apply)
qed (simp_all add: ultra_class_eq_iff ultrapower_rel_iff
                   eventually_not_iff eventually_conj_iff)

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
proof (unfold wf_iff_no_infinite_down_chain, rule notI)
  assume "\<exists>X. \<forall>n. (X (Suc n), X n) \<in> ultrapower_rel F r"
  then obtain X where chain: "\<And>n. (X (Suc n), X n) \<in> ultrapower_rel F r" by blast
  then have "\<forall>n. \<exists>g. X n = ultra_class F g" unfolding ultrapower_rel_def by blast
  then obtain f where reps: "\<And>n. X n = ultra_class F (f n)" by metis
  have "eventually (\<lambda>i. (f (Suc n) i, f n i) \<in> r) F" for n
    using chain[of n] by (simp only: reps ultrapower_rel_iff)
  then have "eventually (\<lambda>i. \<forall>n. (f (Suc n) i, f n i) \<in> r) F"
    by (rule countable_complete)
  then obtain i where "\<forall>n. (f (Suc n) i, f n i) \<in> r"
    using eventually_happens proper by blast
  then have "\<exists>g. \<forall>n. (g (Suc n), g n) \<in> r" by (rule exI[of _ "\<lambda>n. f n i"])
  with \<open>wf r\<close> show False by (simp add: wf_iff_no_infinite_down_chain)
qed

end

subsection \<open>The ultrapower of the set-theoretic universe\<close>

abbreviation universe_membership :: "(V \<times> V) set" where
  "universe_membership \<equiv> {(x,y). x \<in> elts y}"

context cardinal_measure
begin

definition measure_filter :: "V filter" where
  "measure_filter = Abs_filter (\<lambda>P. {i\<in>elts \<kappa>. P i} \<in> U)"

lemma eventually_measure: "eventually P measure_filter \<longleftrightarrow> {i\<in>elts \<kappa>. P i} \<in> U"
proof (unfold measure_filter_def, rule eventually_Abs_filter, rule is_filter.intro)
  fix P Q :: "V \<Rightarrow> bool"
  assume "{i\<in>elts \<kappa>. P i} \<in> U" "{i\<in>elts \<kappa>. Q i} \<in> U"
  then show "{i\<in>elts \<kappa>. P i \<and> Q i} \<in> U"
    using measure_Int[of "{i\<in>elts \<kappa>. P i}" "{i\<in>elts \<kappa>. Q i}"]
    by (simp add: Int_def conj_left_commute)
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
  moreover have "(UNIV :: nat set) \<approx> elts \<omega>"
    using inj_on_image_eqpoll_self[OF inj_ord_of_nat] by (simp add: \<omega>_def eqpoll_sym)
  then have "(UNIV :: nat set) \<prec> elts \<kappa>"
    using lt_Card_imp_lesspoll[OF uncountable cardinal Ord_\<omega>] by (rule eq_lesspoll_trans)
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
  moreover have "{i\<in>elts \<kappa>. i = a} = (if a \<in> elts \<kappa> then {a} else {})" by auto
  ultimately show False using proper nonprincipal by (auto split: if_splits)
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
