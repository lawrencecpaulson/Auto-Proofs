section \<open>The transitive collapse of the measurable ultrapower\<close>

theory Ultrapower_Collapse
  imports Measurable_Ultrapower Measurable_Tree_Property
begin

subsection \<open>The Mostowski collapse for a set-like relation\<close>

locale set_like_collapse =
  fixes D :: "'a set" and r :: "('a \<times> 'a) set"
  assumes well_founded: "wf r"
    and set_like: "x \<in> D \<Longrightarrow> small {u \<in> D. (u,x) \<in> r}"
    and extensional: "\<lbrakk>x \<in> D; y \<in> D; \<And>u. u \<in> D \<Longrightarrow> (u,x) \<in> r \<longleftrightarrow> (u,y) \<in> r\<rbrakk> \<Longrightarrow> x = y"
begin

abbreviation collapse where "collapse \<equiv> ordermap D r"

lemma elts_collapse:
  assumes "x \<in> D"
  shows "elts (collapse x) = collapse ` {u \<in> D. (u,x) \<in> r}"
  by (subst ordermap[OF well_founded]) (simp add: set_like[OF assms])

lemma collapse_injective:
  assumes "x \<in> D" "y \<in> D" "collapse x = collapse y"
  shows "x = y"
  using well_founded assms
proof (induction x arbitrary: y rule: wf_induct_rule)
  case (less x)
  have eq: "collapse ` {u \<in> D. (u,x) \<in> r} = collapse ` {v \<in> D. (v,y) \<in> r}"
    using elts_collapse[OF less.prems(1)] elts_collapse[OF less.prems(2)] less.prems(3) by simp
  show ?case
  proof (rule extensional[OF less.prems(1,2)])
    fix u assume "u \<in> D"
    show "(u,x) \<in> r \<longleftrightarrow> (u,y) \<in> r"
    proof
      assume "(u,x) \<in> r"
      with eq \<open>u \<in> D\<close> obtain v where "v \<in> D" "(v,y) \<in> r" "collapse u = collapse v" by blast
      with less.IH[OF \<open>(u,x) \<in> r\<close> \<open>u \<in> D\<close> \<open>v \<in> D\<close>] show "(u,y) \<in> r" by simp
    next
      assume "(u,y) \<in> r"
      with \<open>u \<in> D\<close> have "collapse u \<in> collapse ` {v \<in> D. (v,x) \<in> r}"
        unfolding eq by blast
      then obtain v where "v \<in> D" "(v,x) \<in> r" "collapse v = collapse u" by auto
      with less.IH[OF \<open>(v,x) \<in> r\<close> \<open>v \<in> D\<close> \<open>u \<in> D\<close>] show "(u,x) \<in> r" by simp
    qed
  qed
qed

lemma collapse_membership:
  assumes "x \<in> D" "y \<in> D"
  shows "collapse x \<in> elts (collapse y) \<longleftrightarrow> (x,y) \<in> r"
  unfolding elts_collapse[OF assms(2)] using assms collapse_injective by blast

lemma collapse_transitive:
  "a \<in> collapse ` D \<Longrightarrow> elts a \<subseteq> collapse ` D"
  using elts_collapse by blast

theorem collapse_satisfies:
  assumes "range e \<subseteq> D"
  shows "set_satisfies (collapse ` D) (collapse \<circ> e) p \<longleftrightarrow> satisfies D r e p"
  using assms
proof (induction p arbitrary: e)
  case (Exists i p)
  have point: "set_satisfies (collapse ` D) ((collapse \<circ> e)(i:=collapse x)) p
             \<longleftrightarrow> satisfies D r (e(i:=x)) p" if "x \<in> D" for x
  proof -
    have "range (e(i:=x)) \<subseteq> D" using Exists.prems that by (auto simp: image_subset_iff)
    have upd: "(collapse \<circ> e)(i:=collapse x) = collapse \<circ> (e(i:=x))"
      by (rule HOL.ext) (simp add: comp_def)
    show ?thesis unfolding upd by (rule Exists.IH[where e="e(i:=x)", OF \<open>range (e(i:=x)) \<subseteq> D\<close>])
  qed
  show ?case using point by (auto simp: comp_def)
qed (auto simp: collapse_membership image_subset_iff intro: collapse_injective)

end

subsection \<open>Predecessors of an ultrapower class\<close>

definition same_members_fm where
  "same_members_fm = Neg (Exists 2 (Neg (Conj
    (Neg (Conj (Member 2 0) (Neg (Member 2 1))))
    (Neg (Conj (Member 2 1) (Neg (Member 2 0)))))))"

lemma satisfies_same_members:
  "satisfies D r e same_members_fm \<longleftrightarrow>
   (\<forall>u\<in>D. (u,e 0) \<in> r \<longleftrightarrow> (u,e 1) \<in> r)"
  by (auto simp: same_members_fm_def)

context cardinal_measure
begin

abbreviation classes where "classes \<equiv> range (ultra_class measure_filter :: (V \<Rightarrow> V) \<Rightarrow> _)"
abbreviation ultrapower_mem where "ultrapower_mem \<equiv> ultrapower_rel measure_filter universe_membership"

lemma eventually_in_carrier: "eventually (\<lambda>i. i \<in> elts \<kappa>) measure_filter"
  by (simp add: eventually_measure carrier)

theorem small_ultrapower_predecessors:
  assumes "X \<in> classes"
  shows "small {Y \<in> classes. (Y,X) \<in> ultrapower_mem}"
proof -
  from assms obtain f where X: "X = ultra_class measure_filter f" by blast
  let ?B = "VPi \<kappa> (\<lambda>i. vinsert 0 (f i))"
  let ?class = "\<lambda>h. ultra_class measure_filter (app h)"
  have "{Y \<in> classes. (Y,X) \<in> ultrapower_mem} \<subseteq> ?class ` elts ?B"
  proof
    fix Y assume "Y \<in> {Y \<in> classes. (Y,X) \<in> ultrapower_mem}"
    then obtain g where Y: "Y = ultra_class measure_filter g" and
      mem: "eventually (\<lambda>i. g i \<in> elts (f i)) measure_filter" unfolding X
      by (auto simp: ultrapower_rel_iff)
    let ?h = "\<lambda>i. if g i \<in> elts (f i) then g i else 0"
    have code: "VLambda \<kappa> ?h \<in> elts ?B" by (rule VPi_I) simp
    have "eventually (\<lambda>i. g i = app (VLambda \<kappa> ?h) i) measure_filter"
      using mem eventually_in_carrier by eventually_elim simp
    then have "Y = ?class (VLambda \<kappa> ?h)" by (simp add: Y ultra_class_eq_iff)
    with code show "Y \<in> ?class ` elts ?B" by blast
  qed
  then show ?thesis by (rule smaller_than_small[rotated]) simp
qed

lemma ultrapower_extensional:
  assumes "X \<in> classes" "Y \<in> classes"
    and agree: "\<And>u. u \<in> classes \<Longrightarrow> (u,X) \<in> ultrapower_mem \<longleftrightarrow> (u,Y) \<in> ultrapower_mem"
  shows "X = Y"
proof -
  obtain f g where X: "X = ultra_class measure_filter f" and Y: "Y = ultra_class measure_filter g"
    using assms(1,2) by blast
  let ?e = "(\<lambda>_. g)(0:=f)"
  have "ultrapower_satisfies measure_filter universe_membership (\<lambda>x. ultra_class measure_filter (?e x)) same_members_fm"
    using agree unfolding X Y by (simp add: satisfies_same_members)
  then have "eventually (\<lambda>i. set_satisfies UNIV (\<lambda>x. ?e x i) same_members_fm) measure_filter"
    by (subst (asm) measure.Los)
  then have "eventually (\<lambda>i. f i = g i) measure_filter"
    by eventually_elim (auto simp: satisfies_same_members)
  then show ?thesis by (simp add: X Y ultra_class_eq_iff)
qed

sublocale quotient: set_like_collapse classes ultrapower_mem
  by unfold_locales (rule measure.wf_ultrapower[OF foundation], rule small_ultrapower_predecessors, assumption,
      rule ultrapower_extensional, assumption+)

definition ultrapower_target :: "V set" where "ultrapower_target = quotient.collapse ` classes"
definition ultrapower_embedding :: "V \<Rightarrow> V" where
  "ultrapower_embedding x = quotient.collapse (diagonal measure_filter x)"

abbreviation ultra_value where "ultra_value f \<equiv> quotient.collapse (ultra_class measure_filter f)"

lemma target_range: "ultrapower_target = range ultra_value"
  unfolding ultrapower_target_def by blast

lemma ultra_value_mem:
  "ultra_value f \<in> elts (ultra_value g) \<longleftrightarrow> eventually (\<lambda>i. f i \<in> elts (g i)) measure_filter"
  by (simp add: quotient.collapse_membership ultrapower_rel_iff)

lemma ultra_value_eq:
  "ultra_value f = ultra_value g \<longleftrightarrow> eventually (\<lambda>i. f i = g i) measure_filter"
  unfolding ultra_class_eq_iff[symmetric]
  by (intro iffI quotient.collapse_injective[OF rangeI rangeI]) simp_all

theorem collapsed_Los:
  "set_satisfies ultrapower_target (\<lambda>x. ultra_value (e x)) p
    \<longleftrightarrow> eventually (\<lambda>i. set_satisfies UNIV (\<lambda>x. e x i) p) measure_filter"
proof -
  let ?g = "\<lambda>x. ultra_class measure_filter (e x)"
  have "range ?g \<subseteq> classes" by blast
  from quotient.collapse_satisfies[OF this, of p] measure.Los[where e=e and p=p and r=universe_membership]
  show ?thesis unfolding ultrapower_target_def by (simp add: comp_def)
qed

lemma embedding_in_target [intro]: "ultrapower_embedding x \<in> ultrapower_target"
  unfolding ultrapower_target_def ultrapower_embedding_def by blast

lemma target_transitive: "x \<in> ultrapower_target \<Longrightarrow> elts x \<subseteq> ultrapower_target"
  unfolding ultrapower_target_def by (rule quotient.collapse_transitive)

theorem embedding_elementary:
  "set_satisfies ultrapower_target (ultrapower_embedding \<circ> e) p \<longleftrightarrow> set_satisfies UNIV e p"
  using collapsed_Los[where e="\<lambda>x _. e x" and p=p]
  by (simp add: ultrapower_embedding_def comp_def measure.proper)

lemma embedding_mem [simp]:
  "ultrapower_embedding x \<in> elts (ultrapower_embedding y) \<longleftrightarrow> x \<in> elts y"
  using embedding_elementary[where p="Member 0 1" and e="(\<lambda>_. y)(0:=x)"] by simp

lemma ultra_value_ordinal:
  "Ord (ultra_value f) \<longleftrightarrow> eventually (\<lambda>i. Ord (f i)) measure_filter"
proof -
  have env: "range (\<lambda>_. ultra_value f) \<subseteq> ultrapower_target" unfolding target_range by blast
  have "set_satisfies UNIV (\<lambda>_. x) ordinal_formula \<longleftrightarrow> Ord x" for x
    by (simp add: ordinal_formula_absolute)
  with collapsed_Los[where e="\<lambda>_. f" and p=ordinal_formula]
    ordinal_formula_absolute[OF env target_transitive] show ?thesis by simp
qed

lemma embedding_ordinal [simp]: "Ord (ultrapower_embedding x) \<longleftrightarrow> Ord x"
  by (simp add: ultrapower_embedding_def ultra_value_ordinal measure.proper)

lemma embedding_increasing: "Ord a \<Longrightarrow> a \<le> ultrapower_embedding a"
proof (induction a rule: Ord_induct)
  case (step a)
  have "x \<in> elts (ultrapower_embedding a)" if "x \<in> elts a" for x
  proof -
    have "Ord x" using step.hyps that by (rule Ord_in_Ord)
    with step.IH[OF that] have "x = ultrapower_embedding x \<or> x \<in> elts (ultrapower_embedding x)"
      by (metis embedding_ordinal Ord_mem_iff_lt le_neq_trans)
    with that step.hyps show ?thesis
      by (metis embedding_mem embedding_ordinal Ord_trans)
  qed
  then show ?case by (rule vsubsetI)
qed

theorem target_contains_ordinals: "Ord a \<Longrightarrow> a \<in> ultrapower_target"
proof -
  assume "Ord a"
  then have "succ a \<le> ultrapower_embedding (succ a)" using embedding_increasing Ord_succ by blast
  then have "a \<in> elts (ultrapower_embedding (succ a))" by (rule vsubsetD) simp
  with target_transitive[OF embedding_in_target] show ?thesis by blast
qed

subsection \<open>The critical point\<close>

lemma embedding_small_set:
  assumes "elts a \<prec> elts \<kappa>"
  shows "elts (ultrapower_embedding a) = ultrapower_embedding ` elts a"
proof
  show "elts (ultrapower_embedding a) \<subseteq> ultrapower_embedding ` elts a"
  proof
    fix y assume "y \<in> elts (ultrapower_embedding a)"
    then obtain g where y: "y = quotient.collapse (ultra_class measure_filter g)"
      and pred: "(ultra_class measure_filter g, diagonal measure_filter a) \<in> ultrapower_mem"
      unfolding ultrapower_embedding_def quotient.elts_collapse[OF rangeI] by blast
    let ?B = "{i\<in>elts \<kappa>. g i \<in> elts a}"
    have "?B \<in> U" using pred by (simp add: ultrapower_rel_iff eventually_measure)
    moreover have "g ` ?B \<subseteq> elts a" by blast
    ultimately obtain x where "x \<in> elts a" and fibre: "{i \<in> ?B. g i = x} \<in> U"
      by (rule large_fibre[OF _ assms])
    have "{i \<in> elts \<kappa>. g i = x} \<in> U" by (rule upward[OF fibre]) auto
    then have "ultra_class measure_filter g = diagonal measure_filter x"
      by (simp add: ultra_class_eq_iff eventually_measure)
    with y \<open>x \<in> elts a\<close> show "y \<in> ultrapower_embedding ` elts a"
      unfolding ultrapower_embedding_def by (intro image_eqI[where x=x]) simp_all
  qed
qed auto

theorem embedding_fixes_below:
  assumes "a \<in> elts \<kappa>"
  shows "ultrapower_embedding a = a"
  using Ord_in_Ord[OF ordinal assms] assms
proof (induction a rule: Ord_induct)
  case (step a)
  have "elts a \<prec> elts \<kappa>" by (rule mem_Card_imp_lesspoll[OF step.prems cardinal])
  moreover have "ultrapower_embedding y = y" if "y \<in> elts a" for y
    by (rule step.IH[OF that]) (rule Ord_trans[OF that step.prems ordinal])
  then have "ultrapower_embedding ` elts a = elts a" by (simp cong: image_cong)
  ultimately have "elts (ultrapower_embedding a) = elts a" using embedding_small_set by simp
  then show ?case by (rule ZFC_in_HOL.ext)
qed

theorem embedding_moves_measure: "\<kappa> < ultrapower_embedding \<kappa>"
proof -
  let ?id = "quotient.collapse (ultra_class measure_filter id)"
  have id_mem: "?id \<in> elts (ultrapower_embedding \<kappa>)" unfolding ultrapower_embedding_def
    by (simp add: quotient.collapse_membership ultrapower_rel_iff eventually_in_carrier)
  have "?id \<notin> elts \<kappa>"
  proof
    assume "?id \<in> elts \<kappa>"
    then have "?id = ultrapower_embedding ?id" by (simp add: embedding_fixes_below)
    then have "ultra_class measure_filter id = diagonal measure_filter ?id"
      unfolding ultrapower_embedding_def by (rule quotient.collapse_injective[OF rangeI rangeI])
    with identity_class_not_diagonal show False by blast
  qed
  with id_mem embedding_increasing[OF ordinal] show ?thesis by (auto simp: less_le)
qed

end

theorem measurable_transitive_embedding:
  assumes "measurable_cardinal \<kappa>"
  obtains M and j :: "V \<Rightarrow> V" where
    "\<And>x. x \<in> M \<Longrightarrow> elts x \<subseteq> M" "\<And>a. Ord a \<Longrightarrow> a \<in> M" "range j \<subseteq> M"
    "\<And>e p. set_satisfies M (j \<circ> e) p \<longleftrightarrow> set_satisfies UNIV e p"
    "\<And>a. a \<in> elts \<kappa> \<Longrightarrow> j a = a" "\<kappa> < j \<kappa>"
proof -
  obtain U where "cardinal_measure \<kappa> U" using assms unfolding measurable_cardinal_def by blast
  then interpret cardinal_measure \<kappa> U .
  show thesis by (rule that[OF target_transitive target_contains_ordinals _ embedding_elementary
                               embedding_fixes_below embedding_moves_measure]) auto
qed

end
