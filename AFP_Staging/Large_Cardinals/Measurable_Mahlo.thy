section \<open>Measurable cardinals are Mahlo\<close>

theory Measurable_Mahlo
  imports Normal_Measure
begin

lemma short_unbounded_sequence:
  assumes "Card a" "\<omega> \<le> a" "\<not> regular_cardinal a"
  obtains d g where "d \<in> elts a" "g ` elts d \<subseteq> elts a" "\<And>b. b \<in> elts a \<Longrightarrow> \<not> g ` elts d \<subseteq> elts b"
proof -
  obtain A where "A \<subseteq> elts a" "A \<prec> elts a" and unbounded: "\<forall>b\<in>elts a. \<not> A \<subseteq> elts b"
    using assms unfolding regular_cardinal_def by blast
  then have small: "small A" by (blast intro: down)
  let ?d = "vcard (ZFC_in_HOL.set A)"
  have "?d < a" using \<open>A \<prec> elts a\<close> small by (simp add: vcard_less_iff_lesspoll[OF assms(1)])
  then have "?d \<in> elts a" using Card_is_Ord[OF assms(1)] by (simp add: Ord_mem_iff_lt)
  moreover obtain g where "g ` elts ?d = A"
    using cardinal_eqpoll[of "ZFC_in_HOL.set A"] small unfolding eqpoll_def bij_betw_def by auto
  ultimately show thesis using \<open>A \<subseteq> elts a\<close> unbounded by (intro that[of ?d g]) auto
qed

context normal_measure
begin

lemma strong_limits_in_measure: "{a\<in>elts \<kappa>. strong_limit_cardinal a} \<in> U"
proof -
  from closure_points[where f="\<lambda>b. vcard (VPow b)", OF strong_limit_power_below[OF strong_limit]] show ?thesis
    by (rule upward) (auto intro: strong_limit_of_power_closure Ord_in_Ord[OF ordinal])
qed

text \<open>On a set of measure one, a family of regressive sequences of a
  fixed short length has bounded range. Normality makes every coordinate
  constant on a large set, and completeness lets us impose all those
  coordinates at once.\<close>

lemma short_sequences_bounded:
  assumes "S \<in> U" "d \<in> elts \<kappa>"
    and regressive: "\<And>a i. \<lbrakk>a \<in> S; i \<in> elts d\<rbrakk> \<Longrightarrow> g a i \<in> elts a"
  obtains a b where "a \<in> S" "b \<in> elts a" "g a ` elts d \<subseteq> elts b"
proof -
  have "\<exists>x\<in>elts \<kappa>. {a\<in>S. g a i = x} \<in> U" if "i \<in> elts d" for i
    by (rule normal[OF \<open>S \<in> U\<close>]) (use that regressive in blast)
  then obtain t where fibres: "\<And>i. i \<in> elts d \<Longrightarrow> t i \<in> elts \<kappa> \<and> {a\<in>S. g a i = t i} \<in> U"
    unfolding Bex_def by metis
  have size: "elts d \<prec> elts \<kappa>" by (rule mem_Card_imp_lesspoll[OF assms(2) cardinal])
  have "t ` elts d \<prec> elts \<kappa>" by (rule lesspoll_trans1[OF image_lepoll size])
  moreover have "t ` elts d \<subseteq> elts \<kappa>" using fibres by blast
  ultimately obtain b where "b \<in> elts \<kappa>" and bound: "t ` elts d \<subseteq> elts b"
    using regular unfolding regular_cardinal_def by blast
  obtain a where "a \<in> S \<inter> ordinal_tail \<kappa> b" and "\<And>i. i \<in> elts d \<Longrightarrow> a \<in> {a\<in>S. g a i = t i}"
    by (rule common_point[OF measure_Int[OF assms(1) tail_in_measure[OF \<open>b \<in> elts \<kappa>\<close>]] size])
       (use fibres in auto)
  with bound show thesis by (intro that[of a b]) auto
qed

theorem inaccessibles_in_measure: "{a\<in>elts \<kappa>. strongly_inaccessible a} \<in> U" (is "?I \<in> U")
proof (rule ccontr)
  assume "?I \<notin> U"
  then have "elts \<kappa> - ?I \<in> U" by (rule decides[rotated]) auto
  let ?S = "(elts \<kappa> - ?I) \<inter> (ordinal_tail \<kappa> \<omega> \<inter> {a\<in>elts \<kappa>. strong_limit_cardinal a})"
  have large: "?S \<in> U" by (rule measure_Int[OF \<open>elts \<kappa> - ?I \<in> U\<close> measure_Int[OF above_omega strong_limits_in_measure]])
  let ?P = "\<lambda>a d g. d \<in> elts a \<and> g ` elts d \<subseteq> elts a \<and> (\<forall>b\<in>elts a. \<not> g ` elts d \<subseteq> elts b)"
  have "\<exists>d g. ?P a d g" if "a \<in> ?S" for a
  proof -
    have "Card a" "\<omega> < a" "\<not> regular_cardinal a" using that ordinal
      by (auto simp: strong_limit_cardinal_def strongly_inaccessible_def dest: Ord_in_Ord OrdmemD)
    then obtain d g where "d \<in> elts a" "g ` elts d \<subseteq> elts a"
      "\<And>b. b \<in> elts a \<Longrightarrow> \<not> g ` elts d \<subseteq> elts b"
      by (rule short_unbounded_sequence[OF _ less_imp_le]) blast
    then show ?thesis by (intro exI[of _ d] exI[of _ g]) simp
  qed
  then have "\<forall>a\<in>?S. \<exists>d g. ?P a d g" by blast
  then obtain d g where seq: "\<forall>a\<in>?S. ?P a (d a) (g a)"
    by (simp only: bchoice_iff) blast
  from normal[OF large, where f=d] seq obtain j where "j \<in> elts \<kappa>" and large': "{a\<in>?S. d a=j} \<in> U" by blast
  have regressive: "g a i \<in> elts a" if "a \<in> {a\<in>?S. d a=j}" "i \<in> elts j" for a i
    using seq that by blast
  obtain a b where "a \<in> {a\<in>?S. d a = j}" "b \<in> elts a" "g a ` elts j \<subseteq> elts b"
    by (rule short_sequences_bounded[OF large' \<open>j \<in> elts \<kappa>\<close> regressive])
  with seq show False by blast
qed

end

theorem measurable_imp_mahlo: "measurable_cardinal k \<Longrightarrow> mahlo_cardinal k"
proof -
  assume "measurable_cardinal k"
  then obtain U where "normal_measure k U" using measurable_normal_measure by blast
  then interpret normal_measure k U .
  have "stationary_in k {a\<in>elts k. strongly_inaccessible a}" unfolding stationary_in_def
    using measure_intersects[OF inaccessibles_in_measure] clubs_in_measure by blast
  with \<open>measurable_cardinal k\<close> show ?thesis unfolding mahlo_cardinal_def
    using measurable_imp_strongly_inaccessible by blast
qed

corollary measurable_inaccessibles_unbounded:
  assumes "measurable_cardinal k" "a \<in> elts k"
  obtains b where "b \<in> elts k" "a \<in> elts b" "strongly_inaccessible b"
  by (rule mahlo_inaccessibles_unbounded[OF measurable_imp_mahlo[OF assms(1)] assms(2)]) (rule that)

end
