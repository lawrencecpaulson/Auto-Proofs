section \<open>Set codes for cardinal measures\<close>

theory Coded_Measures
  imports Large_Cardinals.Large_Cardinals
begin

definition measure_intersection where
  "measure_intersection k t = ZFC_in_HOL.set {i\<in>elts k. \<forall>a\<in>elts t. i \<in> elts a}"

definition coded_measure where
  "coded_measure k u \<longleftrightarrow>
    Card k \<and> \<omega> \<in> elts k \<and> k \<in> elts u \<and> 0 \<notin> elts u \<and>
    (\<forall>a\<in>elts u. a \<le> k) \<and>
    (\<forall>a\<in>elts u. \<forall>b. a \<le> b \<longrightarrow> b \<le> k \<longrightarrow> b \<in> elts u) \<and>
    (\<forall>a. a \<le> k \<longrightarrow> a \<notin> elts u \<longrightarrow> ZFC_in_HOL.set (elts k - elts a) \<in> elts u) \<and>
    (\<forall>i\<in>elts k. ZFC_in_HOL.set {i} \<notin> elts u) \<and>
    (\<forall>t. t \<le> u \<longrightarrow> elts t \<prec> elts k \<longrightarrow> measure_intersection k t \<in> elts u)"

lemma elts_family_code:
  assumes "F \<subseteq> Pow (elts k)"
  shows "elts (ZFC_in_HOL.set (ZFC_in_HOL.set ` F)) = ZFC_in_HOL.set ` F"
proof -
  have "ZFC_in_HOL.set ` F \<subseteq> elts (VPow k)" using assms
    by (auto simp: less_eq_V_def split: if_splits) blast
  then show ?thesis by (simp add: down)
qed

lemma mem_family_code:
  assumes "F \<subseteq> Pow (elts k)"
  shows "a \<in> elts (ZFC_in_HOL.set (ZFC_in_HOL.set ` F)) \<longleftrightarrow> elts a \<in> F"
  unfolding elts_family_code[OF assms] using assms
  by (auto simp: image_iff) (metis PowD down subsetD, metis set_of_elts)

lemma family_size:
  "elts ` elts t \<prec> B \<longleftrightarrow> elts t \<prec> B"
  by (rule inj_on_image_lesspoll_1) (metis inj_onI set_of_elts)

lemma (in cardinal_measure) code_measure: "coded_measure \<kappa> (ZFC_in_HOL.set (ZFC_in_HOL.set ` U))"
proof -
  let ?u = "ZFC_in_HOL.set (ZFC_in_HOL.set ` U)"
  have family: "U \<subseteq> Pow (elts \<kappa>)" using subsets by blast
  have iff: "a \<in> elts ?u \<longleftrightarrow> elts a \<in> U" for a by (rule mem_family_code[OF family])
  have complete': "measure_intersection \<kappa> t \<in> elts ?u" if "t \<le> ?u" "elts t \<prec> elts \<kappa>" for t
  proof -
    have "elts ` elts t \<subseteq> U" using that(1) iff by (auto simp: less_eq_V_def)
    from complete[OF this] that(2) show ?thesis unfolding iff by (simp add: family_size measure_intersection_def)
  qed
  have omega: "\<omega> \<in> elts \<kappa>" using uncountable ordinal by (simp add: Ord_mem_iff_lt)
  show ?thesis unfolding coded_measure_def
    apply (intro conjI allI ballI impI)
    apply (rule cardinal)
    apply (rule omega)
    prefer 7 apply (rule complete', assumption+)
    unfolding iff less_eq_V_def
    apply (simp_all only: elts_0 elts_of_set small_diff small_insert_iff small_empty if_True)
    by (fact carrier proper subsets upward decides nonprincipal)+
qed

lemma decode_measure:
  assumes "coded_measure k u"
  shows "cardinal_measure k (elts ` elts u)"
proof -
  have iff: "A \<in> elts ` elts u \<longleftrightarrow> ZFC_in_HOL.set A \<in> elts u" if "small A" for A
  proof
    assume "A \<in> elts ` elts u"
    then show "ZFC_in_HOL.set A \<in> elts u" by auto
  next
    assume "ZFC_in_HOL.set A \<in> elts u"
    then have "elts (ZFC_in_HOL.set A) \<in> elts ` elts u" by (rule imageI)
    with that show "A \<in> elts ` elts u" by simp
  qed
  have bounds: "a \<le> k" if "a \<in> elts u" for a using assms that by (simp add: coded_measure_def)
  show ?thesis
  proof
    show "Card k" using assms by (simp add: coded_measure_def)
    then show "\<omega> < k" using assms by (auto simp: coded_measure_def dest: OrdmemD Card_is_Ord)
    show "elts k \<in> elts ` elts u" "{} \<notin> elts ` elts u" using assms
      by (simp_all add: iff coded_measure_def)
    show "A \<subseteq> elts k" if "A \<in> elts ` elts u" for A using that bounds by (auto simp: less_eq_V_def)
    show "B \<in> elts ` elts u" if "A \<in> elts ` elts u" "A \<subseteq> B" "B \<subseteq> elts k" for A B
    proof -
      have sm: "small A" "small B" using that by (meson down subset_trans)+
      have "ZFC_in_HOL.set A \<in> elts u" using iff[OF sm(1)] that(1) by blast
      moreover have "ZFC_in_HOL.set A \<le> ZFC_in_HOL.set B" "ZFC_in_HOL.set B \<le> k"
        using that sm by (simp_all add: less_eq_V_def)
      ultimately have "ZFC_in_HOL.set B \<in> elts u" using assms unfolding coded_measure_def by blast
      then show ?thesis using iff[OF sm(2)] by blast
    qed
    show "elts k - A \<in> elts ` elts u" if "A \<subseteq> elts k" "A \<notin> elts ` elts u" for A
    proof -
      have small: "small A" by (rule down[OF that(1)])
      have "ZFC_in_HOL.set A \<le> k" using that small by (simp add: less_eq_V_def)
      moreover have "ZFC_in_HOL.set A \<notin> elts u" using that iff[OF small] by blast
      ultimately have "ZFC_in_HOL.set (elts k - elts (ZFC_in_HOL.set A)) \<in> elts u"
        using assms unfolding coded_measure_def by blast
      then show ?thesis using iff[OF small_diff, of k A] small by simp
    qed
    show "{i} \<notin> elts ` elts u" if "i \<in> elts k" for i
      using that assms by (simp add: iff coded_measure_def)
    fix F assume sub: "F \<subseteq> elts ` elts u" and size: "F \<prec> elts k"
    let ?t = "ZFC_in_HOL.set (ZFC_in_HOL.set ` F)"
    have family: "F \<subseteq> Pow (elts k)" using sub bounds by (auto simp: less_eq_V_def)
    have elts: "elts ?t = ZFC_in_HOL.set ` F" by (rule elts_family_code[OF family])
    have recover: "elts (ZFC_in_HOL.set A) = A" if "A \<in> F" for A
      using sub that by (metis imageE set_of_elts subsetD)
    have decode: "elts ` elts ?t = F" unfolding elts image_image by (subst image_cong[where g=id and N=F]) (auto simp only: recover id_apply image_ident)
    with size have "elts ?t \<prec> elts k" by (metis family_size)
    moreover have "?t \<le> u" unfolding less_eq_V_def elts using sub by auto
    ultimately have "measure_intersection k ?t \<in> elts u" using assms unfolding coded_measure_def by blast
    then have "elts (measure_intersection k ?t) \<in> elts ` elts u" by blast
    moreover have "{i \<in> elts k. \<forall>A\<in>F. i \<in> A} = elts (measure_intersection k ?t)"
      unfolding measure_intersection_def by (subst elts_of_set)
        (simp only: small_Collect small_elts if_True, subst decode[symmetric], blast)
    ultimately show "{i \<in> elts k. \<forall>A\<in>F. i \<in> A} \<in> elts ` elts u" by simp
  qed
qed

theorem measurable_iff_coded: "measurable_cardinal k \<longleftrightarrow> (\<exists>u. coded_measure k u)"
  unfolding measurable_cardinal_def using cardinal_measure.code_measure decode_measure by blast

end
