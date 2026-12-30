section \<open>The rank at a strongly inaccessible cardinal\<close>
theory Inaccessible_Rank
  imports Large_Cardinals Membership_Logic
begin

lemma in_Vset_iff_subset_level: "x \<in> elts (Vset \<alpha>) \<longleftrightarrow> (\<exists>i\<in>elts \<alpha>. x \<le> Vset i)"
  by (subst ZFC_in_HOL.Vset) auto

lemma subset_in_Vset: "a \<le> b \<Longrightarrow> b \<in> elts (Vset \<alpha>) \<Longrightarrow> a \<in> elts (Vset \<alpha>)"
  unfolding in_Vset_iff_subset_level by (meson order_trans)

lemma VPow_in_limit_Vset:
  assumes "Limit \<alpha>" "A \<in> elts (Vset \<alpha>)"
  shows "VPow A \<in> elts (Vset \<alpha>)"
proof -
  obtain i where "i \<in> elts \<alpha>" "A \<le> Vset i"
    using assms(2) unfolding in_Vset_iff_subset_level by blast
  then have "VPow A \<le> Vset (succ i)"
    by (simp add: Vset_succ Ord_in_Ord[OF Limit_is_Ord[OF assms(1)]])
  with \<open>i \<in> elts \<alpha>\<close> show ?thesis
    unfolding in_Vset_iff_subset_level by (meson succ_in_Limit_iff assms(1))
qed

lemma doubleton_in_limit_Vset:
  assumes "Limit \<alpha>" "x \<in> elts (Vset \<alpha>)" "y \<in> elts (Vset \<alpha>)"
  shows "ZFC_in_HOL.set {x,y} \<in> elts (Vset \<alpha>)"
proof -
  obtain i j where "i \<in> elts \<alpha>" "j \<in> elts \<alpha>" "x \<in> elts (Vset i)" "y \<in> elts (Vset j)"
    using assms(2,3) unfolding Limit_Vfrom_eq[OF assms(1)] by auto
  then have "i \<squnion> j \<in> elts \<alpha>"
    by (metis Limit_is_Ord Ord_in_Ord Ord_linear_le assms(1) sup.absorb1 sup.absorb2)
  moreover have "ZFC_in_HOL.set {x,y} \<le> Vset (i \<squnion> j)"
    using \<open>x \<in> elts (Vset i)\<close> \<open>y \<in> elts (Vset j)\<close> by (simp add: Vfrom_sup less_eq_V_def)
  ultimately show ?thesis unfolding in_Vset_iff_subset_level by blast
qed

subsection \<open>Sets of hereditary cardinality below a cardinal\<close>

definition Hset :: "V \<Rightarrow> V" where
  "Hset \<kappa> = ZFC_in_HOL.set {x. elts (TC x) \<prec> elts \<kappa>}"

text \<open>Every ordinal below the rank of a set occurs as the rank of a
  member of its transitive closure.\<close>

lemma rank_image_TC: "rank ` elts (TC x) = elts (rank x)"
proof (induction x rule: eps_induct)
  case (step x)
  have "rank ` elts (TC x) = rank ` elts x \<union> (\<Union>y\<in>elts x. rank ` elts (TC y))"
    by (subst TC) auto
  also have "\<dots> = (\<Union>y\<in>elts x. elts (succ (rank y)))" using step.IH by auto
  also have "\<dots> = elts (rank x)" by (subst rank_Sup) auto
  finally show ?case .
qed

lemma rank_lt_of_small_TC:
  assumes "elts (TC x) \<prec> elts \<kappa>"
  shows "rank x < vcard \<kappa>"
proof (rule ccontr)
  assume "\<not> rank x < vcard \<kappa>"
  then have "vcard \<kappa> \<le> rank x" by (simp add: Ord_not_less)
  then have "elts \<kappa> \<lesssim> elts (rank x)"
    using cardinal_eqpoll[of \<kappa>] unfolding less_eq_V_def by (meson eqpoll_sym lepoll_trans1 subset_imp_lepoll)
  also have "\<dots> \<lesssim> elts (TC x)" using image_lepoll[of rank "elts (TC x)"] by (simp add: rank_image_TC)
  finally have "elts \<kappa> \<lesssim> elts (TC x)" .
  with assms show False using lesspoll_trans1 lesspoll_not_refl by blast
qed

lemma
  shows elts_Hset: "elts (Hset \<kappa>) = {x. elts (TC x) \<prec> elts \<kappa>}"
    and Hset_subset_Vset: "Card \<kappa> \<Longrightarrow> Hset \<kappa> \<le> Vset \<kappa>"
proof -
  have bound: "{x. elts (TC x) \<prec> elts \<kappa>} \<subseteq> elts (Vset (vcard \<kappa>))"
    by (blast intro: Ord_VsetI rank_lt_of_small_TC)
  then show "elts (Hset \<kappa>) = {x. elts (TC x) \<prec> elts \<kappa>}"
    unfolding Hset_def by (simp add: down)
  with bound show "Card \<kappa> \<Longrightarrow> Hset \<kappa> \<le> Vset \<kappa>"
    by (simp add: less_eq_V_def Card_cardinal_eq)
qed

lemma in_Hset_iff:
  "Card \<kappa> \<Longrightarrow> x \<in> elts (Hset \<kappa>) \<longleftrightarrow> vcard (TC x) < \<kappa>"
  by (simp add: elts_Hset vcard_less_iff_lesspoll)

lemma TC_in_Vset_iff: "TC x \<in> elts (Vset i) \<longleftrightarrow> x \<in> elts (Vset i)"
  unfolding in_Vset_iff_subset_level by (meson TC_least Transset_Vset arg_subset_TC order_trans)

subsection \<open>The inaccessible rank as a model of ZFC\<close>

locale inaccessible_rank = inaccessible_cardinal
begin

lemma level_cardinality: "vcard (Vset i) < \<kappa>" if "i \<in> elts \<kappa>"
  using that
proof (induction i rule: eps_induct)
  case (step i)
  let ?p = "\<lambda>j. VPow (Vset j)"
  have "vcard (Vset j) < \<kappa>" if "j \<in> elts i" for j
    using step.IH[OF that] Ord_trans[OF that step.prems ordinal] by blast
  then have "vcard (?p j) < \<kappa>" if "j \<in> elts i" for j
    using strong_limit that unfolding strong_limit_cardinal_def by blast
  moreover have "?p ` elts i \<prec> elts \<kappa>"
    by (rule lesspoll_trans1[OF image_lepoll below_smaller[OF step.prems]])
  ultimately have "vcard (Sup (?p ` elts i)) < \<kappa>"
    by (intro small_union_below[OF uncountable]) auto
  then show ?case by (subst ZFC_in_HOL.Vset) assumption
qed

lemma member_cardinality:
  assumes "A \<in> elts (Vset \<kappa>)"
  shows "elts A \<prec> elts \<kappa>"
proof -
  obtain i where "i \<in> elts \<kappa>" "A \<le> Vset i" using assms in_Vset_iff_subset_level by blast
  then have "elts A \<lesssim> elts (Vset i)" by (simp add: less_eq_V_def subset_imp_lepoll)
  moreover have "elts (Vset i) \<prec> elts \<kappa>" using level_cardinality[OF \<open>i \<in> elts \<kappa>\<close>]
    by (simp only: vcard_less_iff_lesspoll[OF cardinal])
  ultimately show ?thesis by (rule lesspoll_trans1)
qed

theorem replacement_closed:
  assumes "A \<in> elts (Vset \<kappa>)" and maps: "\<And>x. x \<in> elts A \<Longrightarrow> f x \<in> elts (Vset \<kappa>)"
  shows "ZFC_in_HOL.set (f ` elts A) \<in> elts (Vset \<kappa>)"
proof -
  obtain h where bound: "\<And>x. x \<in> elts A \<Longrightarrow> h x \<in> elts \<kappa> \<and> f x \<le> Vset (h x)"
    using maps unfolding in_Vset_iff_subset_level by metis
  have "h ` elts A \<subseteq> elts \<kappa>" using bound by blast
  then obtain b where "b \<in> elts \<kappa>" "h ` elts A \<subseteq> elts b"
    by (rule bounded_image[OF member_cardinality[OF \<open>A \<in> elts (Vset \<kappa>)\<close>]])
  then have "f x \<in> elts (Vset b)" if "x \<in> elts A" for x
    using bound[OF that] that by (subst in_Vset_iff_subset_level) blast
  then have "ZFC_in_HOL.set (f ` elts A) \<le> Vset b" by (auto simp: less_eq_V_def)
  with \<open>b \<in> elts \<kappa>\<close> show ?thesis by (subst in_Vset_iff_subset_level) blast
qed

sublocale rank_model: transitive_ZFC "elts (Vset \<kappa>)"
proof
  let ?M = "elts (Vset \<kappa>)"
  show trans: "elts A \<subseteq> ?M" if "A \<in> ?M" for A
    using that Transset_Vset[of \<kappa>] unfolding Transset_def less_eq_V_def by blast
  show "ZFC_in_HOL.set {x\<in>elts A. set_satisfies ?M (e(v := x)) p} \<in> ?M"
    if "A \<in> ?M" "range e \<subseteq> ?M" for A e v p
    by (rule subset_in_Vset[OF _ that(1)]) (auto simp: less_eq_V_def)
  show "\<omega> \<in> ?M" by (rule Ord_VsetI[OF ordinal]) (simp add: rank_of_Ord uncountable)
  then show "0 \<in> ?M" using trans zero_in_omega by blast
  show pair: "\<langle>x,y\<rangle> \<in> ?M" if "x \<in> ?M" "y \<in> ?M" for x y
    unfolding vpair_def' by (intro doubleton_in_limit_Vset[OF limit] that)
  show "Sup (elts A) \<in> ?M" if "A \<in> ?M" for A
    using that unfolding in_Vset_iff_subset_level
    by (meson Transset_Vset Transset_def ZFC_in_HOL.Sup_least vsubsetD)
  show "\<exists>P\<in>?M. elts P = {X \<in> ?M. X \<le> A}" if "A \<in> ?M" for A
    by (intro bexI[of _ "VPow A"])
       (auto intro: subset_in_Vset[OF _ that] VPow_in_limit_Vset[OF limit that])
  show "ZFC_in_HOL.set (f ` elts A) \<in> ?M"
    if "A \<in> ?M" "range e \<subseteq> ?M" "i \<noteq> j" "\<And>x. x \<in> elts A \<Longrightarrow> computes_in ?M p e i j x (f x)"
    for A e i j p f
    by (rule replacement_closed[OF that(1)]) (use that(4) in \<open>simp add: computes_in_def\<close>)
  show "\<exists>f. (\<forall>x\<in>elts A. f x \<in> elts x) \<and> VLambda A f \<in> ?M"
    if "A \<in> ?M" and nonempty: "\<And>x. x \<in> elts A \<Longrightarrow> elts x \<noteq> {}" for A
  proof -
    let ?pick = "\<lambda>x. some_elem (elts x)"
    have pick: "?pick x \<in> elts x" if "x \<in> elts A" for x
      by (rule some_elem_nonempty[OF nonempty[OF that]])
    have "\<langle>x, ?pick x\<rangle> \<in> ?M" if "x \<in> elts A" for x
      using trans[OF \<open>A \<in> ?M\<close>] that pick[OF that] by (blast intro: pair dest: trans)
    then have "VLambda A ?pick \<in> ?M"
      unfolding VLambda_def by (rule replacement_closed[OF \<open>A \<in> ?M\<close>])
    with pick show ?thesis by (intro exI[of _ ?pick]) blast
  qed
qed

end

theorem inaccessible_Hset_eq_Vset:
  assumes "strongly_inaccessible \<kappa>"
  shows "Hset \<kappa> = Vset \<kappa>"
proof -
  interpret inaccessible_rank \<kappa> by unfold_locales (rule assms)
  have "Vset \<kappa> \<le> Hset \<kappa>"
    unfolding less_eq_V_def elts_Hset using member_cardinality TC_in_Vset_iff by blast
  with Hset_subset_Vset[OF cardinal] show ?thesis by (rule antisym)
qed

theorem inaccessible_rank_ZFC: "strongly_inaccessible \<kappa> \<Longrightarrow> transitive_ZFC (elts (Vset \<kappa>))"
proof -
  assume "strongly_inaccessible \<kappa>"
  then interpret inaccessible_rank \<kappa> by unfold_locales
  show ?thesis by (rule rank_model.transitive_ZFC_axioms)
qed

end
