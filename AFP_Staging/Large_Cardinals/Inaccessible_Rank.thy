section \<open>The rank at a strongly inaccessible cardinal\<close>
theory Inaccessible_Rank
  imports Large_Cardinals Membership_Logic CZH_Foundations.CZH_Sets_VNHS
begin

lemma in_Vset_iff_subset_level: "x \<in> elts (Vset \<alpha>) \<longleftrightarrow> (\<exists>i\<in>elts \<alpha>. x \<le> Vset i)"
  by (subst ZFC_in_HOL.Vset) auto

locale inaccessible_rank =
  fixes \<kappa> :: V
  assumes inaccessible: "strongly_inaccessible \<kappa>"
begin

sublocale regular_infinite_cardinal \<kappa>
  by unfold_locales (use inaccessible in \<open>simp add: strongly_inaccessible_def\<close>)

lemma uncountable: "\<omega> < \<kappa>" and strong_limit: "strong_limit_cardinal \<kappa>"
  using inaccessible by (simp_all add: strongly_inaccessible_def)

lemma level_cardinality: "vcard (Vset i) < \<kappa>" if "i \<in> elts \<kappa>"
  using that
proof (induction i rule: eps_induct)
  case (step i)
  let ?p = "\<lambda>j. VPow (Vset j)"
  have "vcard (Vset j) < \<kappa>" if "j \<in> elts i" for j
    using step.IH[OF that] Ord_trans[OF that step.prems ordinal] by blast
  then have "vcard (?p j) < \<kappa>" if "j \<in> elts i" for j
    using strong_limit that unfolding strong_limit_cardinal_def by blast
  moreover have "?p ` elts i \<prec> elts \<kappa>" by (rule lesspoll_trans1[OF image_lepoll below_smaller[OF step.prems]])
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
  show trans: "elts A \<subseteq> ?M" if "A \<in> ?M" for A using that Vset_trans by blast
  show "ZFC_in_HOL.set {x\<in>elts A. set_satisfies ?M (e(v := x)) p} \<in> ?M"
    if "A \<in> ?M" "range e \<subseteq> ?M" for A e v p
    by (rule vsubset_in_VsetI[OF _ that(1)]) (auto simp: less_eq_V_def)
  show "0 \<in> ?M" by (rule Limit_vempty_in_VsetI[OF limit])
  show pair: "\<langle>x,y\<rangle> \<in> ?M" if "x \<in> ?M" "y \<in> ?M" for x y
    by (rule Limit_vpair_in_VsetI[OF limit that])
  show "\<omega> \<in> ?M" by (rule Ord_in_in_VsetI[OF ordinal]) (simp add: Ord_mem_iff_lt ordinal uncountable)
  show "Sup (elts A) \<in> ?M" if "A \<in> ?M" for A using VUnion_in_VsetI[OF that] by (simp add: Sup_V_def)
  show "\<exists>P\<in>?M. elts P = {X \<in> ?M. X \<le> A}" if "A \<in> ?M" for A
    by (intro bexI[of _ "VPow A"]) (auto intro: vsubset_in_VsetI[OF _ that] Limit_VPow_in_VsetI[OF limit that])
  show "ZFC_in_HOL.set (f ` elts A) \<in> ?M"
    if "A \<in> ?M" "range e \<subseteq> ?M" "i \<noteq> j" "\<And>x. x \<in> elts A \<Longrightarrow> computes_in ?M p e i j x (f x)"
    for A e i j p f
    by (rule replacement_closed[OF that(1)]) (use that(4) in \<open>simp add: computes_in_def\<close>)
  show "\<exists>f. (\<forall>x\<in>elts A. f x \<in> elts x) \<and> ZFC_in_HOL.set ((\<lambda>x. \<langle>x,f x\<rangle>) ` elts A) \<in> ?M"
    if "A \<in> ?M" and nonempty: "\<And>x. x \<in> elts A \<Longrightarrow> elts x \<noteq> {}" for A
  proof -
    let ?pick = "\<lambda>x. some_elem (elts x)"
    have pick: "?pick x \<in> elts x" if "x \<in> elts A" for x
      by (rule some_elem_nonempty[OF nonempty[OF that]])
    have "\<langle>x, ?pick x\<rangle> \<in> ?M" if "x \<in> elts A" for x
      using trans[OF \<open>A \<in> ?M\<close>] that pick[OF that] by (blast intro: pair dest: trans)
    then have "ZFC_in_HOL.set ((\<lambda>x. \<langle>x, ?pick x\<rangle>) ` elts A) \<in> ?M"
      by (rule replacement_closed[OF \<open>A \<in> ?M\<close>])
    with pick show ?thesis by (intro exI[of _ ?pick]) blast
  qed
qed

end

theorem inaccessible_rank_ZFC: "strongly_inaccessible \<kappa> \<Longrightarrow> transitive_ZFC (elts (Vset \<kappa>))"
proof -
  assume "strongly_inaccessible \<kappa>"
  then interpret inaccessible_rank \<kappa> by unfold_locales
  show ?thesis by (rule rank_model.transitive_ZFC_axioms)
qed

end
