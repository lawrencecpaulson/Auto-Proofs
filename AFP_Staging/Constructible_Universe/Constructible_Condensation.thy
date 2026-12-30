section \<open>Restricted condensation for the constructible universe\<close>

theory Constructible_Condensation
  imports Absolute_Llevel Elementary_Models
begin

definition ordinal_height :: "V set \<Rightarrow> V" where
  "ordinal_height M = ZFC_in_HOL.set {a\<in>M. Ord a}"

lemma elts_ordinal_height:
  "small M \<Longrightarrow> elts (ordinal_height M) = {a\<in>M. Ord a}"
  by (simp add: ordinal_height_def)

context transitive_ZF
begin

lemma limit_ordinal_height:
  assumes "small M"
  shows "Limit (ordinal_height M)"
proof -
  have members: "a \<in> elts (ordinal_height M) \<longleftrightarrow> a \<in> M \<and> Ord a" for a
    by (simp add: elts_ordinal_height[OF assms])
  have "Transset (ordinal_height M)"
    unfolding Transset_def less_eq_V_def using members transitive Ord_in_Ord by blast
  then have "Ord (ordinal_height M)" by (rule OrdI) (simp add: members Ord_is_Transset)
  then show ?thesis unfolding Limit_def using members zero_closed succ_closed Ord_succ by auto
qed

theorem condensation_transitive_model:
  assumes "small M"
  shows "set_satisfies M e V_equals_L_fm \<longleftrightarrow> M = elts (Llevel (ordinal_height M))"
proof -
  have stages: "x \<in> elts (Llevel (ordinal_height M)) \<longleftrightarrow>
      (\<exists>a\<in>M. Ord a \<and> x \<in> elts (Llevel a))" for x
    by (subst Llevel_limit[OF limit_ordinal_height[OF assms]]) (auto simp: elts_ordinal_height[OF assms] assms)
  have "elts (Llevel (ordinal_height M)) \<subseteq> M" using stages Llevel_closed transitive by blast
  then show ?thesis unfolding V_equals_L_fm_iff internally_constructible_iff
    using stages by blast
qed

end

context elementary_ZF_submodel
begin

lemma ordinal_height_collapse:
  assumes "small X"
  shows "ordinal_height (C.collapse ` X) = ordertype {x\<in>X. Ord x} VWF"
proof -
  let ?M = "C.collapse ` X" and ?S = "{x\<in>X. Ord x}"
  have "small ?M" using assms by simp
  then have "Ord (ordinal_height ?M)" by (rule collapsed.limit_ordinal_height[THEN Limit_is_Ord])
  have image: "C.collapse ` ?S = elts (ordinal_height ?M)"
    unfolding elts_ordinal_height[OF \<open>small ?M\<close>] using collapse_ordinal_iff by blast
  have increasing: "C.collapse x < C.collapse y" if "x \<in> ?S" "y \<in> ?S" "x < y" for x y
  proof -
    have "x \<in> elts y" using that by (simp add: Ord_mem_iff_lt)
    with that C.collapse_membership[of x y] have "C.collapse x \<in> elts (C.collapse y)" by simp
    with collapse_ordinal_iff[of y] that show ?thesis by (auto intro: OrdmemD)
  qed
  have "ordertype (C.collapse ` ?S) VWF = ordertype ?S VWF"
    by (rule ordertype_VWF_inc_eq) (use assms collapse_ordinal_iff increasing in auto)
  with image \<open>Ord (ordinal_height ?M)\<close> show ?thesis by simp
qed

end

lemma Llevel_satisfies_V_equals_L:
  assumes "Ord a" "transitive_ZF (elts (Llevel a))"
  shows "set_satisfies (elts (Llevel a)) e V_equals_L_fm"
proof -
  interpret M: transitive_ZF "elts (Llevel a)" by fact
  have "ordinal_height (elts (Llevel a)) = a" by (simp add: ordinal_height_def ordinals_of_Llevel[OF assms(1)])
  then show ?thesis by (simp add: M.condensation_transitive_model)
qed

text \<open>It suffices that the ambient level satisfies ZF. The collapse
  inherits its first-order theory. Its ordinals are the images of the
  ordinals in the substructure, in their original order.\<close>

theorem condensation_at_ZF_level:
  assumes ordinal: "Ord a" and model: "transitive_ZF (elts (Llevel a))"
    and submodel: "elementary_substructure X (elts (Llevel a))"
  defines "\<beta> \<equiv> ordertype (X \<inter> elts a) VWF"
  shows "ordermap X universe_membership ` X = elts (Llevel \<beta>)"
    and "Limit \<beta>" and "\<beta> \<le> a"
proof -
  interpret X: elementary_ZF_submodel "elts (Llevel a)" X
    by (intro elementary_ZF_submodel.intro model elementary_ZF_submodel_axioms.intro submodel)
  let ?M = "X.C.collapse ` X"
  have "small X" by (rule down[OF X.subset])
  then have "small ?M" by simp
  have "{x\<in>X. Ord x} = X \<inter> elts a" using ordinals_of_Llevel[OF ordinal] X.subset by blast
  then have height: "ordinal_height ?M = \<beta>" using X.ordinal_height_collapse[OF \<open>small X\<close>] by (simp add: \<beta>_def)
  obtain x where "x \<in> X" using X.nonempty by blast
  have "set_satisfies ?M (\<lambda>_. X.C.collapse x) V_equals_L_fm"
    by (rule X.collapse_valid) (use Llevel_satisfies_V_equals_L[OF ordinal model] \<open>x \<in> X\<close> in auto)
  then show "?M = elts (Llevel \<beta>)" by (simp only: X.collapsed.condensation_transitive_model[OF \<open>small ?M\<close>] height)
  show "Limit \<beta>" using X.collapsed.limit_ordinal_height[OF \<open>small ?M\<close>] height by simp
  show "\<beta> \<le> a" unfolding \<beta>_def by (intro ordertype_le_Ord ordinal Int_lower2)
qed

corollary restricted_condensation:
  assumes level: "elementary_level a" and submodel: "elementary_substructure X (elts (Llevel a))"
  defines "\<beta> \<equiv> ordertype (X \<inter> elts a) VWF"
  shows "ordermap X universe_membership ` X = elts (Llevel \<beta>)"
    and "Limit \<beta>" and "\<beta> \<le> a"
proof -
  let ?N = "elts (Llevel a)"
  have "Ord a" by (rule elementary_level_ordinal[OF level])
  interpret transitive_elementary_theory L_class ?N
  proof (intro transitive_elementary_theory.intro constructible.transitive_ZF_axioms transitive_elementary_theory_axioms.intro)
    show "elts x \<subseteq> ?N" if "x \<in> ?N" for x
      using Transset_Llevel that unfolding Transset_def less_eq_V_def by blast
    show "?N \<noteq> {}" using submodel unfolding elementary_substructure_def by blast
    show "set_satisfies ?N e p" if "\<And>g. range g \<subseteq> L_class \<Longrightarrow> set_satisfies L_class g p"
      "range e \<subseteq> ?N" for e p using that elementary_level_satisfies[OF level that(2), of p]
        Llevel_subset[OF \<open>Ord a\<close>] by blast
  qed
  show "ordermap X universe_membership ` X = elts (Llevel \<beta>)" "Limit \<beta>" "\<beta> \<le> a"
    unfolding \<beta>_def using condensation_at_ZF_level[OF \<open>Ord a\<close> model_ZF submodel] by blast+
qed

lemma collapse_fixes_members:
  assumes "elts x \<subseteq> X" and "\<And>y. y \<in> elts x \<Longrightarrow> ordermap X universe_membership y = y"
  shows "ordermap X universe_membership x = x"
proof -
  have "{y\<in>X. (y,x)\<in>universe_membership} = elts x" using assms(1) by auto
  then show ?thesis by (subst ordermap[OF foundation]) (simp add: image_cong[OF refl assms(2)] cong: image_cong)
qed

lemma collapse_fixes_transitive:
  assumes "Transset A" "elts A \<subseteq> X" "x \<in> elts A"
  shows "ordermap X universe_membership x = x"
  using assms(3)
proof (induction x rule: eps_induct)
  case (step x)
  then have "elts x \<subseteq> elts A" using assms(1) unfolding Transset_def less_eq_V_def by auto
  then show ?case using assms(2) step.IH by (rule_tac collapse_fixes_members) blast+
qed
end
