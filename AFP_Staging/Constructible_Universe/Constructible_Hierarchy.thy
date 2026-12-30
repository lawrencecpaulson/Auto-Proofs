section \<open>The constructible hierarchy\<close>

theory Constructible_Hierarchy
  imports Definable_Powerset
begin

definition Llevel :: "V \<Rightarrow> V" where
  "Llevel = transrec (\<lambda>f a. \<Squnion>((\<lambda>b. Def (f b)) ` elts a))"

lemma Llevel_unfold: "Llevel a = \<Squnion>((\<lambda>b. Def (Llevel b)) ` elts a)"
  unfolding Llevel_def by (subst transrec) (simp cong: image_cong)

lemma mem_Llevel: "x \<in> elts (Llevel a) \<longleftrightarrow> (\<exists>b\<in>elts a. x \<in> elts (Def (Llevel b)))"
  by (subst Llevel_unfold) auto

lemma Transset_Llevel: "Transset (Llevel a)"
proof (induction a rule: eps_induct)
  case (step a)
  show ?case by (subst Llevel_unfold) (intro Transset_Sup, use step.IH Transset_Def in auto)
qed

lemma Llevel_mono: "a \<le> b \<Longrightarrow> Llevel a \<le> Llevel b"
  by (intro vsubsetI) (auto simp: mem_Llevel less_eq_V_def)

lemma Llevel_zero [simp]: "Llevel 0 = 0"
  by (rule V_equalityI) (auto simp: mem_Llevel)

lemma Llevel_succ [simp]: "Llevel (succ a) = Def (Llevel a)"
proof -
  have "Llevel a \<le> Def (Llevel a)" by (rule Transset_le_Def[OF Transset_Llevel])
  then have "x \<in> elts (Def (Llevel a))" if "b \<in> elts a" "x \<in> elts (Def (Llevel b))" for b x
    using that mem_Llevel[of x a] by blast
  then show ?thesis by (rule_tac V_equalityI) (auto simp: mem_Llevel[of _ "succ a"])
qed

lemma Llevel_limit:
  assumes "Limit a"
  shows "Llevel a = \<Squnion>(Llevel ` elts a)"
proof (rule V_equalityI)
  fix x
  have "\<exists>b\<in>elts a. x \<in> elts (Llevel b)" if "x \<in> elts (Llevel a)"
    using that assms unfolding mem_Llevel[of x a]
    by (metis Llevel_succ succ_in_Limit_iff)
  moreover have "Llevel b \<le> Llevel a" if "b \<in> elts a" for b
    by (rule Llevel_mono) (use that assms in \<open>metis Limit_def OrdmemD less_imp_le\<close>)
  ultimately show "x \<in> elts (Llevel a) \<longleftrightarrow> x \<in> elts (\<Squnion>(Llevel ` elts a))"
    by auto
qed

subsection \<open>The ordinals of a level\<close>

lemma free_variables_ordinal_formula [simp]: "free_variables ordinal_formula = {0}"
  by (auto simp: ordinal_formula_def transset_formula_def)

lemma ordinal_section:
  assumes "Transset A"
  shows "ZFC_in_HOL.set {x\<in>elts A. Ord x} \<in> elts (Def A)"
proof (rule DefI[where p=ordinal_formula and bs="[]"])
  have sat: "set_satisfies (elts A) ((!) [x]) ordinal_formula \<longleftrightarrow> Ord x" if "x \<in> elts A" for x
  proof -
    have "set_satisfies (elts A) ((!) [x]) ordinal_formula \<longleftrightarrow>
          set_satisfies (elts A) (\<lambda>_. x) ordinal_formula" by (rule satisfies_cong) auto
    also have "\<dots> \<longleftrightarrow> Ord x" by (rule ordinal_formula_absolute)
      (use that assms in \<open>auto simp: Transset_def less_eq_V_def\<close>)
    finally show ?thesis .
  qed
  show "elts (ZFC_in_HOL.set {x\<in>elts A. Ord x}) = {x\<in>elts A. set_satisfies (elts A) ((!) (x#[])) ordinal_formula}"
    using sat by auto
qed auto

theorem ordinals_of_Llevel: "Ord a \<Longrightarrow> {x\<in>elts (Llevel a). Ord x} = elts a"
proof (induction a rule: Ord_induct3)
  case 0
  then show ?case by simp
next
  case (succ a)
  from ordinal_section[OF Transset_Llevel, of a] succ.IH have "a \<in> elts (Def (Llevel a))" by simp
  moreover have "b \<le> a" if "b \<in> elts (Def (Llevel a))" "Ord b" for b
  proof -
    have "b \<le> Llevel a" using that(1) Def_le_VPow by blast
    with succ.IH that(2) show ?thesis unfolding less_eq_V_def by (blast intro: Ord_in_Ord)
  qed
  moreover have "elts (Llevel a) \<subseteq> elts (Def (Llevel a))"
    using Transset_le_Def[OF Transset_Llevel, of a] unfolding less_eq_V_def .
  ultimately show ?case using succ.IH succ.hyps
    by (auto simp: Ord_mem_iff_lt intro: Ord_in_Ord) (metis le_neq_trans)
next
  case (Limit a)
  have stage: "x \<in> elts (Llevel a) \<longleftrightarrow> (\<exists>b\<in>elts a. x \<in> elts (Llevel b))" for x
    by (subst Llevel_limit[OF Limit.hyps]) auto
  have ords: "x \<in> elts (Llevel b) \<and> Ord x \<longleftrightarrow> x \<in> elts b" if "b \<in> elts a" for x b
    using arg_cong[OF Limit.IH[OF that], where f="\<lambda>S. x \<in> S"] by simp
  have "{x\<in>elts (Llevel a). Ord x} = elts a"
  proof (intro set_eqI iffI)
    fix x assume "x \<in> {x\<in>elts (Llevel a). Ord x}"
    then obtain b where "b \<in> elts a" "x \<in> elts (Llevel b)" "Ord x" using stage[of x] by blast
    then show "x \<in> elts a" using ords[of b x] Limit_is_Ord[OF Limit.hyps] by (metis Ord_trans)
  next
    fix x assume "x \<in> elts a"
    then have "succ x \<in> elts a" by (simp add: succ_in_Limit_iff Limit.hyps)
    from ords[OF this, of x] have "x \<in> elts (Llevel (succ x)) \<and> Ord x" by simp
    with \<open>succ x \<in> elts a\<close> stage[of x] show "x \<in> {x\<in>elts (Llevel a). Ord x}" by blast
  qed
  then show ?case using Limit.hyps by simp
qed

definition constructible :: "V \<Rightarrow> bool" where
  "constructible x \<longleftrightarrow> (\<exists>a. Ord a \<and> x \<in> elts (Llevel a))"

corollary ordinals_constructible: "Ord a \<Longrightarrow> constructible a"
proof -
  assume "Ord a"
  from ordinals_of_Llevel[OF Ord_succ[OF this]] have "a \<in> {x\<in>elts (Llevel (succ a)). Ord x}" by simp
  then show ?thesis unfolding constructible_def by (intro exI[of _ "succ a"]) auto
qed

definition V_equals_L :: bool where "V_equals_L \<longleftrightarrow> (\<forall>x. constructible x)"

subsection \<open>Cardinal bounds for constructible levels\<close>

lemma indexed_union_lepoll:
  assumes "infinite K" "I \<lesssim> K" "\<And>i. i \<in> I \<Longrightarrow> F i \<lesssim> K"
  shows "(\<Union>i\<in>I. F i) \<lesssim> K"
proof -
  have "(\<Union>i\<in>I. F i) = snd ` Sigma I F" by force
  also have "\<dots> \<lesssim> Sigma I F" by (rule image_lepoll)
  also have "\<dots> \<lesssim> I \<times> K" by (intro Sigma_lepoll_mono subset_refl assms)
  also have "\<dots> \<lesssim> K \<times> K" by (intro times_lepoll_mono assms lepoll_refl)
  also have "\<dots> \<approx> K" by (rule infinite_times_eqpoll_self[OF assms(1)])
  finally show ?thesis .
qed

lemma countable_lepoll_infinite: "countable I \<Longrightarrow> infinite K \<Longrightarrow> I \<lesssim> K"
  using countable_iff_lepoll infinite_le_lepoll lepoll_trans by blast

lemma finite_parameters_lepoll:
  assumes "infinite K" "A \<lesssim> K"
  shows "lists A \<lesssim> K"
  using lists_lepoll_mono[OF assms(2)] infinite_eqpoll_lists[OF assms(1)] by (rule lepoll_trans2)

lemma countable_list_images_lepoll:
  fixes f :: "'i::countable \<Rightarrow> 'a list \<Rightarrow> 'b"
  assumes "infinite K" "A \<lesssim> K"
  shows "(\<Union>i. f i ` lists A) \<lesssim> K"
proof (rule indexed_union_lepoll[OF assms(1)])
  show "(UNIV::'i set) \<lesssim> K" by (rule countable_lepoll_infinite) (simp_all add: assms)
  show "f i ` lists A \<lesssim> K" for i by (rule lepoll_trans[OF image_lepoll finite_parameters_lepoll[OF assms]])
qed

lemma Def_lepoll:
  assumes "infinite K" "elts A \<lesssim> K"
  shows "elts (Def A) \<lesssim> K"
proof -
  let ?d = "\<lambda>p bs. ZFC_in_HOL.set {x\<in>elts A. set_satisfies (elts A) ((!) (x#bs)) p}"
  have "elts (Def A) \<subseteq> (\<Union>p. ?d p ` lists (elts A))"
  proof
    fix X assume "X \<in> elts (Def A)"
    then obtain p bs where "defines_subset A p bs X" by (auto simp: mem_Def_iff)
    then have "bs \<in> lists (elts A)" and "elts X = {x\<in>elts A. set_satisfies (elts A) ((!) (x#bs)) p}"
      unfolding defines_subset_def by auto
    then have "bs \<in> lists (elts A)" "X = ?d p bs" by (metis set_of_elts)+
    then show "X \<in> (\<Union>p. ?d p ` lists (elts A))" by blast
  qed
  then have "elts (Def A) \<lesssim> (\<Union>p. ?d p ` lists (elts A))" by (rule subset_imp_lepoll)
  also have "\<dots> \<lesssim> K"
    by (rule countable_list_images_lepoll[OF assms])
  finally show ?thesis .
qed

theorem Llevel_lepoll:
  assumes "Ord a" "infinite K" "elts a \<lesssim> K"
  shows "elts (Llevel a) \<lesssim> K"
  using assms(1,3)
proof (induction a rule: eps_induct)
  case (step a)
  have "elts (Llevel a) = (\<Union>b\<in>elts a. elts (Def (Llevel b)))" by (auto simp: mem_Llevel)
  also have "\<dots> \<lesssim> K"
  proof (rule indexed_union_lepoll[OF assms(2) step.prems(2)])
    fix b assume "b \<in> elts a"
    then have "Ord b" "elts b \<subseteq> elts a" using step.prems(1) by (auto intro: Ord_in_Ord Ord_trans)
    then have "elts (Llevel b) \<lesssim> K" using step.IH[OF \<open>b \<in> elts a\<close>] step.prems(2) subset_imp_lepoll lepoll_trans by blast
    then show "elts (Def (Llevel b)) \<lesssim> K" by (rule Def_lepoll[OF assms(2)])
  qed
  finally show ?case .
qed

corollary infinite_Llevel_eqpoll:
  assumes "Ord a" "infinite (elts a)"
  shows "elts (Llevel a) \<approx> elts a"
  using Llevel_lepoll[OF assms lepoll_refl] ordinals_of_Llevel[OF assms(1)]
  by (intro lepoll_antisym) (auto intro: subset_imp_lepoll)

end
