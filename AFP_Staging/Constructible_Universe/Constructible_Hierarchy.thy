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

end
