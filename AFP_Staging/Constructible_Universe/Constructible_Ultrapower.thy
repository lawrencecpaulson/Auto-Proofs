section \<open>Constructibility in the measurable ultrapower\<close>

theory Constructible_Ultrapower
  imports Constructible_Hierarchy Large_Cardinals.Ultrapower_Collapse
begin

text \<open>Countable completeness makes the defining formula and its number of
  parameters constant on a set of measure one. The parameter values can
  still vary at every coordinate.\<close>

lemma (in countably_complete_ultrafilter) eventually_constant_countable:
  fixes f :: "'i \<Rightarrow> 'a::countable"
  shows "\<exists>x. eventually (\<lambda>i. f i = x) F"
proof (rule ccontr)
  assume "\<not> (\<exists>x. eventually (\<lambda>i. f i = x) F)"
  then have "eventually (\<lambda>i. f i \<noteq> from_nat n) F" for n
    by (simp add: eventually_not_iff)
  then have "eventually (\<lambda>i. \<forall>n. f i \<noteq> from_nat n) F" by (rule countable_complete)
  then obtain i where "\<forall>n. f i \<noteq> from_nat n" using eventually_happens'[OF proper] by blast
  then show False by (metis from_nat_to_nat)
qed

definition formula_section where
  "formula_section A p e = ZFC_in_HOL.set {x\<in>elts A. set_satisfies (elts A) (case_nat x e) p}"

lemma mem_formula_section [simp]:
  "x \<in> elts (formula_section A p e) \<longleftrightarrow> x \<in> elts A \<and> set_satisfies (elts A) (case_nat x e) p"
  by (simp add: formula_section_def)

lemma formula_section_cong:
  assumes "\<And>j. Suc j \<in> free_variables p \<Longrightarrow> e j = f j"
  shows "formula_section A p e = formula_section A p f"
proof -
  have "case_nat x e k = case_nat x f k" if "k \<in> free_variables p" for x :: V and k
    using that by (cases k) (simp_all add: assms)
  then have "set_satisfies (elts A) (case_nat x e) p = set_satisfies (elts A) (case_nat x f) p" for x
    by (rule satisfies_cong)
  then show ?thesis by (intro V_equalityI) simp
qed

lemma Def_iff_formula_section:
  "X \<in> elts (Def A) \<longleftrightarrow> (\<exists>p n e. free_variables p \<subseteq> {..<Suc n} \<and>
       (\<forall>j<n. e j \<in> elts A) \<and> X = formula_section A p e)" (is "_ \<longleftrightarrow> ?sections")
proof -
  have nth: "case_nat x ((!) bs) = (!) (x # bs)" for x :: V and bs
    by (rule HOL.ext) (rename_tac k, case_tac k, simp_all)
  show ?thesis
  proof
    assume "X \<in> elts (Def A)"
    then obtain p bs where "defines_subset A p bs X" by (auto simp: mem_Def_iff)
    then show ?sections
      unfolding defines_subset_def by (intro exI[of _ p] exI[of _ "length bs"] exI[of _ "(!) bs"])
        (auto simp: nth)
  next
    assume ?sections
    then obtain p n e where scope: "free_variables p \<subseteq> {..<Suc n}" and params: "\<forall>j<n. e j \<in> elts A"
      and X: "X = formula_section A p e" by blast
    let ?bs = "map e [0..<n]"
    have "formula_section A p e = formula_section A p ((!) ?bs)"
      by (rule formula_section_cong) (use scope in auto)
    then show "X \<in> elts (Def A)" unfolding X
      by (intro DefI[where p=p and bs="?bs"]) (use scope params in \<open>auto simp: nth[symmetric]\<close>)
  qed
qed

context cardinal_measure
begin

abbreviation ae where "ae \<equiv> \<lambda>P. eventually P measure_filter"

lemma ultra_value_in_target [intro]: "ultra_value f \<in> ultrapower_target"
  unfolding target_range by blast

lemma ultra_value_memberE:
  assumes "x \<in> elts (ultra_value a)"
  obtains h where "x = ultra_value h" "ae (\<lambda>i. h i \<in> elts (a i))"
  using assms target_transitive[OF ultra_value_in_target, of a]
  unfolding target_range by (auto simp: ultra_value_mem)

lemma ultra_value_ext:
  assumes "elts B \<subseteq> ultrapower_target"
    "\<And>h. ultra_value h \<in> elts (ultra_value f) \<longleftrightarrow> ultra_value h \<in> elts B"
  shows "ultra_value f = B"
  using assms target_transitive[OF ultra_value_in_target, of f] unfolding target_range
  by (intro V_equalityI) blast

lemma case_nat_value:
  "(\<lambda>k. ultra_value (case_nat h e k)) = case_nat (ultra_value h) (\<lambda>k. ultra_value (e k))"
  by (rule HOL.ext) (rename_tac k, case_tac k, simp_all)

lemma case_nat_eval:
  "(\<lambda>k. case_nat h e k i) = case_nat (h i) (\<lambda>k. e k i)"
  by (rule HOL.ext) (rename_tac k, case_tac k, simp_all)

lemma set_Los:
  "set_satisfies (elts (ultra_value a)) (\<lambda>k. ultra_value (e k)) p \<longleftrightarrow>
    ae (\<lambda>i. set_satisfies (elts (a i)) (\<lambda>k. e k i) p)"
proof -
  show ?thesis using collapsed_Los[of "case_nat a e" "relativize p"]
    by (simp only: case_nat_value case_nat_eval relativize_to_set[OF ultra_value_in_target target_transitive]
        relativize_to_set[of _ UNIV, simplified])
qed

lemma ultra_value_section:
  "ultra_value (\<lambda>i. formula_section (a i) p (\<lambda>k. e k i)) =
   formula_section (ultra_value a) p (\<lambda>k. ultra_value (e k))"
proof (rule ultra_value_ext)
  show "elts (formula_section (ultra_value a) p (\<lambda>k. ultra_value (e k))) \<subseteq> ultrapower_target"
    using target_transitive[OF ultra_value_in_target, of a] by auto
next
  fix h
  from set_Los[where e="case_nat h e" and a=a and p=p]
  show "ultra_value h \<in> elts (ultra_value (\<lambda>i. formula_section (a i) p (\<lambda>k. e k i))) \<longleftrightarrow>
        ultra_value h \<in> elts (formula_section (ultra_value a) p (\<lambda>k. ultra_value (e k)))"
    by (simp only: ultra_value_mem mem_formula_section eventually_conj_iff case_nat_value case_nat_eval)
qed

theorem ultra_value_Def: "ultra_value (\<lambda>i. Def (a i)) = Def (ultra_value a)"
proof (rule V_equalityI, rule iffI)
  fix X assume "X \<in> elts (ultra_value (\<lambda>i. Def (a i)))"
  then obtain h where X: "X = ultra_value h" and mem: "ae (\<lambda>i. h i \<in> elts (Def (a i)))"
    by (rule ultra_value_memberE)
  let ?P = "\<lambda>i (p,n) e. free_variables p \<subseteq> {..<Suc n} \<and>
    (\<forall>j<n. e j \<in> elts (a i)) \<and> h i = formula_section (a i) p e"
  have "ae (\<lambda>i. \<exists>c e. ?P i c e)"
    using mem by eventually_elim (auto simp: Def_iff_formula_section)
  then obtain c e where witnesses: "ae (\<lambda>i. ?P i (c i) (e i))"
    by (simp only: eventually_ex) blast
  obtain p n where same: "ae (\<lambda>i. c i = (p,n))"
    using measure.eventually_constant_countable[of c] by auto
  have facts: "ae (\<lambda>i. ?P i (p,n) (e i))"
    using witnesses same by eventually_elim simp
  from eventually_happens'[OF measure.proper facts] have scope: "free_variables p \<subseteq> {..<Suc n}"
    by auto
  have params: "ultra_value (\<lambda>i. e i j) \<in> elts (ultra_value a)" if "j<n" for j
    unfolding ultra_value_mem using facts by eventually_elim (simp add: that)
  have "ultra_value h = ultra_value (\<lambda>i. formula_section (a i) p (e i))"
    unfolding ultra_value_eq using facts by eventually_elim simp
  also have "\<dots> = formula_section (ultra_value a) p (\<lambda>k. ultra_value (\<lambda>i. e i k))"
    by (rule ultra_value_section)
  finally show "X \<in> elts (Def (ultra_value a))" using X scope params
    unfolding Def_iff_formula_section
    by (intro exI[of _ p] exI[of _ n] exI[of _ "\<lambda>k. ultra_value (\<lambda>i. e i k)"]) simp
next
  fix X assume "X \<in> elts (Def (ultra_value a))"
  then obtain p n e where scope: "free_variables p \<subseteq> {..<Suc n}"
    and params: "\<forall>j<n. e j \<in> elts (ultra_value a)"
    and X: "X = formula_section (ultra_value a) p e" by (auto simp: Def_iff_formula_section)
  have in_range: "e j \<in> range ultra_value" if "j<n" for j
    using that params target_transitive[OF ultra_value_in_target, of a] unfolding target_range by blast
  have rep: "ultra_value (inv ultra_value (e j)) = e j" if "j<n" for j
    by (rule f_inv_into_f[OF in_range[OF that]])
  let ?f = "\<lambda>j. inv ultra_value (e j)"
  have "ae (\<lambda>i. \<forall>j\<in>{..<n}. ?f j i \<in> elts (a i))"
    by (rule eventually_ball_finite) (use params rep in \<open>auto simp flip: ultra_value_mem\<close>)
  then have "ae (\<lambda>i. formula_section (a i) p (\<lambda>k. ?f k i) \<in> elts (Def (a i)))"
  proof eventually_elim
    case (elim i)
    then show ?case unfolding Def_iff_formula_section
      by (intro exI[of _ p] exI[of _ n] exI[of _ "\<lambda>k. ?f k i"]) (simp add: scope)
  qed
  then have mem: "ultra_value (\<lambda>i. formula_section (a i) p (\<lambda>k. ?f k i))
      \<in> elts (ultra_value (\<lambda>i. Def (a i)))" unfolding ultra_value_mem .
  have "X = formula_section (ultra_value a) p (\<lambda>j. ultra_value (?f j))"
    unfolding X by (rule formula_section_cong) (use rep scope in auto)
  with mem show "X \<in> elts (ultra_value (\<lambda>i. Def (a i)))"
    by (simp only: ultra_value_section)
qed

text \<open>The recursion for the hierarchy uses just membership, a bounded
  existential and the definable powerset. It therefore commutes with
  taking an ultrapower value even at nonconstant indices.\<close>

theorem ultra_value_Llevel: "ultra_value (\<lambda>i. Llevel (a i)) = Llevel (ultra_value a)"
proof -
  have "ultra_value (\<lambda>i. Llevel (a i)) = Llevel x" if "x = ultra_value a" for x a
    using that
  proof (induction x arbitrary: a rule: eps_induct)
    case (step x)
    show ?case
    proof (rule V_equalityI, rule iffI)
      fix y assume "y \<in> elts (ultra_value (\<lambda>i. Llevel (a i)))"
      then obtain h where y: "y = ultra_value h" and "ae (\<lambda>i. h i \<in> elts (Llevel (a i)))"
        by (rule ultra_value_memberE)
      then obtain g where "ae (\<lambda>i. g i \<in> elts (a i) \<and> h i \<in> elts (Def (Llevel (g i))))"
        by (simp only: mem_Llevel Bex_def eventually_ex) blast
      then have pred: "ultra_value g \<in> elts x" and
        "ultra_value h \<in> elts (ultra_value (\<lambda>i. Def (Llevel (g i))))"
        unfolding step.prems ultra_value_mem by (simp_all add: eventually_conj_iff)
      with step.IH[OF pred refl] y show "y \<in> elts (Llevel x)"
        by (subst mem_Llevel) (metis ultra_value_Def)
    next
      fix y assume "y \<in> elts (Llevel x)"
      then obtain b where "b \<in> elts x" and y: "y \<in> elts (Def (Llevel b))" by (auto simp: mem_Llevel)
      then obtain g where b: "b = ultra_value g"
        using target_transitive[OF ultra_value_in_target, of a] unfolding step.prems target_range by blast
      have def: "Def (Llevel b) = ultra_value (\<lambda>i. Def (Llevel (g i)))"
        using step.IH[OF \<open>b \<in> elts x\<close> b] ultra_value_Def by metis
      from y obtain h where h: "y = ultra_value h"
        using target_transitive[OF ultra_value_in_target, of "\<lambda>i. Def (Llevel (g i))"]
        unfolding def target_range by blast
      have "ae (\<lambda>i. g i \<in> elts (a i))" using \<open>b \<in> elts x\<close> by (simp add: b step.prems ultra_value_mem)
      moreover have "ae (\<lambda>i. h i \<in> elts (Def (Llevel (g i))))" using y by (simp add: def h ultra_value_mem)
      ultimately show "y \<in> elts (ultra_value (\<lambda>i. Llevel (a i)))" unfolding h ultra_value_mem
        by eventually_elim (auto simp: mem_Llevel)
    qed
  qed
  then show ?thesis by blast
qed

corollary target_contains_Llevel:
  assumes "a \<in> ultrapower_target"
  shows "Llevel a \<in> ultrapower_target"
proof -
  from assms obtain f where "a = ultra_value f" unfolding target_range by blast
  with ultra_value_in_target[of "\<lambda>i. Llevel (f i)"] show ?thesis by (simp add: ultra_value_Llevel)
qed

corollary target_contains_constructible: "constructible x \<Longrightarrow> x \<in> ultrapower_target"
  unfolding constructible_def using target_contains_ordinals target_contains_Llevel target_transitive by blast

corollary target_eq_UNIV: "V_equals_L \<Longrightarrow> ultrapower_target = UNIV"
  unfolding V_equals_L_def using target_contains_constructible by blast

end

end
