section \<open>The ZF axioms in the constructible universe\<close>

theory Constructible_Model
  imports Constructible_Reflection Formula_Arguments
begin

lemma separation_table_section:
  assumes "range e \<subseteq> elts A"
  obtains bs t where "list.set bs \<subseteq> range e" "well_scoped (Suc (length bs)) t"
    "ZFC_in_HOL.set {x\<in>elts A. set_satisfies (elts A) (e(v:=x)) p}
       = table_section A (relation_table A (Suc (length bs)) t) bs"
proof -
  let ?bs = "map e [0..<variable_bound p]"
  let ?f = "\<lambda>i. if i=v then 0 else Suc i"
  let ?t = "relation_of ?f p"
  have sc: "well_scoped (Suc (length ?bs)) ?t"
    by (rule well_scoped_relation_of) (simp add: below_variable_bound del: upt_Suc)
  have bs: "list.set ?bs \<subseteq> elts A" using assms by auto
  have env: "set_satisfies (elts A) (e(v:=x)) p = set_satisfies (elts A) ((!) (x#?bs) \<circ> ?f) p" for x
    by (rule satisfies_cong) (simp add: below_variable_bound del: upt_Suc)
  show thesis by (rule that[OF _ sc]) (auto intro!: V_equalityI simp only: elts_table_section[OF bs] in_relation_of env
      elts_of_set small_Collect small_elts if_True set_map image_subsetI rangeI)
qed

lemma separation_in_Def:
  assumes "range e \<subseteq> elts A"
  shows "ZFC_in_HOL.set {x\<in>elts A. set_satisfies (elts A) (e(v:=x)) p} \<in> elts (Def A)"
proof -
  obtain bs t where bs: "list.set bs \<subseteq> range e" and scoped: "well_scoped (Suc (length bs)) t"
    and eq: "ZFC_in_HOL.set {x\<in>elts A. set_satisfies (elts A) (e(v:=x)) p} =
      table_section A (relation_table A (Suc (length bs)) t) bs" by (rule separation_table_section[OF assms])
  show ?thesis unfolding Def_iff_table_section
    by (rule exI[of _ bs], rule exI[of _ t]) (use bs scoped eq assms in blast)
qed

theorem constructible_comprehension:
  assumes "small S" "S \<subseteq> L_class" "range e \<subseteq> L_class"
    and truth: "\<And>x. x \<in> L_class \<Longrightarrow> x \<in> S \<longleftrightarrow> set_satisfies L_class (e(v:=x)) p"
  shows "constructible (ZFC_in_HOL.set S)"
proof -
  obtain a where level: "elementary_level a" and inside: "S \<union> range e \<subseteq> elts (Llevel a)"
    by (rule L_reflection[where X="S \<union> range e"]) (use assms(1-3) in auto)
  from level have "Ord a" unfolding elementary_level_def by simp
  let ?D = "elts (Llevel a)"
  have "S = {x\<in>?D. set_satisfies ?D (e(v:=x)) p}"
  proof (intro set_eqI)
    fix x
    have "range (e(v:=x)) \<subseteq> ?D" if "x \<in> ?D" using that inside by (auto simp: image_subset_iff)
    with level have "set_satisfies ?D (e(v:=x)) p = set_satisfies L_class (e(v:=x)) p" if "x \<in> ?D"
      using that unfolding elementary_level_def by blast
    with inside truth[of x] Llevel_subset[OF \<open>Ord a\<close>] show "x \<in> S \<longleftrightarrow> x \<in> {x\<in>?D. set_satisfies ?D (e(v:=x)) p}"
      by blast
  qed
  moreover have "ZFC_in_HOL.set {x\<in>?D. set_satisfies ?D (e(v:=x)) p} \<in> elts (Def (Llevel a))"
    by (rule separation_in_Def) (use inside in blast)
  ultimately have "ZFC_in_HOL.set S \<in> elts (Llevel (succ a))" by simp
  then show ?thesis using Llevel_subset[OF Ord_succ[OF \<open>Ord a\<close>]] by blast
qed

lemma shift_update_env:
  "((case_nat A e)(Suc i := x)) \<circ> Suc = e(i := x)"
  by (rule HOL.ext) simp

interpretation constructible: transitive_separation L_class
proof
  show "elts A \<subseteq> L_class" if "A \<in> L_class" for A using that by (rule L_transitive)
  fix A v p and e :: "nat \<Rightarrow> V" assume "A \<in> L_class" "range e \<subseteq> L_class"
  let ?g = "case_nat A e"
  let ?q = "Conj (Member (Suc v) 0) (rename_formula p Suc)"
  have "range ?g \<subseteq> L_class" using \<open>A \<in> L_class\<close> \<open>range e \<subseteq> L_class\<close>
    by (auto simp: image_subset_iff split: nat.splits)
  then show "ZFC_in_HOL.set {x \<in> elts A. set_satisfies L_class (e(v:=x)) p} \<in> L_class"
    using L_transitive[OF \<open>A \<in> L_class\<close>]
    by (intro CollectI constructible_comprehension[where e="?g" and v="Suc v" and p="?q"])
       (auto simp: satisfies_rename_formula shift_update_env)
qed

lemma constructible_doubleton:
  assumes "constructible a" "constructible b"
  shows "constructible (ZFC_in_HOL.set {a,b})"
proof -
  let ?e = "(\<lambda>_. a)(2:=b)"
  show ?thesis
    by (rule constructible_comprehension[where e="?e" and v=0 and p="fm_or (Equal 0 1) (Equal 0 2)"])
       (use assms in \<open>auto simp: small_upair image_subset_iff\<close>)
qed

interpretation constructible: transitive_ZF L_class
proof
  show "0 \<in> L_class" "\<omega> \<in> L_class" using ordinals_constructible by auto
  show "\<langle>a,b\<rangle> \<in> L_class" if "a \<in> L_class" "b \<in> L_class" for a b
    unfolding vpair_def' using that constructible_doubleton[of a a]
    by (simp add: constructible_doubleton)
  show "Sup (elts A) \<in> L_class" if "A \<in> L_class" for A
  proof -
    let ?U = "\<Union>(elts ` elts A)"
    have "constructible (ZFC_in_HOL.set ?U)"
      by (rule constructible_comprehension[where e="\<lambda>_. A" and v=0 and p="fm_bex 1 2 (Member 0 1)"])
         (use that L_transitive in auto)
    then show ?thesis by (simp add: Sup_V_def)
  qed
  show "\<exists>P\<in>L_class. elts P = {X\<in>L_class. X \<le> A}" if "A \<in> L_class" for A
  proof -
    let ?P = "{X\<in>L_class. X \<le> A}"
    have "small ?P" by (rule down[of _ "VPow A"]) auto
    moreover have "constructible (ZFC_in_HOL.set ?P)"
      by (rule constructible_comprehension[where e="\<lambda>_. A" and v=0 and p="fm_ball 1 0 (Member 1 2)"])
         (use \<open>small ?P\<close> that L_transitive in \<open>auto simp: less_eq_V_def\<close>)
    ultimately show ?thesis by (intro bexI[of _ "ZFC_in_HOL.set ?P"]) simp_all
  qed
  fix A i j p f and e :: "nat \<Rightarrow> V"
  assume "A \<in> L_class" "range e \<subseteq> L_class" "i \<noteq> j"
    and graph: "\<And>x. x \<in> elts A \<Longrightarrow> computes_in L_class p e i j x (f x)"
  let ?g = "case_nat A e"
  let ?q = "fm_bex (Suc i) 0 (rename_formula p Suc)"
  have env: "range ?g \<subseteq> L_class" using \<open>A \<in> L_class\<close> \<open>range e \<subseteq> L_class\<close>
    by (auto simp: image_subset_iff split: nat.splits)
  have shifts: "((?g(Suc j:=y, Suc i:=x)) \<circ> Suc) = e(i:=x,j:=y)" for x y
    using \<open>i \<noteq> j\<close> by (rule_tac HOL.ext) auto
  have "constructible (ZFC_in_HOL.set (f ` elts A))"
  proof (rule constructible_comprehension[OF _ _ env, where v="Suc j" and p="?q"])
    show "f ` elts A \<subseteq> L_class" using graph unfolding computes_in_def by blast
    fix y assume "y \<in> L_class"
    then show "y \<in> f ` elts A \<longleftrightarrow> set_satisfies L_class (?g(Suc j:=y)) ?q"
      using graph L_transitive[OF \<open>A \<in> L_class\<close>] unfolding computes_in_def
      by (simp add: satisfies_rename_formula shifts \<open>i \<noteq> j\<close>) blast
  qed simp
  then show "ZFC_in_HOL.set (f ` elts A) \<in> L_class" by simp
qed

end
