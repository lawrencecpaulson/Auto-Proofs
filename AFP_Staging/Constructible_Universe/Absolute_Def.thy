section \<open>Definable powersets in arbitrary transitive ZF models\<close>

theory Absolute_Def
  imports Absolute_Stages
begin

definition coded_stage_graph where
  "coded_stage_graph M A N S \<longleftrightarrow> (\<exists>o'\<in>M. o'=0 \<and> (\<exists>w\<in>M. w=\<omega> \<and>
     formula_test (iteration_fm stage_successor_fm) M [N,o',S,A,w]))"

lemma fo_coded_stage [first_order_intros]: "first_order (\<lambda>M e. coded_stage_graph M (e a) (e n) (e s))"
proof -
  have test [first_order_intros]: "first_order (\<lambda>M e. formula_test p M [e i,e j,e k,e l,e m])" for p i j k l m
    using fo_test[of "[i,j,k,l,m]" p] by simp
  show ?thesis unfolding coded_stage_graph_def by synthesize_formula
qed

definition stage_tables_graph where
  "stage_tables_graph M A N T \<longleftrightarrow> (\<exists>S\<in>M. coded_stage_graph M A N S \<and>
     (\<forall>R\<in>M. R \<in> elts T \<longleftrightarrow> (\<exists>j\<in>M. \<langle>j,R\<rangle> \<in> elts S)))"

lemma fo_stage_tables [first_order_intros]: "first_order (\<lambda>M e. stage_tables_graph M (e a) (e n) (e t))"
  unfolding stage_tables_graph_def by synthesize_formula

definition all_tables_graph where
  "all_tables_graph M A T \<longleftrightarrow> (\<exists>w\<in>M. w=\<omega> \<and> (\<forall>R\<in>M. R \<in> elts T \<longleftrightarrow>
     (\<exists>n\<in>M. n \<in> elts w \<and> (\<exists>S\<in>M. stage_tables_graph M A n S \<and> R \<in> elts S))))"

lemma fo_all_tables [first_order_intros]: "first_order (\<lambda>M e. all_tables_graph M (e a) (e t))"
  unfolding all_tables_graph_def by synthesize_formula

definition Def_graph where
  "Def_graph M A Y \<longleftrightarrow> (\<exists>T\<in>M. all_tables_graph M A T \<and>
    formula_test (rename_formula section_collection_fm (\<lambda>j. if j=1 then 0 else if j=2 then 1 else 2)) M [A,T,Y])"

lemma fo_Def_graph [first_order_intros]: "first_order (\<lambda>M e. Def_graph M (e a) (e y))"
  unfolding Def_graph_def by synthesize_formula

context transitive_ZF
begin

lemma coded_stage_closed: "A \<in> M \<Longrightarrow> coded_stage A k \<in> M"
  by (induction k) (auto intro: coded_successor_closed simp: coded_stage_def[of _ 0] zero_closed)

lemma coded_stage_graph_absolute:
  assumes "A \<in> M" "S \<in> M"
  shows "coded_stage_graph M A (ord_of_nat n) S \<longleftrightarrow> S = coded_stage A n"
proof -
  let ?e = "prefix_env [ord_of_nat n,0,S,A,\<omega>] (\<lambda>_. ord_of_nat n)"
  have env: "range ?e \<subseteq> M" by (intro range_prefix_env) (use assms zero_closed omega_closed in auto)
  have step: "computes_step M stage_successor_fm (\<lambda>h. ?e (3+h)) (ord_of_nat i) (coded_stage A i) (coded_stage A (Suc i))"
    for i
  proof (intro conjI ballI)
    fix y assume "y \<in> M"
    let ?g = "prefix_env [ord_of_nat i,coded_stage A i,y] (\<lambda>h. ?e (3+h))"
    have tail: "range (\<lambda>h. ?e (3+h)) \<subseteq> M" using env by blast
    have "range ?g \<subseteq> M"
      by (rule range_prefix_env[OF _ tail]) (use assms \<open>y \<in> M\<close> coded_stage_closed in auto)
    from stage_successor_absolute[OF assms(1) coded_stage_closed[OF assms(1)] this]
    show "set_satisfies M ?g stage_successor_fm \<longleftrightarrow> y = coded_stage A (Suc i)" by simp
  qed (rule coded_stage_closed[OF assms(1)])
  have "coded_stage A 0 = 0" by (simp add: coded_stage_def)
  with iteration_absolute(2)[where f="coded_stage A" and p=stage_successor_fm and n=n, OF env coded_stage_closed[OF assms(1)]]
  show ?thesis using step unfolding coded_stage_graph_def by (simp add: zero_closed omega_closed)
qed

lemma stage_tables_projection:
  "R \<in> elts (stage_tables A k) \<longleftrightarrow> (\<exists>j\<in>M. \<langle>j,R\<rangle> \<in> elts (coded_stage A k))"
  unfolding stage_tables_def elts_coded_stage using nat_closed
  by (auto simp: small_table_stage image_iff split_def)

lemma stage_tables_closed:
  assumes "A \<in> M"
  shows "stage_tables A k \<in> M"
proof -
  let ?S = "coded_stage A k" and ?D = "Sup (elts (Sup (elts (coded_stage A k))))"
  have "?S \<in> M" by (rule coded_stage_closed[OF assms])
  then have "?D \<in> M" by (intro union_closed)
  have "R \<in> elts ?D" if "\<langle>j,R\<rangle> \<in> elts ?S" for j R
  proof -
    have "ZFC_in_HOL.set {j,R} \<in> elts \<langle>j,R\<rangle>" "R \<in> elts (ZFC_in_HOL.set {j,R})"
      by (simp_all add: vpair_def')
    with that show ?thesis by (meson vsubsetD ZFC_in_HOL.Sup_upper small_elts)
  qed
  then have "{R\<in>elts ?D. \<exists>j\<in>M. \<langle>j,R\<rangle> \<in> elts ?S} = elts (stage_tables A k)"
    by (intro set_eqI, simp only: stage_tables_projection mem_Collect_eq) metis
  moreover have "first_order (\<lambda>M e. \<exists>j\<in>M. \<langle>j,e 1\<rangle> \<in> elts (e 0))" by synthesize_formula
  from separate_formula[OF this \<open>?D \<in> M\<close>, where e="\<lambda>_. ?S" and v=1] \<open>?S \<in> M\<close>
  have "ZFC_in_HOL.set {R\<in>elts ?D. \<exists>j\<in>M. \<langle>j,R\<rangle> \<in> elts ?S} \<in> M" by simp
  ultimately show ?thesis by simp
qed

lemma stage_tables_graph_absolute:
  assumes "A \<in> M" "T \<in> M"
  shows "stage_tables_graph M A (ord_of_nat k) T \<longleftrightarrow> T = stage_tables A k"
  unfolding stage_tables_graph_def
  using coded_stage_closed[OF assms(1), of k] model_extensionality[OF assms(2) stage_tables_closed[OF assms(1)], of k]
  by (simp add: coded_stage_graph_absolute[OF assms(1)] stage_tables_projection cong: bex_cong)

theorem computes_stage_tables:
  assumes "A \<in> M"
  shows "computes_in M (formula_for (\<lambda>M e. stage_tables_graph M (e 0) (e 1) (e 2))) (\<lambda>_. A) 1 2
    (ord_of_nat k) (stage_tables A k)"
proof -
  let ?P = "\<lambda>M e. stage_tables_graph M (e 0) (e 1) (e 2)"
  have env: "range ((\<lambda>_. A)(1:=ord_of_nat k,2:=z)::nat \<Rightarrow> V) \<subseteq> M" if "z \<in> M" for z
    by (intro model_env_update) (use assms that in auto)
  have "set_satisfies M ((\<lambda>_. A)(1:=ord_of_nat k,2:=z)) (formula_for ?P) \<longleftrightarrow> z=stage_tables A k"
    if "z \<in> M" for z
    using formula_for[OF fo_stage_tables[of 0 1 2] env[OF that]]
    by (simp add: stage_tables_graph_absolute assms that)
  then show ?thesis unfolding computes_in_def using stage_tables_closed[OF assms] by blast
qed

lemma definable_tables_closed:
  assumes "A \<in> M"
  shows "definable_tables A \<in> M"
proof -
  have "ZFC_in_HOL.set (range (stage_tables A)) \<in> M"
    by (rule replace_omega[OF _ _ computes_stage_tables[OF assms]]) (use assms in auto)
  from union_closed[OF this] show ?thesis by (simp add: definable_tables_def)
qed

lemma all_tables_graph_absolute:
  assumes "A \<in> M" "T \<in> M"
  shows "all_tables_graph M A T \<longleftrightarrow> T = definable_tables A"
proof -
  have point: "(\<exists>n\<in>M. n \<in> elts \<omega> \<and> (\<exists>S\<in>M. stage_tables_graph M A n S \<and> R \<in> elts S)) \<longleftrightarrow>
    R \<in> elts (definable_tables A)" for R
    unfolding definable_tables_def elts_\<omega>
    using stage_tables_graph_absolute[OF assms(1)] stage_tables_closed[OF assms(1)]
      nat_closed by auto
  show ?thesis
    unfolding all_tables_graph_def using model_extensionality[OF assms(2) definable_tables_closed[OF assms(1)]]
    by (simp add: omega_closed point)
qed

theorem Def_closed: "A \<in> M \<Longrightarrow> Def A \<in> M"
  by (rule Def_closed_from_stage_graph[where i=1 and j=2, OF _ _ _ computes_stage_tables]) auto

theorem Def_absolute:
  assumes "A \<in> M" "Y \<in> M"
  shows "Def_graph M A Y \<longleftrightarrow> Y = Def A"
proof -
  let ?T = "definable_tables A"
  let ?e = "prefix_env [A,?T,Y] (\<lambda>_. A) \<circ> (\<lambda>j::nat. if j=1 then 0 else if j=2 then 1 else 2)"
  have "range ?e \<subseteq> M" using assms definable_tables_closed[OF assms(1)] by (auto simp: image_subset_iff)
  from section_collection_absolute[OF this, where A=A]
  show ?thesis unfolding Def_graph_def
    by (simp add: satisfies_rename_formula all_tables_graph_absolute[OF assms(1)] definable_tables_closed assms cong: bex_cong)
qed

end

end
