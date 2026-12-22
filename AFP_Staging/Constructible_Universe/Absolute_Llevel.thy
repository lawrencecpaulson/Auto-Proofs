section \<open>Absoluteness of the constructible hierarchy\<close>

theory Absolute_Llevel
  imports Absolute_Def Constructible_Model
begin

lemma fo_reads [first_order_intros]: "first_order (\<lambda>M e. reads M (e r) (e i) (e x))"
  unfolding reads_def by synthesize_formula

definition level_step where
  "level_step M R i X \<longleftrightarrow> (\<forall>z\<in>M. z \<in> elts X \<longleftrightarrow>
    (\<exists>b\<in>M. b \<in> elts i \<and> (\<exists>t\<in>M. reads M R b t \<and> (\<exists>D\<in>M. Def_graph M t D \<and> z \<in> elts D))))"

lemma fo_level_step [first_order_intros]: "first_order (\<lambda>M e. level_step M (e r) (e i) (e x))"
  unfolding level_step_def by synthesize_formula

text \<open>A history through an ordinal also witnesses the recursion through each
  smaller ordinal. Its entries beyond the requested ordinal are immaterial.\<close>

definition level_run where
  "level_run M R a \<longleftrightarrow> (\<forall>i\<in>M. i \<in> elts a \<or> i=a \<longrightarrow>
     (\<exists>x\<in>M. reads M R i x \<and> level_step M R i x))"

definition level_graph where
  "level_graph M a X \<longleftrightarrow> (\<exists>R\<in>M. level_run M R a \<and> reads M R a X)"

lemma fo_level_graph [first_order_intros]: "first_order (\<lambda>M e. level_graph M (e a) (e x))"
  unfolding level_graph_def level_run_def by synthesize_formula

definition level_history where "level_history a = ZFC_in_HOL.set ((\<lambda>b. \<langle>b,Llevel b\<rangle>) ` elts a)"

lemma reads_level_history: "b \<in> elts a \<Longrightarrow> reads M (level_history a) b (Llevel b)"
  unfolding reads_def level_history_def by auto

lemma level_history_succ: "level_history (succ a) = vinsert \<langle>a,Llevel a\<rangle> (level_history a)"
  unfolding level_history_def by (rule V_equalityI) auto

context transitive_ZF
begin

lemma replace_binary:
  assumes "first_order (\<lambda>M e. P M (e 0) (e 1))" "A \<in> M"
    and closed: "\<And>x. x \<in> elts A \<Longrightarrow> f x \<in> M"
    and graph: "\<And>x y. \<lbrakk>x \<in> elts A; y \<in> M\<rbrakk> \<Longrightarrow> P M x y \<longleftrightarrow> y=f x"
  shows "ZFC_in_HOL.set (f ` elts A) \<in> M"
proof (rule replace[where e="\<lambda>_. A" and i=0 and j=1 and p="formula_for (\<lambda>M e. P M (e 0) (e 1))"])
  fix x assume "x \<in> elts A"
  then have "x \<in> M" using transitive[OF assms(2)] by blast
  have env: "range ((\<lambda>_. A)(0:=x,1:=y)::nat \<Rightarrow> V) \<subseteq> M" if "y \<in> M" for y
    by (intro model_env_update) (use assms(2) that \<open>x \<in> M\<close> in auto)
  show "computes_in M (formula_for (\<lambda>M e. P M (e 0) (e 1))) (\<lambda>_. A) 0 1 x (f x)"
    unfolding computes_in_def
    using formula_for[OF assms(1) env] closed[OF \<open>x \<in> elts A\<close>] graph[OF \<open>x \<in> elts A\<close>] by simp
qed (use assms in auto)

lemma level_step_agrees:
  assumes "i \<in> M" "X \<in> M" "Llevel i \<in> M"
    and pred: "\<And>b. b \<in> elts i \<Longrightarrow> Llevel b \<in> M"
    and rows: "\<And>b. b \<in> elts i \<Longrightarrow> reads M R b (Llevel b)"
  shows "level_step M R i X \<longleftrightarrow> X=Llevel i"
proof -
  have row: "reads M R b t \<longleftrightarrow> t=Llevel b" if "b \<in> elts i" "t \<in> M" for b t
    using rows[OF that(1)] reads_unique that(2) by metis
  have part: "(\<exists>t\<in>M. reads M R b t \<and> (\<exists>D\<in>M. Def_graph M t D \<and> z \<in> elts D)) \<longleftrightarrow> z \<in> elts (Def (Llevel b))"
    if "b \<in> elts i" for b z
    by (simp add: row[OF that] pred[OF that] Def_absolute Def_closed cong: bex_cong)
  have point: "(\<exists>b\<in>M. b \<in> elts i \<and> (\<exists>t\<in>M. reads M R b t \<and> (\<exists>D\<in>M. Def_graph M t D \<and> z \<in> elts D))) \<longleftrightarrow>
    z \<in> elts (Llevel i)" for z
    unfolding mem_Llevel using part[of _ z] transitive[OF assms(1)] by blast
  show ?thesis unfolding level_step_def by (simp only: point model_extensionality[OF assms(2,3)])
qed

theorem Llevel_in_model:
  assumes "Ord a" "a \<in> M"
  shows "Llevel a \<in> M \<and> (\<forall>X\<in>M. level_graph M a X \<longleftrightarrow> X=Llevel a)"
  using assms
proof (induction a rule: eps_induct)
  case (step a)
  have pred: "b \<in> M" "Ord b" if "b \<in> elts a" for b
    using that step.prems transitive Ord_in_Ord by blast+
  have ih: "Llevel b \<in> M" "X \<in> M \<Longrightarrow> level_graph M b X \<longleftrightarrow> X=Llevel b" if "b \<in> elts a" for b X
    using step.IH[OF that pred(2)[OF that] pred(1)[OF that]] by auto
  have fo: "first_order (\<lambda>M e. \<exists>t\<in>M. level_graph M (e 0) t \<and> Def_graph M t (e 1))"
           "first_order (\<lambda>M e. \<exists>t\<in>M. level_graph M (e 0) t \<and> e 1 = \<langle>e 0,t\<rangle>)"
    by synthesize_formula+
  have "ZFC_in_HOL.set ((\<lambda>b. Def (Llevel b)) ` elts a) \<in> M"
    by (rule replace_binary[OF fo(1) step.prems(2)]) (simp_all add: ih Def_absolute Def_closed cong: bex_cong)
  from union_closed[OF this] have level: "Llevel a \<in> M" by (simp add: Llevel_unfold[of a])
  have "level_history a \<in> M" unfolding level_history_def
    by (rule replace_binary[OF fo(2) step.prems(2)]) (simp_all add: ih pred pair_closed cong: bex_cong)
  then have history: "level_history (succ a) \<in> M" unfolding level_history_succ
    by (intro vinsert_closed pair_closed step.prems level)
  have below: "b \<in> elts a" if "i \<in> elts (succ a)" "b \<in> elts i" for b i
    using that step.prems(1) by (auto intro: Ord_trans)
  have upto: "Llevel i \<in> M" if "i \<in> elts (succ a)" for i
    using that ih(1) level by auto
  let ?R = "level_history (succ a)"
  have actual: "level_step M ?R i (Llevel i)" if "i \<in> elts (succ a)" "i \<in> M" for i
    by (subst level_step_agrees[OF that(2) upto[OF that(1)] upto[OF that(1)]])
       (use below[OF that(1)] ih(1) reads_level_history in auto)
  have "level_run M ?R a" unfolding level_run_def
    using upto actual reads_level_history[of _ "succ a" M] by auto
  with history have exists: "level_graph M a (Llevel a)" unfolding level_graph_def
    using reads_level_history[of a "succ a" M] by auto
  have sound: "X=Llevel a" if "X \<in> M" "level_graph M a X" for X
  proof -
    from that(2)
    obtain R where "R \<in> M" and run: "level_run M R a" and "reads M R a X" unfolding level_graph_def by blast
    have rows: "reads M R b (Llevel b)" if "b \<in> elts a" for b
    proof -
      from run pred(1)[OF that] that obtain t where "t \<in> M" "reads M R b t" unfolding level_run_def by blast
      have "level_run M R b" using run that below[of b] unfolding level_run_def by auto
      with \<open>R \<in> M\<close> \<open>reads M R b t\<close> ih(2)[OF that \<open>t \<in> M\<close>] show ?thesis unfolding level_graph_def by blast
    qed
    from run step.prems(2)
    obtain t where "t \<in> M" "reads M R a t" "level_step M R a t" unfolding level_run_def by blast
    then show ?thesis
      using reads_unique[OF \<open>reads M R a X\<close>] level_step_agrees[OF step.prems(2) \<open>t \<in> M\<close> level ih(1) rows] by blast
  qed
  from level sound exists show ?case by metis
qed

corollary Llevel_closed: "\<lbrakk>Ord a; a \<in> M\<rbrakk> \<Longrightarrow> Llevel a \<in> M"
  using Llevel_in_model by blast

corollary Llevel_absolute:
  "\<lbrakk>Ord a; a \<in> M; X \<in> M\<rbrakk> \<Longrightarrow> level_graph M a X \<longleftrightarrow> X=Llevel a"
  using Llevel_in_model by blast

end

definition internally_constructible where
  "internally_constructible M x \<longleftrightarrow> (\<exists>a\<in>M. Ord a \<and> (\<exists>X\<in>M. level_graph M a X \<and> x \<in> elts X))"

lemma fo_constructible [first_order_intros]: "first_order (\<lambda>M e. internally_constructible M (e i))"
  unfolding internally_constructible_def by synthesize_formula

lemma (in transitive_ZF) internally_constructible_iff:
  "internally_constructible M x \<longleftrightarrow> (\<exists>a\<in>M. Ord a \<and> x \<in> elts (Llevel a))"
  unfolding internally_constructible_def using Llevel_absolute Llevel_closed by metis

corollary (in transitive_ZF) contains_L:
  assumes "\<And>a. Ord a \<Longrightarrow> a \<in> M"
  shows "L_class \<subseteq> M"
  unfolding constructible_def using Llevel_closed assms transitive by blast

theorem constructible_in_L: "internally_constructible L_class x \<longleftrightarrow> constructible x"
  unfolding constructible.internally_constructible_iff
  using ordinals_constructible constructible_def by blast

definition universal_sentence where
  "universal_sentence P = fm_all 0 (rename_formula (formula_for (\<lambda>M e. P M (e 0))) (\<lambda>_. 0))"

lemma universal_sentence_closed: "free_variables (universal_sentence P) = {}"
proof -
  let ?p = "formula_for (\<lambda>M e. P M (e 0))"
  let ?n = "variable_bound ?p"
  let ?vs = "map (\<lambda>_. 0::nat) [0..<?n]"
  note bound = below_variable_bound[where p="?p"]
  have "well_scoped (length ?vs) (relation_of id ?p)"
    by (rule well_scoped_relation_of) (simp add: bound del: upt_Suc)
  from free_variables_formula_of[OF this, of "Suc (Max (list.set ?vs))"]
  show ?thesis unfolding universal_sentence_def rename_formula_def Let_def by (auto simp del: upt_Suc)
qed

lemma (in transitive_ZF) universal_sentence_iff:
  assumes "first_order (\<lambda>M e. P M (e 0))"
  shows "set_satisfies M e (universal_sentence P) \<longleftrightarrow> (\<forall>x\<in>M. P M x)"
proof -
  have "set_satisfies M (\<lambda>_. x) (formula_for (\<lambda>M e. P M (e 0))) \<longleftrightarrow> P M x"
    if "x \<in> M" for x using formula_for[OF assms, where e="\<lambda>_. x"] that by simp
  then show ?thesis
    by (simp add: universal_sentence_def satisfies_rename_formula comp_def cong: ball_cong)
qed

definition V_equals_L_fm where "V_equals_L_fm = universal_sentence internally_constructible"

lemma V_equals_L_sentence: "free_variables V_equals_L_fm = {}"
  unfolding V_equals_L_fm_def by (rule universal_sentence_closed)

lemma (in transitive_ZF) V_equals_L_fm_iff:
  "set_satisfies M e V_equals_L_fm \<longleftrightarrow> (\<forall>x\<in>M. internally_constructible M x)"
  unfolding V_equals_L_fm_def by (rule universal_sentence_iff[OF fo_constructible])

theorem L_satisfies_V_equals_L: "set_satisfies L_class e V_equals_L_fm"
  by (simp add: constructible.V_equals_L_fm_iff constructible_in_L)

theorem universe_V_equals_L: "set_satisfies UNIV e V_equals_L_fm \<longleftrightarrow> V_equals_L"
  by (simp add: universe.V_equals_L_fm_iff universe.internally_constructible_iff V_equals_L_def constructible_def)

end
