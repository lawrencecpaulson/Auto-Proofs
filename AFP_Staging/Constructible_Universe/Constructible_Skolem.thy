section \<open>Definable Skolem functions for the constructible universe\<close>

theory Constructible_Skolem
  imports Constructible_Choice
begin

definition witnesses where
  "witnesses p i e = {x\<in>L_class. set_satisfies L_class (e(i:=x)) p}"

definition L_skolem where
  "L_skolem p i e = (if witnesses p i e = {} then 0 else L_least (witnesses p i e))"

lemma witnesses_update [simp]: "witnesses p i (e(i:=z)) = witnesses p i e"
  by (simp add: witnesses_def)

lemma L_skolem_closed: "L_skolem p i e \<in> L_class"
  unfolding L_skolem_def using L_least(1)[of "witnesses p i e"] constructible.zero_closed
  by (auto simp: witnesses_def)

theorem L_skolem_witness:
  assumes "\<exists>x\<in>L_class. set_satisfies L_class (e(i:=x)) p"
  shows "set_satisfies L_class (e(i:=L_skolem p i e)) p"
proof -
  have "witnesses p i e \<noteq> {}" using assms unfolding witnesses_def by blast
  from L_least(1)[OF this] show ?thesis unfolding L_skolem_def using \<open>witnesses p i e \<noteq> {}\<close> by (auto simp: witnesses_def)
qed

definition skolem_graph where
  "skolem_graph p i M e \<longleftrightarrow>
     (set_satisfies M e p \<and> (\<forall>y\<in>M. set_satisfies M (e(i:=y)) p \<longrightarrow> \<not>constructible_less M y (e i))) \<or>
     (e i=0 \<and> \<not>(\<exists>y\<in>M. set_satisfies M (e(i:=y)) p))"

lemma fo_updated_test: "first_order (\<lambda>M e. set_satisfies M ((e \<circ> f)(i:=e j)) p)"
proof (rule first_orderI[where p="rename_formula p (f(i:=j))"])
  have "e \<circ> f(i:=j) = (e \<circ> f)(i:=e j)" for e :: "nat \<Rightarrow> V"
    by (rule HOL.ext) simp
  then show "\<And>M e. transitive_ZF M \<Longrightarrow> range e \<subseteq> M \<Longrightarrow>
      set_satisfies M e (rename_formula p (f(i:=j))) = set_satisfies M ((e \<circ> f)(i:=e j)) p"
    by (simp only: satisfies_rename_formula)
qed

lemma fo_skolem_graph: "first_order (skolem_graph p i)"
proof -
  have plain [first_order_intros]: "first_order (\<lambda>M e. set_satisfies M e p)" by (rule first_orderI) simp
  note fo_updated_test[first_order_intros]
  show ?thesis unfolding skolem_graph_def[abs_def] by synthesize_formula
qed

definition skolem_fm where "skolem_fm p i = formula_for (skolem_graph p i)"

theorem L_skolem_graph:
  assumes "range e \<subseteq> L_class" "x\<in>L_class"
  shows "set_satisfies L_class (e(i:=x)) (skolem_fm p i) \<longleftrightarrow> x=L_skolem p i e"
proof -
  have env: "range (e(i:=x)) \<subseteq> L_class" using assms by (auto simp: image_subset_iff)
  have "set_satisfies L_class (e(i:=x)) (skolem_fm p i) \<longleftrightarrow> skolem_graph p i L_class (e(i:=x))"
    unfolding skolem_fm_def by (rule transitive_ZF.formula_for[OF constructible.transitive_ZF_axioms fo_skolem_graph env])
  also have "\<dots> \<longleftrightarrow> x=L_skolem p i e"
  proof (cases "witnesses p i e = {}")
    case True with assms(2) show ?thesis unfolding skolem_graph_def L_skolem_def
      by (auto simp: witnesses_def)
  next
    case False
    have "witnesses p i e \<subseteq> L_class" by (auto simp: witnesses_def)
    from L_least_iff[OF this False, of x] False show ?thesis unfolding skolem_graph_def L_skolem_def
      using assms(2) by (auto simp: L_order_def witnesses_def)
  qed
  finally show ?thesis .
qed

end