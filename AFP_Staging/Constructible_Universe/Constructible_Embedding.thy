section \<open>Elementary self-embeddings of the constructible universe\<close>

theory Constructible_Embedding
  imports Constructible_Ultrapower
begin

definition elementary_L_embedding :: "(V \<Rightarrow> V) \<Rightarrow> bool" where
  "elementary_L_embedding j \<longleftrightarrow>
    (\<forall>x. constructible x \<longrightarrow> constructible (j x)) \<and>
    (\<forall>e p. range e \<subseteq> Collect constructible \<longrightarrow>
       set_satisfies (Collect constructible) (j \<circ> e) p = set_satisfies (Collect constructible) e p)"

lemma elementary_L_embedding_inj:
  assumes "elementary_L_embedding j"
  shows "inj_on j (Collect constructible)"
proof (rule inj_onI)
  fix x y assume "x \<in> Collect constructible" "y \<in> Collect constructible" "j x = j y"
  let ?e = "(\<lambda>_. y)(0 := x)"
  have "range ?e \<subseteq> Collect constructible"
    using \<open>x \<in> Collect constructible\<close> \<open>y \<in> Collect constructible\<close> by (auto split: if_splits)
  with assms have "set_satisfies (Collect constructible) (j \<circ> ?e) (Equal 0 1) =
                   set_satisfies (Collect constructible) ?e (Equal 0 1)"
    unfolding elementary_L_embedding_def by blast
  with \<open>j x = j y\<close> show "x = y" by simp
qed

context cardinal_measure
begin

lemma ultra_value_constructible:
  "constructible (ultra_value f) \<longleftrightarrow> ae (\<lambda>i. constructible (f i))"
proof -
  have levels: "ultra_value f \<in> elts (Llevel (ultra_value g)) \<longleftrightarrow>
      ae (\<lambda>i. f i \<in> elts (Llevel (g i)))" for g
    by (simp only: ultra_value_mem flip: ultra_value_Llevel)
  have "constructible (ultra_value f) \<longleftrightarrow>
      (\<exists>g. Ord (ultra_value g) \<and> ultra_value f \<in> elts (Llevel (ultra_value g)))"
    unfolding constructible_def using target_contains_ordinals[unfolded target_range] by blast
  also have "\<dots> \<longleftrightarrow> ae (\<lambda>i. constructible (f i))"
    by (simp only: constructible_def levels ultra_value_ordinal eventually_ex eventually_conj_iff)
  finally show ?thesis .
qed

theorem constructible_Los:
  "set_satisfies (Collect constructible) (\<lambda>x. ultra_value (e x)) p \<longleftrightarrow>
    ae (\<lambda>i. set_satisfies (Collect constructible) (\<lambda>x. e x i) p)"
proof (rule measure.Los_on)
  show "Collect constructible = ultra_value ` {f. ae (\<lambda>i. f i \<in> Collect constructible)}"
    using target_contains_constructible[unfolded target_range] by (auto simp flip: ultra_value_constructible)
qed (simp_all add: ultra_value_eq ultra_value_mem)

theorem ultrapower_elementary_L_embedding: "elementary_L_embedding ultrapower_embedding"
  using constructible_Los[where e="\<lambda>x _. e x" for e]
  by (simp add: elementary_L_embedding_def ultrapower_embedding_def ultra_value_constructible comp_def measure.proper)

end

theorem measurable_elementary_L_embedding:
  assumes "measurable_cardinal \<kappa>"
  obtains j where "elementary_L_embedding j" "\<And>a. a \<in> elts \<kappa> \<Longrightarrow> j a = a" "\<kappa> < j \<kappa>"
proof -
  obtain U where "cardinal_measure \<kappa> U" using assms unfolding measurable_cardinal_def by blast
  then interpret cardinal_measure \<kappa> U .
  show thesis by (rule that[OF ultrapower_elementary_L_embedding embedding_fixes_below embedding_moves_measure])
qed

corollary measurable_nontrivial_L_embedding:
  assumes "measurable_cardinal \<kappa>"
  shows "\<exists>j. elementary_L_embedding j \<and> (\<exists>x. constructible x \<and> j x \<noteq> x)"
proof -
  obtain j where "elementary_L_embedding j" "\<kappa> < j \<kappa>"
    using measurable_elementary_L_embedding[OF assms] by blast
  moreover have "constructible \<kappa>"
    using assms cardinal_measure.ordinal ordinals_constructible unfolding measurable_cardinal_def by blast
  ultimately show ?thesis by (metis less_irrefl)
qed

end
