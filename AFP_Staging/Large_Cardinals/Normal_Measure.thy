section \<open>Normal measures\<close>

theory Normal_Measure
  imports Ultrapower_Collapse
begin

locale normal_measure = cardinal_measure +
  assumes normal: "\<lbrakk>S \<in> U; \<And>a. a \<in> S \<Longrightarrow> f a \<in> elts a\<rbrakk> \<Longrightarrow>
     \<exists>b\<in>elts \<kappa>. {a\<in>S. f a = b} \<in> U"

context cardinal_measure
begin

text \<open>A representative of the critical point in the transitive target
  sends the original measure to a normal measure. Being below its value
  in the collapse forces a regressive function to have constant value
  on a set of measure one.\<close>

definition derived_measure where
  "derived_measure = {A. A \<subseteq> elts \<kappa> \<and> \<kappa> \<in> elts (ultrapower_embedding (ZFC_in_HOL.set A))}"

theorem derived_normal_measure: "normal_measure \<kappa> derived_measure"
proof -
  obtain h where "\<kappa> = ultra_value h"
    using target_contains_ordinals[OF ordinal] unfolding target_range by blast
  then have seed: "ultra_value h = \<kappa>" by simp
  let ?large = "\<lambda>A. eventually (\<lambda>i. h i \<in> A) measure_filter"
  let ?N = "{A. A \<subseteq> elts \<kappa> \<and> ?large A}"
  have "\<kappa> \<in> elts (ultrapower_embedding \<kappa>)" using embedding_moves_measure ordinal by (simp add: Ord_mem_iff_lt)
  then have kappa: "?large (elts \<kappa>)" unfolding ultrapower_embedding_def
    by (subst (asm) seed[symmetric]) (simp only: ultra_value_mem)
  have fibre: "\<not> ?large {b}" if "b \<in> elts \<kappa>" for b
  proof
    assume "?large {b}"
    then have "ultra_value h = ultrapower_embedding b" by (simp add: ultrapower_embedding_def ultra_value_eq)
    with seed embedding_fixes_below[OF that] that show False by auto
  qed
  have "normal_measure \<kappa> ?N"
  proof
    show "Card \<kappa>" "\<omega> < \<kappa>" by (fact cardinal uncountable)+
    show "elts \<kappa> \<in> ?N" "{} \<notin> ?N" using kappa by (simp_all add: measure.proper)
    show "A \<subseteq> elts \<kappa>" if "A \<in> ?N" for A using that by simp
    show "B \<in> ?N" if "A \<in> ?N" "A \<subseteq> B" "B \<subseteq> elts \<kappa>" for A B
      using that by (auto elim: eventually_mono)
    show "elts \<kappa> - A \<in> ?N" if "A \<subseteq> elts \<kappa>" "A \<notin> ?N" for A
      using that kappa by (simp add: eventually_conj_iff measure.eventually_not_iff)
    show "{i} \<notin> ?N" if "i \<in> elts \<kappa>" for i using fibre[OF that] by simp
    fix F assume "F \<subseteq> ?N" and "F \<prec> elts \<kappa>"
    then have "{i\<in>elts \<kappa>. \<forall>A\<in>F. i \<in> {i\<in>elts \<kappa>. h i \<in> A}} \<in> U"
      by (intro indexed_intersection) (auto simp: eventually_measure)
    then have "eventually (\<lambda>i. \<forall>A\<in>F. h i \<in> A) measure_filter"
      unfolding eventually_measure by (rule upward) auto
    with kappa show "{i\<in>elts \<kappa>. \<forall>A\<in>F. i \<in> A} \<in> ?N" by (simp add: eventually_conj_iff)
  next
    fix S f assume "S \<in> ?N" and regressive: "\<And>a. a \<in> S \<Longrightarrow> f a \<in> elts a"
    then have large: "?large S" by simp
    then have "eventually (\<lambda>i. f (h i) \<in> elts (h i)) measure_filter" by eventually_elim (rule regressive)
    then have below: "ultra_value (\<lambda>i. f (h i)) \<in> elts \<kappa>" using seed by (simp flip: ultra_value_mem)
    let ?b = "ultra_value (\<lambda>i. f (h i))"
    have "eventually (\<lambda>i. f (h i) = ?b) measure_filter"
      using embedding_fixes_below[OF below] by (simp only: ultrapower_embedding_def flip: ultra_value_eq)
    with large \<open>S \<in> ?N\<close> show "\<exists>b\<in>elts \<kappa>. {a\<in>S. f a = b} \<in> ?N"
      by (intro bexI[where x="?b"]) (auto simp: below eventually_conj_iff)
  qed
  moreover have "?N = derived_measure"
  proof (intro set_eqI)
    fix A
    have "?large A \<longleftrightarrow> \<kappa> \<in> elts (ultrapower_embedding (ZFC_in_HOL.set A))" if "A \<subseteq> elts \<kappa>"
      using ultra_value_mem[of h "\<lambda>_. ZFC_in_HOL.set A"] down[OF that]
      by (simp add: seed ultrapower_embedding_def)
    then show "A \<in> ?N \<longleftrightarrow> A \<in> derived_measure" unfolding derived_measure_def by auto
  qed
  ultimately show ?thesis by simp
qed

end

theorem measurable_normal_measure: "measurable_cardinal k \<Longrightarrow> \<exists>U. normal_measure k U"
  unfolding measurable_cardinal_def using cardinal_measure.derived_normal_measure by blast

context normal_measure
begin

abbreviation diagonal_set where
  "diagonal_set A \<equiv> {a\<in>elts \<kappa>. \<forall>b\<in>elts a. a \<in> A b}"

theorem diagonal_intersection:
  assumes "\<And>b. b \<in> elts \<kappa> \<Longrightarrow> A b \<in> U"
  shows "{a\<in>elts \<kappa>. \<forall>b\<in>elts a. a \<in> A b} \<in> U" (is "?D \<in> U")
proof (rule ccontr)
  assume "?D \<notin> U"
  then have "elts \<kappa> - ?D \<in> U" by (intro decides) auto
  have witnesses: "\<exists>b. b \<in> elts a \<and> a \<notin> A b" if "a \<in> elts \<kappa> - ?D" for a using that by auto
  let ?f = "\<lambda>a. SOME b. b \<in> elts a \<and> a \<notin> A b"
  have bad: "?f a \<in> elts a \<and> a \<notin> A (?f a)" if "a \<in> elts \<kappa> - ?D" for a
    by (rule someI_ex[OF witnesses[OF that]])
  obtain b where "b \<in> elts \<kappa>" and "{a\<in>elts \<kappa> - ?D. ?f a = b} \<in> U"
    using normal[OF \<open>elts \<kappa> - ?D \<in> U\<close>, where f="?f"] bad by blast
  with measure_intersects[OF assms[OF \<open>b \<in> elts \<kappa>\<close>] \<open>{a\<in>elts \<kappa> - ?D. ?f a = b} \<in> U\<close>] bad
  show False by blast
qed

lemma closure_points:
  assumes "\<And>b. b \<in> elts \<kappa> \<Longrightarrow> f b \<in> elts \<kappa>"
  shows "{a\<in>elts \<kappa>. \<forall>b\<in>elts a. f b \<in> elts a} \<in> U"
proof -
  have "ordinal_tail \<kappa> (f b) \<in> U" if "b \<in> elts \<kappa>" for b by (rule tail_in_measure[OF assms[OF that]])
  from diagonal_intersection[OF this] show ?thesis by (rule upward) auto
qed

lemma above_omega: "ordinal_tail \<kappa> \<omega> \<in> U"
  by (intro tail_in_measure) (use uncountable ordinal in \<open>simp add: Ord_mem_iff_lt\<close>)

lemma clubs_in_measure: "club_in \<kappa> C \<Longrightarrow> C \<in> U"
proof -
  assume "club_in \<kappa> C"
  then obtain f where above: "\<And>b. b \<in> elts \<kappa> \<Longrightarrow> f b \<in> C \<and> b \<in> elts (f b)"
    unfolding club_in_def unbounded_in_def by metis
  have sub: "C \<subseteq> elts \<kappa>" using \<open>club_in \<kappa> C\<close> by (simp add: club_in_def)
  have closed: "{a\<in>elts \<kappa>. \<forall>b\<in>elts a. f b \<in> elts a} \<in> U"
    by (rule closure_points) (use sub above in blast)
  show "C \<in> U"
  proof (rule upward[OF measure_Int[OF above_omega closed] _ sub], clarify)
    fix a assume "a \<in> elts \<kappa>" "\<omega> \<in> elts a" and cl: "\<forall>b\<in>elts a. f b \<in> elts a"
    have ord: "Ord a" by (rule Ord_in_Ord[OF ordinal \<open>a \<in> elts \<kappa>\<close>])
    have "unbounded_in a (C \<inter> elts a)" unfolding unbounded_in_def
      using cl above \<open>a \<in> elts \<kappa>\<close> ordinal by (blast intro: Ord_trans)
    moreover have "Limit a" unfolding Limit_def
    proof (intro conjI allI impI)
      show "Ord a" by fact
      show "0 \<in> elts a" using \<open>\<omega> \<in> elts a\<close> ord zero_in_omega by (rule_tac Ord_trans)
      show "succ b \<in> elts a" if "b \<in> elts a" for b
        using cl above[OF Ord_trans[OF that \<open>a \<in> elts \<kappa>\<close> ordinal]] that ord
        by (metis Ord_in_Ord OrdmemD succ_le_iff Ord_mem_iff_lt le_less_trans Ord_succ)
    qed
    ultimately show "a \<in> C" using \<open>club_in \<kappa> C\<close> \<open>a \<in> elts \<kappa>\<close> unfolding club_in_def by blast
  qed
qed

end

end
