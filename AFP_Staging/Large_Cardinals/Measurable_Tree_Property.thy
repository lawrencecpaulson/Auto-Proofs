section \<open>Branches selected by a measure\<close>

theory Measurable_Tree_Property
  imports Cardinal_Trees
begin

context cardinal_measure
begin

lemma infinite_cardinal: "InfCard \<kappa>"
  using cardinal uncountable by (simp add: InfCard_def less_imp_le)

lemmas ordinal = Card_is_Ord[OF cardinal]

lemma measure_Int:
  assumes "A \<in> U" "B \<in> U"
  shows "A \<inter> B \<in> U"
proof -
  have "{i \<in> elts \<kappa>. \<forall>X\<in>{A,B}. i \<in> X} \<in> U"
    by (rule complete) (use assms infinite_cardinal in \<open>auto simp: finite_lesspoll_infinite InfCard_iff\<close>)
  then show ?thesis by (rule upward) (use subsets[OF \<open>A \<in> U\<close>] in auto)
qed

lemma measure_intersects: "A \<in> U \<Longrightarrow> B \<in> U \<Longrightarrow> A \<inter> B \<noteq> {}"
  using measure_Int[of A B] proper by metis

lemma indexed_intersection:
  assumes "D \<prec> elts \<kappa>" "\<And>x. x \<in> D \<Longrightarrow> F x \<in> U"
  shows "{i\<in>elts \<kappa>. \<forall>x\<in>D. i \<in> F x} \<in> U"
proof -
  have "F ` D \<subseteq> U" using assms by blast
  moreover have "F ` D \<prec> elts \<kappa>" by (rule lesspoll_trans1[OF image_lepoll \<open>D \<prec> elts \<kappa>\<close>])
  ultimately have "{i\<in>elts \<kappa>. \<forall>A\<in>F ` D. i \<in> A} \<in> U" by (rule complete)
  then show ?thesis by simp
qed

lemma common_point:
  assumes "B \<in> U" "D \<prec> elts \<kappa>" "\<And>x. x \<in> D \<Longrightarrow> F x \<in> U"
  obtains i where "i \<in> B" "\<And>x. x \<in> D \<Longrightarrow> i \<in> F x"
proof -
  have "{i\<in>elts \<kappa>. \<forall>x\<in>D. i \<in> F x} \<in> U" by (rule indexed_intersection) fact+
  from measure_intersects[OF \<open>B \<in> U\<close> this] that show thesis by blast
qed

lemma complement_small:
  assumes "D \<subseteq> elts \<kappa>" "D \<prec> elts \<kappa>"
  shows "elts \<kappa> - D \<in> U"
proof -
  have "elts \<kappa> - {x} \<in> U" if "x \<in> D" for x
    using \<open>D \<subseteq> elts \<kappa>\<close> that nonprincipal by (intro decides) blast+
  then have "{i\<in>elts \<kappa>. \<forall>x\<in>D. i \<in> elts \<kappa> - {x}} \<in> U" (is "?I \<in> U")
    by (rule indexed_intersection[OF \<open>D \<prec> elts \<kappa>\<close>])
  moreover have "?I = elts \<kappa> - D" by blast
  ultimately show ?thesis by simp
qed

lemma tail_in_measure:
  assumes "i \<in> elts \<kappa>"
  shows "ordinal_tail \<kappa> i \<in> U"
proof -
  have "succ i \<in> elts \<kappa>" using infinite_cardinal assms
    by (simp add: InfCard_is_Limit succ_in_Limit_iff)
  then have "elts \<kappa> - elts (succ i) \<in> U"
    using ordinal cardinal
    by (intro complement_small) (blast intro: Ord_trans mem_Card_imp_lesspoll)+
  moreover have "elts \<kappa> - elts (succ i) = ordinal_tail \<kappa> i"
    using Ord_linear_elts[OF ordinal _ assms] mem_not_sym by auto
  ultimately show ?thesis by simp
qed

lemma regular: "regular_cardinal \<kappa>"
proof -
  have "\<exists>j\<in>elts \<kappa>. A \<subseteq> elts j" if "A \<subseteq> elts \<kappa>" "A \<prec> elts \<kappa>" for A
  proof -
    obtain j where "j \<in> elts \<kappa>" "\<And>i. i \<in> A \<Longrightarrow> j \<in> ordinal_tail \<kappa> i"
      by (rule common_point[OF carrier \<open>A \<prec> elts \<kappa>\<close>])
         (use \<open>A \<subseteq> elts \<kappa>\<close> tail_in_measure in auto)
    then show ?thesis by blast
  qed
  with cardinal uncountable show ?thesis
    by (simp add: regular_cardinal_def less_imp_le)
qed

lemma large_fibre:
  assumes "B \<in> U" "D \<prec> elts \<kappa>" "f ` B \<subseteq> D"
  obtains x where "x \<in> D" "{i \<in> B. f i = x} \<in> U"
proof (rule ccontr)
  let ?F = "\<lambda>x. {i\<in>B. f i = x}"
  assume "\<not> thesis"
  with that have "?F x \<notin> U" if "x \<in> D" for x using \<open>x \<in> D\<close> by blast
  then have "elts \<kappa> - ?F x \<in> U" if "x \<in> D" for x
    using subsets[OF \<open>B \<in> U\<close>] that by (intro decides) blast+
  then obtain i where "i \<in> B" "\<And>x. x \<in> D \<Longrightarrow> i \<in> elts \<kappa> - ?F x"
    using common_point[OF \<open>B \<in> U\<close> \<open>D \<prec> elts \<kappa>\<close>, of "\<lambda>x. elts \<kappa> - ?F x"] by blast
  with \<open>f ` B \<subseteq> D\<close> show False by blast
qed

lemma strong_limit: "strong_limit_cardinal \<kappa>"
proof -
  have "vcard (VPow x) < \<kappa>" if "vcard x < \<kappa>" for x
  proof (rule ccontr)
    assume "\<not> vcard (VPow x) < \<kappa>"
    then have "\<kappa> \<le> vcard (VPow x)" using ordinal by (simp add: Ord_not_less)
    then have "elts \<kappa> \<lesssim> elts (vcard (VPow x))"
      using cardinal_le_lepoll[of \<kappa>] Card_cardinal_eq[OF cardinal] by simp
    also have "elts (vcard (VPow x)) \<approx> elts (VPow x)" by (rule cardinal_eqpoll)
    finally obtain h where "inj_on h (elts \<kappa>)" and range: "h ` elts \<kappa> \<subseteq> elts (VPow x)"
      unfolding lepoll_def by blast
    let ?A = "\<lambda>a. {i\<in>elts \<kappa>. a \<in> elts (h i)}"
    let ?F = "\<lambda>a. if ?A a \<in> U then ?A a else elts \<kappa> - ?A a"
    have large: "?F a \<in> U" for a by (simp add: decides)
    have "elts x \<prec> elts \<kappa>" using that by (simp only: vcard_less_iff_lesspoll[OF cardinal])
    let ?C = "{i\<in>elts \<kappa>. \<forall>a\<in>elts x. i \<in> ?F a}"
    have "?C \<in> U" by (rule indexed_intersection[OF \<open>elts x \<prec> elts \<kappa>\<close> large])
    then have "?C \<noteq> {}" using proper by metis
    then obtain i where "i \<in> ?C" by blast
    have "elts \<kappa> - {i} \<in> U" using \<open>i \<in> ?C\<close> nonprincipal by (intro decides) auto
    from measure_intersects[OF \<open>?C \<in> U\<close> this] obtain j where "j \<in> ?C" "i \<noteq> j" by blast
    have "h i \<le> x" "h j \<le> x" using range \<open>i \<in> ?C\<close> \<open>j \<in> ?C\<close> by auto
    moreover have "a \<in> elts (h i) \<longleftrightarrow> a \<in> elts (h j)" if "a \<in> elts x" for a
    proof -
      have "i \<in> ?F a" "j \<in> ?F a" using \<open>i \<in> ?C\<close> \<open>j \<in> ?C\<close> that by blast+
      then show ?thesis by (cases "?A a \<in> U") auto
    qed
    ultimately have "h i = h j" by (intro ZFC_in_HOL.ext) (auto simp: less_eq_V_def)
    with \<open>inj_on h (elts \<kappa>)\<close> \<open>i \<in> ?C\<close> \<open>j \<in> ?C\<close> \<open>i \<noteq> j\<close>
    show False unfolding inj_on_def by blast
  qed
  with cardinal show ?thesis unfolding strong_limit_cardinal_def by blast
qed

theorem tree_property: "tree_property \<kappa>"
  unfolding tree_property_def
proof (intro allI impI)
  fix T p assume "cardinal_tree \<kappa> T p"
  then interpret t: cardinal_tree \<kappa> T p .
  obtain a where node: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> a i \<in> T i"
    using bchoice[of "elts \<kappa>" "\<lambda>i u. u \<in> T i"] t.inhabited by blast
  let ?cell = "\<lambda>i x. {j \<in> ordinal_tail \<kappa> i. p i j (a j) = x}"
  have "\<forall>i\<in>elts \<kappa>. \<exists>x. x \<in> T i \<and> ?cell i x \<in> U"
  proof (intro ballI)
    fix i assume "i \<in> elts \<kappa>"
    have "(\<lambda>j. p i j (a j)) ` ordinal_tail \<kappa> i \<subseteq> T i" using node t.ancestor by blast
    with large_fibre[OF tail_in_measure[OF \<open>i \<in> elts \<kappa>\<close>] t.width[OF \<open>i \<in> elts \<kappa>\<close>]]
    show "\<exists>x. x \<in> T i \<and> ?cell i x \<in> U" by blast
  qed
  from bchoice[OF this] obtain b where level: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> b i \<in> T i"
    and cell: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> ?cell i (b i) \<in> U" by blast
  have "p i j (b j) = b i" if "j \<in> elts \<kappa>" "i \<in> elts j" for i j
  proof -
    have "i \<in> elts \<kappa>" using that ordinal Ord_trans by blast
    obtain k where "k \<in> ?cell i (b i)" "k \<in> ?cell j (b j)"
      using measure_intersects[OF cell[OF \<open>i \<in> elts \<kappa>\<close>] cell[OF \<open>j \<in> elts \<kappa>\<close>]] by blast
    then show ?thesis using t.compose[of k j i "a k"] node \<open>i \<in> elts j\<close> by auto
  qed
  with level show "\<exists>b. tree_branch \<kappa> T p b" unfolding tree_branch_def by blast
qed

end

theorem measurable_imp_tree_property:
  "measurable_cardinal \<kappa> \<Longrightarrow> tree_property \<kappa>"
  unfolding measurable_cardinal_def using cardinal_measure.tree_property by blast

theorem measurable_imp_strongly_inaccessible:
  assumes "measurable_cardinal \<kappa>"
  shows "strongly_inaccessible \<kappa>"
proof -
  obtain U where "cardinal_measure \<kappa> U"
    using assms unfolding measurable_cardinal_def by blast
  then interpret cardinal_measure \<kappa> U .
  show ?thesis using uncountable regular strong_limit
    unfolding strongly_inaccessible_def by blast
qed

corollary measurable_imp_weakly_compact:
  "measurable_cardinal \<kappa> \<Longrightarrow> weakly_compact_cardinal \<kappa>"
  by (simp add: weakly_compact_cardinal_def
        measurable_imp_tree_property measurable_imp_strongly_inaccessible)

end
