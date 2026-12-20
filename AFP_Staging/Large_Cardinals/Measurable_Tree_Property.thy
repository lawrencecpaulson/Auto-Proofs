section \<open>Branches selected by a measure\<close>

theory Measurable_Tree_Property
  imports Cardinal_Trees
begin

context cardinal_measure
begin

lemma infinite_cardinal: "InfCard \<kappa>"
  using cardinal uncountable by (simp add: InfCard_def less_imp_le)

lemma ordinal: "Ord \<kappa>" using cardinal by (rule Card_is_Ord)

lemma measure_intersects: "A \<in> U \<Longrightarrow> B \<in> U \<Longrightarrow> A \<inter> B \<noteq> {}"
proof -
  assume "A \<in> U" "B \<in> U"
  have "{A,B} \<prec> elts \<kappa>"
    using infinite_cardinal by (simp add: finite_lesspoll_infinite InfCard_iff)
  with \<open>A \<in> U\<close> \<open>B \<in> U\<close> have "{i \<in> elts \<kappa>. \<forall>X\<in>{A,B}. i \<in> X} \<in> U"
    by (intro complete) auto
  then have "{i \<in> elts \<kappa>. \<forall>X\<in>{A,B}. i \<in> X} \<noteq> {}" using proper by metis
  then show ?thesis by auto
qed

lemma indexed_intersection:
  assumes "D \<prec> elts \<kappa>" "\<And>x. x \<in> D \<Longrightarrow> F x \<in> U"
  shows "{i\<in>elts \<kappa>. \<forall>x\<in>D. i \<in> F x} \<in> U"
proof -
  have "F ` D \<subseteq> U" using assms(2) by blast
  moreover have "F ` D \<prec> elts \<kappa>" by (rule lesspoll_trans1[OF image_lepoll assms(1)])
  ultimately have "{i\<in>elts \<kappa>. \<forall>A\<in>F ` D. i \<in> A} \<in> U" by (rule complete)
  then show ?thesis by simp
qed

lemma common_point:
  assumes "B \<in> U" "D \<prec> elts \<kappa>" and large: "\<And>x. x \<in> D \<Longrightarrow> F x \<in> U"
  obtains i where "i \<in> B" "\<And>x. x \<in> D \<Longrightarrow> i \<in> F x"
proof -
  have "{i\<in>elts \<kappa>. \<forall>x\<in>D. i \<in> F x} \<in> U" by (rule indexed_intersection[OF \<open>D \<prec> elts \<kappa>\<close> large])
  from measure_intersects[OF \<open>B \<in> U\<close> this]
  obtain i where "i \<in> B" "i \<in> {i\<in>elts \<kappa>. \<forall>x\<in>D. i \<in> F x}" by blast
  then show thesis by (intro that[of i]) auto
qed

lemma complement_small:
  assumes "D \<subseteq> elts \<kappa>" "D \<prec> elts \<kappa>"
  shows "elts \<kappa> - D \<in> U"
proof -
  have "elts \<kappa> - {x} \<in> U" if "x \<in> D" for x
    using assms(1) that nonprincipal by (intro decides) blast+
  then have "{i\<in>elts \<kappa>. \<forall>x\<in>D. i \<in> elts \<kappa> - {x}} \<in> U" by (rule indexed_intersection[OF assms(2)])
  moreover have "{i\<in>elts \<kappa>. \<forall>x\<in>D. i \<in> elts \<kappa> - {x}} = elts \<kappa> - D" by blast
  ultimately show ?thesis by simp
qed

lemma tail_in_measure:
  assumes "i \<in> elts \<kappa>"
  shows "ordinal_tail \<kappa> i \<in> U"
proof -
  have "succ i \<in> elts \<kappa>" using infinite_cardinal assms by (simp add: InfCard_is_Limit succ_in_Limit_iff)
  then have "elts (succ i) \<prec> elts \<kappa>"
    using ordinal cardinal by (blast intro: lt_Card_imp_lesspoll OrdmemD Ord_in_Ord)
  moreover have "elts (succ i) \<subseteq> elts \<kappa>" using \<open>succ i \<in> elts \<kappa>\<close> ordinal Ord_trans by blast
  ultimately have "elts \<kappa> - elts (succ i) \<in> U" using complement_small by blast
  moreover have "elts \<kappa> - elts (succ i) = ordinal_tail \<kappa> i"
  proof -
    have "Ord i" using ordinal assms by (rule Ord_in_Ord)
    have "j \<in> elts i \<or> j = i \<or> i \<in> elts j" if "j \<in> elts \<kappa>" for j
      using Ord_linear[OF Ord_in_Ord[OF ordinal that] \<open>Ord i\<close>] .
    then show ?thesis using mem_not_sym by auto
  qed
  ultimately show ?thesis by simp
qed

lemma regular: "regular_cardinal \<kappa>"
proof -
  have "\<exists>j\<in>elts \<kappa>. A \<subseteq> elts j" if "A \<subseteq> elts \<kappa>" "A \<prec> elts \<kappa>" for A
  proof -
    obtain j where "j \<in> elts \<kappa>" "\<And>i. i \<in> A \<Longrightarrow> j \<in> ordinal_tail \<kappa> i"
      by (rule common_point[OF carrier \<open>A \<prec> elts \<kappa>\<close>]) (use \<open>A \<subseteq> elts \<kappa>\<close> tail_in_measure in auto)
    then show ?thesis by blast
  qed
  with cardinal uncountable show ?thesis by (simp add: regular_cardinal_def less_imp_le)
qed

lemma large_fibre:
  assumes "B \<in> U" "D \<prec> elts \<kappa>" "f ` B \<subseteq> D"
  obtains x where "x \<in> D" "{i \<in> B. f i = x} \<in> U"
proof (rule ccontr)
  assume "\<not> thesis"
  with that have "{i \<in> B. f i = x} \<notin> U" if "x \<in> D" for x
    using \<open>x \<in> D\<close> by blast
  then have "elts \<kappa> - {i \<in> B. f i = x} \<in> U" if "x \<in> D" for x
    using subsets[OF assms(1)] that by (intro decides) blast+
  then obtain i where "i \<in> B" "\<And>x. x \<in> D \<Longrightarrow> i \<in> elts \<kappa> - {i \<in> B. f i = x}"
    using common_point[OF assms(1,2), of "\<lambda>x. elts \<kappa> - {i \<in> B. f i = x}"] by blast
  with assms(3) show False by blast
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
    finally obtain h where inj: "inj_on h (elts \<kappa>)" and range: "h ` elts \<kappa> \<subseteq> elts (VPow x)"
      unfolding lepoll_def by blast
    let ?A = "\<lambda>a. {i\<in>elts \<kappa>. a \<in> elts (h i)}"
    let ?F = "\<lambda>a. if ?A a \<in> U then ?A a else elts \<kappa> - ?A a"
    have large: "?F a \<in> U" for a by (simp add: decides)
    have "elts (vcard x) \<prec> elts \<kappa>" using that cardinal by (intro lt_Card_imp_lesspoll) auto
    then have "elts x \<prec> elts \<kappa>" using cardinal_eqpoll eqpoll_sym eq_lesspoll_trans by metis
    let ?C = "{i\<in>elts \<kappa>. \<forall>a\<in>elts x. i \<in> ?F a}"
    have C: "?C \<in> U" by (rule indexed_intersection[OF \<open>elts x \<prec> elts \<kappa>\<close> large])
    have "?C \<noteq> {}" using C proper by metis
    then obtain j where "j \<in> ?C" by blast
    have "?C \<subseteq> {j}"
    proof
      fix i assume "i \<in> ?C"
      have "h i \<le> x" "h j \<le> x" using range \<open>i \<in> ?C\<close> \<open>j \<in> ?C\<close> by auto
      moreover have "a \<in> elts (h i) \<longleftrightarrow> a \<in> elts (h j)" if "a \<in> elts x" for a
      proof -
        have "i \<in> ?F a" "j \<in> ?F a" using \<open>i \<in> ?C\<close> \<open>j \<in> ?C\<close> that by blast+
        then show ?thesis by (cases "?A a \<in> U") auto
      qed
      ultimately have "elts (h i) = elts (h j)" unfolding less_eq_V_def by blast
      then have "h i = h j" by (rule ZFC_in_HOL.ext)
      moreover have "i \<in> elts \<kappa>" "j \<in> elts \<kappa>" using \<open>i \<in> ?C\<close> \<open>j \<in> ?C\<close> by simp_all
      ultimately have "i = j" by (rule inj_onD[OF inj])
      then show "i \<in> {j}" by simp
    qed
    then have "{j} \<in> U" by (rule upward[OF C]) (use \<open>j \<in> ?C\<close> in simp)
    moreover have "j \<in> elts \<kappa>" using \<open>j \<in> ?C\<close> by simp
    ultimately show False using nonprincipal by blast
  qed
  with cardinal show ?thesis unfolding strong_limit_cardinal_def by blast
qed

theorem tree_property: "tree_property \<kappa>"
  unfolding tree_property_def
proof (intro allI impI)
  fix T p assume "cardinal_tree \<kappa> T p"
  then interpret t: cardinal_tree \<kappa> T p .
  obtain a where node: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> a i \<in> T i" by (rule t.choose_nodes) blast
  let ?cell = "\<lambda>i x. {j \<in> ordinal_tail \<kappa> i. p i j (a j) = x}"
  have "\<exists>x\<in>T i. ?cell i x \<in> U" if "i \<in> elts \<kappa>" for i
  proof -
    have "(\<lambda>j. p i j (a j)) ` ordinal_tail \<kappa> i \<subseteq> T i" using node t.ancestor by blast
    with large_fibre[OF tail_in_measure[OF that] t.width[OF that]] show ?thesis by blast
  qed
  then have "\<forall>i\<in>elts \<kappa>. \<exists>x. x \<in> T i \<and> ?cell i x \<in> U" by blast
  from bchoice[OF this] obtain b where "\<forall>i\<in>elts \<kappa>. b i \<in> T i \<and> ?cell i (b i) \<in> U" by blast
  then have level: "i \<in> elts \<kappa> \<Longrightarrow> b i \<in> T i" and cell: "i \<in> elts \<kappa> \<Longrightarrow> ?cell i (b i) \<in> U" for i by auto
  have "p i j (b j) = b i" if "j \<in> elts \<kappa>" "i \<in> elts j" for i j
  proof -
    have "i \<in> elts \<kappa>" using that ordinal Ord_trans by blast
    obtain k where "k \<in> ?cell i (b i)" "k \<in> ?cell j (b j)"
      using measure_intersects[OF cell[OF \<open>i \<in> elts \<kappa>\<close>] cell[OF \<open>j \<in> elts \<kappa>\<close>]] by blast
    then have "k \<in> elts \<kappa>" "j \<in> elts k" "p i k (a k) = b i" "p j k (a k) = b j" by auto
    with t.compose[OF \<open>k \<in> elts \<kappa>\<close> \<open>j \<in> elts k\<close> \<open>i \<in> elts j\<close> node[OF \<open>k \<in> elts \<kappa>\<close>]]
    show ?thesis by simp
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
  obtain U where "cardinal_measure \<kappa> U" using assms unfolding measurable_cardinal_def by blast
  then interpret cardinal_measure \<kappa> U .
  show ?thesis
    using uncountable regular strong_limit unfolding strongly_inaccessible_def by blast
qed

corollary measurable_imp_weakly_compact:
  "measurable_cardinal \<kappa> \<Longrightarrow> weakly_compact_cardinal \<kappa>"
  by (simp add: weakly_compact_cardinal_def measurable_imp_tree_property measurable_imp_strongly_inaccessible)

end
