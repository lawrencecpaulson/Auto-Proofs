section \<open>Compactness for countable graph colourings\<close>

theory Graph_Colouring_Compactness
  imports Cardinal_Trees
begin

definition proper_colouring where
  "proper_colouring E A f \<longleftrightarrow> f ` A \<subseteq> elts \<omega> \<and>
     (\<forall>x\<in>A. \<forall>y\<in>A. (x,y) \<in> E \<longrightarrow> f x \<noteq> f y)"

lemma proper_colouring_restrict:
  "proper_colouring E A f \<Longrightarrow> B \<subseteq> A \<Longrightarrow> proper_colouring E B f"
  unfolding proper_colouring_def by blast

definition colouring_level where
  "colouring_level E i = VLambda i ` {f. proper_colouring E (elts i) f}"

lemma colouring_levelD:
  "t \<in> colouring_level E i \<Longrightarrow> proper_colouring E (elts i) (app t)"
  by (auto simp: colouring_level_def proper_colouring_def)

lemma colouring_level_width:
  assumes "strongly_inaccessible \<kappa>" "i \<in> elts \<kappa>"
  shows "colouring_level E i \<prec> elts \<kappa>"
  by (rule inaccessible_nat_function_family[OF assms])
     (auto simp: colouring_level_def proper_colouring_def intro!: VPi_I)

theorem weakly_compact_graph_colouring:
  assumes "weakly_compact_cardinal \<kappa>"
    and local: "\<And>A. A \<subseteq> elts \<kappa> \<Longrightarrow> A \<prec> elts \<kappa> \<Longrightarrow> \<exists>f. proper_colouring E A f"
  shows "\<exists>f. proper_colouring E (elts \<kappa>) f"
proof -
  have inacc: "strongly_inaccessible \<kappa>" and tp: "tree_property \<kappa>"
    using assms(1) by (simp_all add: weakly_compact_cardinal_def)
  then have "Card \<kappa>" "InfCard \<kappa>"
    by (auto simp: strongly_inaccessible_def regular_cardinal_def InfCard_def less_imp_le)
  then have "Ord \<kappa>" "Limit \<kappa>" by (auto intro: Card_is_Ord InfCard_is_Limit)
  have "cardinal_tree \<kappa> (colouring_level E) ancestor_restriction"
  proof (rule restriction_tree[OF \<open>Ord \<kappa>\<close>])
    fix i assume "i \<in> elts \<kappa>"
    then have "elts i \<subseteq> elts \<kappa>" "elts i \<prec> elts \<kappa>" using \<open>Ord \<kappa>\<close> \<open>Card \<kappa>\<close>
      by (blast intro: Ord_trans, blast intro: lt_Card_imp_lesspoll OrdmemD Ord_in_Ord)
    then show "colouring_level E i \<noteq> {}" using local unfolding colouring_level_def by blast
  next
    show "colouring_level E i \<prec> elts \<kappa>" if "i \<in> elts \<kappa>" for i
      using inacc that by (rule colouring_level_width)
  next
    fix i j t assume "j \<in> elts \<kappa>" "i \<in> elts j" "t \<in> colouring_level E j"
    then have "proper_colouring E (elts i) (app t)"
      using \<open>Ord \<kappa>\<close> by (blast intro: proper_colouring_restrict colouring_levelD Ord_trans Ord_in_Ord)
    then show "VLambda i (app t) \<in> colouring_level E i" unfolding colouring_level_def by blast
  qed
  with tp obtain b where branch: "tree_branch \<kappa> (colouring_level E) ancestor_restriction b"
    unfolding tree_property_def by blast
  obtain f where agree: "\<And>i x. i \<in> elts \<kappa> \<Longrightarrow> x \<in> elts i \<Longrightarrow> f x = app (b i) x"
    by (rule branch_union[OF \<open>Limit \<kappa>\<close> branch]) blast
  have colour: "proper_colouring E (elts i) f" if "i \<in> elts \<kappa>" for i
  proof -
    have "proper_colouring E (elts i) (app (b i))"
      using that branch unfolding tree_branch_def by (blast intro: colouring_levelD)
    then show ?thesis using agree[OF that] unfolding proper_colouring_def by fastforce
  qed
  have "proper_colouring E (elts \<kappa>) f" using colour two_below_limit[OF \<open>Limit \<kappa>\<close>]
    unfolding proper_colouring_def by blast
  then show ?thesis by blast
qed

end
