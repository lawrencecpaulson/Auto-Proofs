section \<open>Compactness for countable graph colourings\<close>

theory Graph_Colouring_Compactness
  imports Cardinal_Trees
begin

definition proper_colouring where
  "proper_colouring E A f \<longleftrightarrow> f ` A \<subseteq> elts \<omega> \<and> (\<forall>x\<in>A. \<forall>y\<in>A. (x,y) \<in> E \<longrightarrow> f x \<noteq> f y)"

lemma proper_colouring_restrict:
  "proper_colouring E A f \<Longrightarrow> B \<subseteq> A \<Longrightarrow> proper_colouring E B f"
  unfolding proper_colouring_def by blast

definition colouring_level where
  "colouring_level E i = VLambda i ` {f. proper_colouring E (elts i) f}"

lemma colouring_levelD:
  "t \<in> colouring_level E i \<Longrightarrow> proper_colouring E (elts i) (app t)"
  by (auto simp: colouring_level_def proper_colouring_def)

theorem weakly_compact_graph_colouring:
  assumes "weakly_compact_cardinal \<kappa>"
    and "\<And>A. A \<subseteq> elts \<kappa> \<Longrightarrow> A \<prec> elts \<kappa> \<Longrightarrow> \<exists>f. proper_colouring E A f"
  shows "\<exists>f. proper_colouring E (elts \<kappa>) f"
proof -
  have "strongly_inaccessible \<kappa>" "tree_property \<kappa>"
    using \<open>weakly_compact_cardinal \<kappa>\<close> by (simp_all add: weakly_compact_cardinal_def)
  then have "Card \<kappa>" "InfCard \<kappa>"
    by (auto simp: strongly_inaccessible_def regular_cardinal_def
          InfCard_def less_imp_le)
  then have "Ord \<kappa>" "Limit \<kappa>" by (auto intro: Card_is_Ord InfCard_is_Limit)
  have "cardinal_tree \<kappa> (colouring_level E) ancestor_restriction"
  proof (rule restriction_tree[OF \<open>Ord \<kappa>\<close>])
    fix i assume "i \<in> elts \<kappa>"
    then have "elts i \<subseteq> elts \<kappa>" "elts i \<prec> elts \<kappa>" using \<open>Ord \<kappa>\<close> \<open>Card \<kappa>\<close>
      by (auto intro: Ord_trans mem_Card_imp_lesspoll)
    then show "colouring_level E i \<noteq> {}" using assms
      unfolding colouring_level_def by blast
  next
    show "colouring_level E i \<prec> elts \<kappa>" if "i \<in> elts \<kappa>" for i
      by (rule inaccessible_nat_function_family[OF \<open>strongly_inaccessible \<kappa>\<close> that])
         (auto simp: colouring_level_def proper_colouring_def intro!: VPi_I)
  next
    fix i j t assume "j \<in> elts \<kappa>" "i \<in> elts j" "t \<in> colouring_level E j"
    then have "proper_colouring E (elts i) (app t)" using \<open>Ord \<kappa>\<close>
      by (blast intro: proper_colouring_restrict colouring_levelD Ord_trans Ord_in_Ord)
    then show "VLambda i (app t) \<in> colouring_level E i"
      unfolding colouring_level_def by blast
  qed
  then obtain f where restrict: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow>
      \<exists>t\<in>colouring_level E i. \<forall>x\<in>elts i. f x = app t x"
    by (rule tree_property_restrictions[OF _ \<open>tree_property \<kappa>\<close> \<open>Limit \<kappa>\<close>]) blast
  have "proper_colouring E (elts i) f" if "i \<in> elts \<kappa>" for i
    using restrict[OF that] colouring_levelD[where E=E and i=i]
    unfolding proper_colouring_def image_subset_iff by metis
  then show ?thesis using two_below_limit[OF \<open>Limit \<kappa>\<close>]
    unfolding proper_colouring_def by (intro exI[of _ f]) blast
qed

end
