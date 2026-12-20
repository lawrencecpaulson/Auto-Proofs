section \<open>Trees of ordinal height\<close>

theory Cardinal_Trees
  imports Large_Cardinals
begin

text \<open>A node is given by its level and a label at that level. The map
  @{term p} returns its unique ancestor at a specified earlier level.
  Composition of ancestor maps is the tree axiom. A cofinal branch is
  equivalently a coherent choice of one node at every level.\<close>

locale cardinal_tree =
  fixes \<kappa> :: V and T :: "V \<Rightarrow> V set" and p :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V"
  assumes ordinal: "Ord \<kappa>"
    and inhabited: "i \<in> elts \<kappa> \<Longrightarrow> T i \<noteq> {}"
    and width: "i \<in> elts \<kappa> \<Longrightarrow> T i \<prec> elts \<kappa>"
    and ancestor: "j \<in> elts \<kappa> \<Longrightarrow> i \<in> elts j \<Longrightarrow> x \<in> T j \<Longrightarrow> p i j x \<in> T i"
    and compose: "k \<in> elts \<kappa> \<Longrightarrow> j \<in> elts k \<Longrightarrow> i \<in> elts j \<Longrightarrow> x \<in> T k \<Longrightarrow>
                   p i j (p j k x) = p i k x"

definition tree_branch where
  "tree_branch \<kappa> T p b \<longleftrightarrow> (\<forall>i\<in>elts \<kappa>. b i \<in> T i) \<and>
     (\<forall>j\<in>elts \<kappa>. \<forall>i\<in>elts j. p i j (b j) = b i)"

definition aronszajn_tree where
  "aronszajn_tree \<kappa> T p \<longleftrightarrow> cardinal_tree \<kappa> T p \<and> \<not> (\<exists>b. tree_branch \<kappa> T p b)"

definition tree_property where
  "tree_property \<kappa> \<longleftrightarrow> (\<forall>T p. cardinal_tree \<kappa> T p \<longrightarrow> (\<exists>b. tree_branch \<kappa> T p b))"

lemma tree_property_iff_no_aronszajn:
  "tree_property \<kappa> \<longleftrightarrow> \<not> (\<exists>T p. aronszajn_tree \<kappa> T p)"
  unfolding tree_property_def aronszajn_tree_def by blast

text \<open>We use the tree characterisation of weak compactness
  at an inaccessible cardinal.\<close>

definition weakly_compact_cardinal where
  "weakly_compact_cardinal \<kappa> \<longleftrightarrow> strongly_inaccessible \<kappa> \<and> tree_property \<kappa>"

subsection \<open>Trees of partial functions\<close>

definition ancestor_restriction :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "ancestor_restriction i j t = VLambda i (app t)"

lemma VLambda_cong_on:
  "(\<And>x. x \<in> elts i \<Longrightarrow> f x = g x) \<Longrightarrow> VLambda i f = VLambda i g"
  by (simp add: VLambda_def cong: image_cong)

lemma restriction_tree:
  assumes "Ord \<kappa>" "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> T i \<noteq> {}" "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> T i \<prec> elts \<kappa>"
    "\<And>i j t. j \<in> elts \<kappa> \<Longrightarrow> i \<in> elts j \<Longrightarrow> t \<in> T j \<Longrightarrow> VLambda i (app t) \<in> T i"
  shows "cardinal_tree \<kappa> T ancestor_restriction"
proof
  show "ancestor_restriction i j (ancestor_restriction j k x)
        = ancestor_restriction i k x"
    if "k \<in> elts \<kappa>" "j \<in> elts k" "i \<in> elts j" "x \<in> T k" for i j k x
    unfolding ancestor_restriction_def
    using Ord_trans Ord_in_Ord \<open>Ord \<kappa>\<close> that by (intro VLambda_cong_on) (metis beta)
qed (simp_all add: assms ancestor_restriction_def)

lemma branch_union:
  assumes "Limit \<kappa>" "tree_branch \<kappa> T ancestor_restriction b"
  obtains f where "\<And>i x. i \<in> elts \<kappa> \<Longrightarrow> x \<in> elts i \<Longrightarrow> f x = app (b i) x"
proof (rule that[of "\<lambda>x. app (b (succ x)) x"])
  fix i x assume "i \<in> elts \<kappa>" "x \<in> elts i"
  show "app (b (succ x)) x = app (b i) x"
  proof (cases "succ x = i")
    case False
    have "Ord i" using \<open>Limit \<kappa>\<close> \<open>i \<in> elts \<kappa>\<close> by (blast intro: Ord_in_Ord Limit_is_Ord)
    with False \<open>x \<in> elts i\<close> have "succ x \<in> elts i"
      by (metis Ord_in_Ord Ord_linear Ord_succ elts_succ insert_iff mem_not_sym)
    with assms \<open>i \<in> elts \<kappa>\<close> have "VLambda (succ x) (app (b i)) = b (succ x)"
      by (simp add: tree_branch_def ancestor_restriction_def)
    then show ?thesis by (metis beta elts_succ insertI1)
  qed simp
qed

lemma tree_property_restrictions:
  assumes "cardinal_tree \<kappa> T ancestor_restriction" "tree_property \<kappa>" "Limit \<kappa>"
  obtains f where "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> \<exists>t\<in>T i. \<forall>x\<in>elts i. f x = app t x"
proof -
  obtain b where branch: "tree_branch \<kappa> T ancestor_restriction b"
    using assms unfolding tree_property_def by blast
  obtain f where "\<And>i x. i \<in> elts \<kappa> \<Longrightarrow> x \<in> elts i \<Longrightarrow> f x = app (b i) x"
    by (rule branch_union[OF \<open>Limit \<kappa>\<close> branch]) blast
  with branch show thesis unfolding tree_branch_def by (intro that[of f]) blast
qed

end
