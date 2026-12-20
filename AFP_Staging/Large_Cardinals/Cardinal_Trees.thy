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

lemma (in cardinal_tree) choose_nodes:
  obtains a where "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> a i \<in> T i"
proof (rule that[of "\<lambda>i. SOME x. x \<in> T i"])
  show "(SOME x. x \<in> T i) \<in> T i" if "i \<in> elts \<kappa>" for i
    using inhabited[OF that] by (metis someI_ex equals0I)
qed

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

text \<open>We use the tree characterisation of weak compactness at an inaccessible cardinal.\<close>

definition weakly_compact_cardinal where
  "weakly_compact_cardinal \<kappa> \<longleftrightarrow> strongly_inaccessible \<kappa> \<and> tree_property \<kappa>"

subsection \<open>Trees of partial functions\<close>

definition ancestor_restriction :: "V \<Rightarrow> V \<Rightarrow> V \<Rightarrow> V" where
  "ancestor_restriction i j t = VLambda i (app t)"

lemma VLambda_cong_on:
  "(\<And>x. x \<in> elts i \<Longrightarrow> f x = g x) \<Longrightarrow> VLambda i f = VLambda i g"
  by (simp add: VLambda_def cong: image_cong)

lemma restriction_tree:
  assumes "Ord \<kappa>" "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> T i \<noteq> {}"
    "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> T i \<prec> elts \<kappa>"
    "\<And>i j t. j \<in> elts \<kappa> \<Longrightarrow> i \<in> elts j \<Longrightarrow> t \<in> T j \<Longrightarrow> VLambda i (app t) \<in> T i"
  shows "cardinal_tree \<kappa> T ancestor_restriction"
proof
  show "ancestor_restriction i j (ancestor_restriction j k x) = ancestor_restriction i k x"
    if "k \<in> elts \<kappa>" "j \<in> elts k" "i \<in> elts j" "x \<in> T k" for i j k x
    unfolding ancestor_restriction_def
    using Ord_trans Ord_in_Ord \<open>Ord \<kappa>\<close> that by (intro VLambda_cong_on) (metis beta)
qed (simp_all add: assms ancestor_restriction_def)

lemma branch_union:
  assumes "Limit \<kappa>" and branch: "tree_branch \<kappa> T ancestor_restriction b"
  obtains f where "\<And>i x. i \<in> elts \<kappa> \<Longrightarrow> x \<in> elts i \<Longrightarrow> f x = app (b i) x"
proof -
  let ?f = "\<lambda>x. app (b (succ x)) x"
  have "?f x = app (b i) x" if "i \<in> elts \<kappa>" "x \<in> elts i" for i x
  proof (cases "succ x = i")
    case False
    have "Ord i" using \<open>Limit \<kappa>\<close> that by (blast intro: Ord_in_Ord Limit_is_Ord)
    then have "Ord x" using \<open>x \<in> elts i\<close> by (rule Ord_in_Ord)
    have "succ x \<le> i" using \<open>Ord x\<close> \<open>Ord i\<close> \<open>x \<in> elts i\<close> by (simp add: succ_le_iff Ord_mem_iff_lt)
    with False have "succ x < i" by simp
    then have "succ x \<in> elts i" using \<open>Ord x\<close> \<open>Ord i\<close> by (simp add: Ord_mem_iff_lt Ord_succ)
    with branch \<open>i \<in> elts \<kappa>\<close> have "VLambda (succ x) (app (b i)) = b (succ x)"
      by (simp add: tree_branch_def ancestor_restriction_def)
    then show ?thesis by (metis beta elts_succ insertI1)
  qed simp
  then show thesis by (rule that)
qed

end
