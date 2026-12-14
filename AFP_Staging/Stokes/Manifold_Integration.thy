theory Manifold_Integration
  imports
    "Smooth_Manifolds.Partition_Of_Unity"
    Oriented_Integration
begin

definition chart_overlap ::
    "('a::topological_space, 'e::euclidean_space) chart \<Rightarrow> ('a, 'e) chart \<Rightarrow> 'e set"
  where "chart_overlap c d \<equiv> c ` (domain c \<inter> domain d)"

definition chart_transition ::
    "('a::topological_space, 'e::euclidean_space) chart \<Rightarrow> ('a, 'e) chart \<Rightarrow> 'e \<Rightarrow> 'e"
  where "chart_transition c d \<equiv> d \<circ> inv_chart c"

lemma chart_overlap_open:
  "open (chart_overlap c d)"
  unfolding chart_overlap_def
  by (rule open_chart_image) auto

lemma chart_transition_image:
  "chart_transition c d ` chart_overlap c d = chart_overlap d c"
  by (auto simp: chart_transition_def chart_overlap_def image_iff)

lemma chart_transition_inj:
  "inj_on (chart_transition c d) (chart_overlap c d)"
proof (rule inj_onI)
  fix x y
  assume x: "x \<in> chart_overlap c d"
    and y: "y \<in> chart_overlap c d"
    and eq: "chart_transition c d x = chart_transition c d y"
  obtain u where u: "u \<in> domain c" "u \<in> domain d" "x = c u"
    using x by (auto simp: chart_overlap_def)
  obtain v where v: "v \<in> domain c" "v \<in> domain d" "y = c v"
    using y by (auto simp: chart_overlap_def)
  have "d u = d v"
    using eq u v
    by (simp add: chart_transition_def)
  then have "u = v"
    using inj_on_apply_chart[of d] u v
    by (auto simp: inj_on_def)
  then show "x = y" using u v by simp
qed

theorem chart_overlap_integral:
  fixes c d :: "('a::topological_space, 'e::euclidean_space) chart"
    and \<alpha> \<beta> :: "'e \<Rightarrow> real"
  assumes differentiable: "\<And>x. x \<in> chart_overlap c d \<Longrightarrow>
      chart_transition c d differentiable (at x)"
    and positive: "\<And>x. x \<in> chart_overlap c d \<Longrightarrow>
        0 < eucl.det (frechet_derivative (chart_transition c d) (at x))"
    and integrable: "\<beta> absolutely_integrable_on chart_overlap d c"
    and compatible: "\<And>x. x \<in> chart_overlap c d \<Longrightarrow> \<alpha> x =
        pull_top (chart_transition c d) \<beta> x"
  shows "integral (chart_overlap c d) \<alpha> = integral (chart_overlap d c) \<beta>"
proof -
  have measurable: "chart_overlap c d \<in> sets lebesgue"
    using chart_overlap_open[of c d]
    by (metis borel_open sets_lborel sets_completionI_sets)
  have integrable': "\<beta> absolutely_integrable_on
      (chart_transition c d ` chart_overlap c d)"
    using integrable by (simp add: chart_transition_image)
  have "integral (chart_overlap c d) \<alpha> =
      integral (chart_transition c d ` chart_overlap c d) \<beta>"
    by (rule oriented_chart_overlap_integral[OF measurable differentiable
        chart_transition_inj positive integrable' compatible])
  then show ?thesis
    by (simp add: chart_transition_image)
qed

context c_manifold
begin

lemma diff_fun_chart_continuous:
  assumes "c \<in> atlas"
    and "diff_fun k charts \<rho>"
  shows "continuous_on (codomain c) (\<rho> \<circ> inv_chart c)"
proof (cases "domain c = {}")
  case True
  then show ?thesis
    by (metis continuous_on_topological empty_iff inv_chart_in_domain)
next
  case False
  then obtain p where "p \<in> domain c" by auto
  then have "k-smooth_on (codomain c) (\<rho> \<circ> inv_chart c)"
    using assms diff_fun.diff_fun_between_chartsD by blast
  then show ?thesis
    by (rule smooth_on_imp_continuous_on)
qed

lemma chart_transition_differentiable:
  assumes "c \<in> atlas" and "d \<in> atlas"
    and "k \<noteq> 0"
    and x: "x \<in> chart_overlap c d"
  shows "chart_transition c d differentiable (at x)"
proof -
  have smooth: "k-smooth_on (chart_overlap c d) (chart_transition c d)"
    unfolding chart_overlap_def chart_transition_def
    by (rule smooth_compat_D1[OF atlas_is_atlas[OF \<open>c \<in> atlas\<close> \<open>d \<in> atlas\<close>]])
  have "chart_transition c d differentiable_on chart_overlap c d"
    by (rule smooth_on_imp_differentiable_on[OF smooth \<open>k \<noteq> 0\<close>])
  with x have d_within: "chart_transition c d differentiable (at x within chart_overlap c d)"
    by (auto simp: differentiable_on_def)
  have at_eq: "at x within chart_overlap c d = at x"
    by (rule at_within_open[OF x chart_overlap_open])
  show ?thesis
    using d_within by (simp only: at_eq)
qed

lemma finite_partition_on_compact:
  fixes K :: "'a set"
  assumes lf: "locally_finite_on carrier I (\<lambda>i. csupport_on carrier (\<phi> i))"
    and unity: "\<And>x. x \<in> carrier \<Longrightarrow> (\<Sum>i\<in>{i\<in>I. \<phi> i x \<noteq> 0}. \<phi> i x) = 1"
    and "compact K"
    and Kcarrier: "K \<subseteq> carrier"
  obtains F where "finite F" "F \<subseteq> I"
    "\<And>x. x \<in> K \<Longrightarrow> (\<Sum>i\<in>F. \<phi> i x) = 1"
proof -
  let ?F = "{i\<in>I. csupport_on carrier (\<phi> i) \<inter> K \<noteq> {}}"
  have "finite ?F"
    by (rule locally_finite_compactD[OF lf \<open>compact K\<close> Kcarrier])
  have "?F \<subseteq> I" by auto
  have support_subset: "{i\<in>I. \<phi> i x \<noteq> 0} \<subseteq> ?F" if "x \<in> K" for x
  proof
    fix i
    assume i: "i \<in> {i\<in>I. \<phi> i x \<noteq> 0}"
    have "x \<in> carrier" using Kcarrier that by auto
    with i have "x \<in> support_on carrier (\<phi> i)"
      by (auto simp: support_on_def)
    then have "x \<in> csupport_on carrier (\<phi> i)"
      unfolding csupport_on_def
      using closure_subset by blast
    with i that show "i \<in> ?F" by auto
  qed
  have "(\<Sum>i\<in>?F. \<phi> i x) = 1" if "x \<in> K" for x
  proof -
    let ?A = "{i\<in>I. \<phi> i x \<noteq> 0}"
    have "(\<Sum>i\<in>?A. \<phi> i x) = (\<Sum>i\<in>?F. \<phi> i x)"
      by (rule sum.mono_neutral_cong_left[OF \<open>finite ?F\<close> support_subset[OF that]]) auto
    then show ?thesis using unity Kcarrier that by auto
  qed
  with \<open>finite ?F\<close> \<open>?F \<subseteq> I\<close> show ?thesis
    by (rule that)
qed

lemma compact_partition_of_unityE:
  fixes X :: "'i \<Rightarrow> 'a set"
  assumes cover: "carrier \<subseteq> (\<Union>i\<in>I. X i)"
    and openX: "\<And>i. i \<in> I \<Longrightarrow> open (X i)"
    and "compact K"
    and "K \<subseteq> carrier"
  shows "\<exists>(\<phi>::'i \<Rightarrow> 'a \<Rightarrow> real) (F::'i set). finite F \<and> F \<subseteq> I \<and>
    (\<forall>x\<in>K. (\<Sum>i\<in>F. \<phi> i x) = 1) \<and> (\<forall>i\<in>F. diff_fun k charts (\<phi> i)) \<and>
    (\<forall>i\<in>F. csupport_on carrier (\<phi> i) \<inter> carrier \<subseteq> X i)"
proof -
  show ?thesis
  proof (rule partitions_of_unityE[OF cover openX])
    fix \<phi> :: "'i \<Rightarrow> 'a \<Rightarrow> real"
    assume diff: "\<And>i. i \<in> I \<Longrightarrow> diff_fun k charts (\<phi> i)"
      and unity: "\<And>x. x \<in> carrier \<Longrightarrow> (\<Sum>i\<in>{i\<in>I. \<phi> i x \<noteq> 0}. \<phi> i x) = 1"
      and support: "\<And>i. i \<in> I \<Longrightarrow> csupport_on carrier (\<phi> i) \<inter> carrier \<subseteq> X i"
      and lf: "locally_finite_on carrier I (\<lambda>i. csupport_on carrier (\<phi> i))"
    show ?thesis
    proof (rule finite_partition_on_compact[OF lf unity \<open>compact K\<close> \<open>K \<subseteq> carrier\<close>])
      fix F
      assume "finite F" and "F \<subseteq> I"
        and sum: "\<And>x. x \<in> K \<Longrightarrow> (\<Sum>i\<in>F. \<phi> i x) = 1"
      show ?thesis
        using \<open>finite F\<close> \<open>F \<subseteq> I\<close> sum diff support by (metis subset_iff[of F I])
    qed
  qed
qed

end

theorem oriented_atlas_overlap_integral:
  fixes charts :: "('a::{second_countable_topology,t2_space},
      'e::euclidean_space) chart set"
    and c d :: "('a, 'e) chart"
    and \<alpha> \<beta> :: "'e \<Rightarrow> real"
  assumes manifold: "c_manifold charts k"
    and c: "c \<in> c_manifold.atlas charts k"
    and d: "d \<in> c_manifold.atlas charts k"
    and "k \<noteq> 0"
    and positive: "\<And>x. x \<in> chart_overlap c d \<Longrightarrow>
        0 < eucl.det (frechet_derivative (chart_transition c d) (at x))"
    and integrable: "\<beta> absolutely_integrable_on chart_overlap d c"
    and compatible: "\<And>x. x \<in> chart_overlap c d \<Longrightarrow> \<alpha> x =
        pull_top (chart_transition c d) \<beta> x"
  shows "integral (chart_overlap c d) \<alpha> = integral (chart_overlap d c) \<beta>"
proof -
  interpret M: c_manifold charts k
    by (rule manifold)
  show ?thesis
    by (rule chart_overlap_integral)
       (use M.chart_transition_differentiable[OF c d \<open>k \<noteq> 0\<close>]
         positive integrable compatible in auto)
qed

locale oriented_c_manifold =
  c_manifold charts k
  for charts :: "('a::{second_countable_topology,t2_space},
      'e::euclidean_space) chart set" and k +
  fixes oriented_charts :: "('a, 'e) chart set"
  assumes oriented_subset: "oriented_charts \<subseteq> atlas"
    and oriented_cover: "carrier \<subseteq> (\<Union>c\<in>oriented_charts. domain c)"
    and positive_overlap: "\<And>c d x. c \<in> oriented_charts \<Longrightarrow>
      d \<in> oriented_charts \<Longrightarrow> x \<in> chart_overlap c d \<Longrightarrow>
      0 < eucl.det (frechet_derivative (chart_transition c d) (at x))"
    and smooth_rank: "k \<noteq> 0"
begin

definition top_coeff_compatible :: "(('a, 'e) chart \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow> bool"
  where "top_coeff_compatible \<alpha> \<equiv> (\<forall>c\<in>oriented_charts. \<forall>d\<in>oriented_charts.
      \<forall>x\<in>chart_overlap c d. \<alpha> c x = pull_top (chart_transition c d) (\<alpha> d) x)"

definition top_form_support :: "(('a, 'e) chart \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow> 'a set"
  where "top_form_support \<alpha> \<equiv>
    {p\<in>carrier. \<exists>c\<in>oriented_charts. p \<in> domain c \<and> \<alpha> c (c p) \<noteq> 0}"

definition weight_top_coeff ::
    "('a \<Rightarrow> real) \<Rightarrow> (('a, 'e) chart \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow> ('a, 'e) chart \<Rightarrow> 'e \<Rightarrow> real"
  where "weight_top_coeff \<rho> \<alpha> c x \<equiv> \<rho> (inv_chart c x) * \<alpha> c x"

lemma weight_top_coeff_compatible:
  assumes "top_coeff_compatible \<alpha>"
  shows "top_coeff_compatible (weight_top_coeff \<rho> \<alpha>)"
proof (unfold top_coeff_compatible_def, intro ballI)
  fix c d x
  assume c: "c \<in> oriented_charts"
    and d: "d \<in> oriented_charts"
    and x: "x \<in> chart_overlap c d"
  obtain p where p: "p \<in> domain c" "p \<in> domain d"
    "x = c p"
    using x by (auto simp: chart_overlap_def)
  have "\<alpha> c x = pull_top (chart_transition c d) (\<alpha> d) x"
    using assms c d x
    by (auto simp: top_coeff_compatible_def)
  with p show "weight_top_coeff \<rho> \<alpha> c x =
      pull_top (chart_transition c d) (weight_top_coeff \<rho> \<alpha> d) x"
    by (simp add: weight_top_coeff_def pull_top_def chart_transition_def algebra_simps)
qed

lemma weight_top_coeff_continuous:
  assumes diff: "diff_fun k charts \<rho>"
    and coeff_cont: "\<And>c. c \<in> oriented_charts \<Longrightarrow> continuous_on (codomain c) (\<alpha> c)"
    and c: "c \<in> oriented_charts"
  shows "continuous_on (codomain c) (weight_top_coeff \<rho> \<alpha> c)"
proof -
  have "continuous_on (codomain c) (\<rho> \<circ> inv_chart c)"
    by (rule diff_fun_chart_continuous[OF subsetD[OF oriented_subset c] diff])
  with coeff_cont[OF c] show ?thesis
    using continuous_on_mult' weight_top_coeff_def by fastforce
qed

lemma top_form_support_weight:
  assumes "top_coeff_compatible \<alpha>"
  shows "top_form_support (weight_top_coeff \<rho> \<alpha>)
     \<subseteq> top_form_support \<alpha> \<inter> csupport_on carrier \<rho>" (is "?lhs \<subseteq> ?rhs")
proof
  fix p
  assume "p \<in> ?lhs"
  then obtain c where c: "c \<in> oriented_charts"
    "p \<in> domain c"
    "weight_top_coeff \<rho> \<alpha> c (c p) \<noteq> 0"
    by (auto simp: top_form_support_def)
  have coeff: "\<rho> p * \<alpha> c (c p) \<noteq> 0"
    using c by (simp add: weight_top_coeff_def)
  with \<open>p \<in> ?lhs\<close> c have "p \<in> top_form_support \<alpha>"
    by (auto simp: top_form_support_def)
  moreover have "p \<in> csupport_on carrier \<rho>"
    using \<open>p \<in> ?lhs\<close> coeff
    by (auto simp: top_form_support_def csupport_on_def support_on_def)
  ultimately show "p \<in> ?rhs"
    by auto
qed

lemma top_form_support_chart:
  assumes compatible: "top_coeff_compatible \<alpha>"
    and c: "c \<in> oriented_charts"
    and p: "p \<in> domain c"
  shows "p \<in> top_form_support \<alpha> \<longleftrightarrow> \<alpha> c (c p) \<noteq> 0"
proof
  assume "p \<in> top_form_support \<alpha>"
  then obtain d where d: "d \<in> oriented_charts"
    "p \<in> domain d" "\<alpha> d (d p) \<noteq> 0"
    by (auto simp: top_form_support_def)
  have overlap: "c p \<in> chart_overlap c d"
    using p d by (auto simp: chart_overlap_def)
  with compatible c d p have coeff: "\<alpha> c (c p) =
      eucl.det (frechet_derivative (chart_transition c d) (at (c p))) *
      \<alpha> d (d p)"
    by (auto simp: top_coeff_compatible_def pull_top_def chart_transition_def)
  have "0 < eucl.det (frechet_derivative (chart_transition c d) (at (c p)))"
    by (rule positive_overlap[OF c \<open>d \<in> oriented_charts\<close> overlap])
  with coeff d show "\<alpha> c (c p) \<noteq> 0"
    by simp
next
  assume nonzero: "\<alpha> c (c p) \<noteq> 0"
  have "p \<in> carrier"
    using c p oriented_subset by auto
  with c p nonzero show "p \<in> top_form_support \<alpha>"
    by (auto simp: top_form_support_def)
qed

lemma chart_weight_absolutely_integrable:
  assumes c: "c \<in> oriented_charts"
    and compatible: "top_coeff_compatible \<alpha>"
    and "compact K"
    and "K \<subseteq> carrier"
    and support: "top_form_support \<alpha> \<subseteq> K"
    and coeff_cont: "continuous_on (codomain c) (\<alpha> c)"
    and diff: "diff_fun k charts \<rho>"
    and \<rho>_loc: "K \<inter> csupport_on carrier \<rho> \<subseteq> domain c"
  shows "weight_top_coeff \<rho> \<alpha> c absolutely_integrable_on codomain c"
proof -
  let ?C = "K \<inter> csupport_on carrier \<rho>"
  have "compact ?C"
    by (rule compact_Int_closed[OF \<open>compact K\<close>]) simp
  have continuous_c: "continuous_on ?C c"
    using continuous_on_domain continuous_on_subset \<rho>_loc by blast
  have compact_image: "compact (c ` ?C)"
    by (rule compact_continuous_image[OF continuous_c \<open>compact ?C\<close>])
  have subset_image: "c ` ?C \<subseteq> codomain c"
    using \<rho>_loc by auto
  have "continuous_on (codomain c) (\<rho> \<circ> inv_chart c)"
    by (rule diff_fun_chart_continuous[OF subsetD[OF oriented_subset c] diff])
  with coeff_cont have cont_weight: "continuous_on (codomain c) (weight_top_coeff \<rho> \<alpha> c)"
    by (auto simp: weight_top_coeff_def o_def intro!: continuous_intros)
  have cont_image: "continuous_on (c ` ?C) (weight_top_coeff \<rho> \<alpha> c)"
    by (rule continuous_on_subset[OF cont_weight subset_image])
  have "weight_top_coeff \<rho> \<alpha> c x = 0"
    if "x \<in> codomain c" "x \<notin> c ` ?C" for x
  proof -
    let ?p = "inv_chart c x"
    have "?p \<in> domain c" and "c ?p = x"
      using that by auto
    have "?p \<in> carrier"
      using c \<open>?p \<in> domain c\<close> oriented_subset by auto
    have "?p \<notin> ?C"
      using \<open>c ?p = x\<close> \<open>x \<notin> c ` ?C\<close> by (metis imageI)
    show ?thesis
    proof (cases "?p \<in> K")
      case False
      then show ?thesis
        using support top_form_support_chart[OF compatible c \<open>?p \<in> domain c\<close>] \<open>c ?p = x\<close>
        by (auto simp: weight_top_coeff_def)
    next
      case True
      then show ?thesis
      using \<open>?p \<in> carrier\<close> \<open>?p \<notin> ?C\<close> not_in_csupportD weight_top_coeff_def by auto
    qed
  qed
  with compact_image cont_image subset_image show ?thesis
    by (rule absolutely_integrable_compact_support)
qed

lemma compatible_overlap_integral:
  assumes c: "c \<in> oriented_charts"
    and d: "d \<in> oriented_charts"
    and compatible: "top_coeff_compatible \<alpha>"
    and integrable: "\<alpha> d absolutely_integrable_on chart_overlap d c"
  shows "integral (chart_overlap c d) (\<alpha> c) = integral (chart_overlap d c) (\<alpha> d)"
  by (rule oriented_atlas_overlap_integral[OF c_manifold_axioms
        subsetD[OF oriented_subset c] subsetD[OF oriented_subset d]
        smooth_rank])
     (use positive_overlap[OF c d]
       integrable compatible c d in
       \<open>auto simp: top_coeff_compatible_def\<close>)

lemma weighted_overlap_integral:
  assumes c: "c \<in> oriented_charts"
    and d: "d \<in> oriented_charts"
    and compatible: "top_coeff_compatible \<alpha>"
    and integrable: "weight_top_coeff \<rho> \<alpha> d absolutely_integrable_on chart_overlap d c"
  shows "integral (chart_overlap c d) (weight_top_coeff \<rho> \<alpha> c) =
    integral (chart_overlap d c) (weight_top_coeff \<rho> \<alpha> d)"
  by (rule compatible_overlap_integral[OF c d weight_top_coeff_compatible[OF compatible]
      integrable])

lemma chart_integral_localized:
  assumes c: "c \<in> oriented_charts"
    and localized: "\<And>p. p \<in> carrier \<Longrightarrow> \<rho> p \<noteq> 0 \<Longrightarrow> p \<in> domain c \<inter> domain d"
  shows "integral (codomain c) (weight_top_coeff \<rho> \<alpha> c) =
    integral (chart_overlap c d) (weight_top_coeff \<rho> \<alpha> c)" (is "?lhs = ?rhs")
proof -
  have zero: "weight_top_coeff \<rho> \<alpha> c x = 0"
    if "x \<in> codomain c" "x \<notin> chart_overlap c d" for x
  proof -
    let ?p = "inv_chart c x"
    have "?p \<in> domain c" and "c ?p = x"
      using that by auto
    have "?p \<in> carrier"
      using c \<open>?p \<in> domain c\<close> oriented_subset
      by (auto intro: in_carrier_atlasI)
    have "?p \<notin> domain d"
      using \<open>c ?p = x\<close> \<open>?p \<in> domain c\<close> \<open>x \<notin> chart_overlap c d\<close>
      by (metis IntI chart_overlap_def image_eqI)
    then have "\<rho> ?p = 0"
      using localized[OF \<open>?p \<in> carrier\<close>] by auto
    then show ?thesis
      by (simp add: weight_top_coeff_def)
  qed
  have subset: "chart_overlap c d \<subseteq> codomain c"
    by (auto simp: chart_overlap_def)
  have "?lhs = integral (codomain c)
      (\<lambda>x. if x \<in> chart_overlap c d then weight_top_coeff \<rho> \<alpha> c x else 0)"
    by (rule integral_cong) (use zero in auto)
  also have "\<dots> = ?rhs"
    using subset by (simp add: integral_restrict_Int inf.absorb1)
  finally show ?thesis .
qed

lemma localized_chart_integral_eq:
  assumes c: "c \<in> oriented_charts"
    and d: "d \<in> oriented_charts"
    and compatible: "top_coeff_compatible \<alpha>"
    and localized: "\<And>p. p \<in> carrier \<Longrightarrow> \<rho> p \<noteq> 0 \<Longrightarrow> p \<in> domain c \<inter> domain d"
    and integrable: "weight_top_coeff \<rho> \<alpha> d absolutely_integrable_on chart_overlap d c"
  shows "integral (codomain c) (weight_top_coeff \<rho> \<alpha> c) =
    integral (codomain d) (weight_top_coeff \<rho> \<alpha> d)" (is "?lhs = ?rhs")
proof -
  have "?lhs = integral (chart_overlap c d) (weight_top_coeff \<rho> \<alpha> c)"
    by (rule chart_integral_localized[OF c localized])
  also have "\<dots> = integral (chart_overlap d c) (weight_top_coeff \<rho> \<alpha> d)"
    by (rule weighted_overlap_integral[OF c d compatible integrable])
  also have "\<dots> = ?rhs"
    using localized chart_integral_localized[OF d] by (metis Int_iff)
  finally show ?thesis .
qed

lemma chart_integral_localized_form:
  assumes c: "c \<in> oriented_charts"
    and compatible: "top_coeff_compatible \<alpha>"
    and localized: "\<And>p. p \<in> top_form_support \<alpha> \<Longrightarrow> \<rho> p \<noteq> 0 \<Longrightarrow> p \<in> domain d"
  shows "integral (codomain c) (weight_top_coeff \<rho> \<alpha> c) =
    integral (chart_overlap c d) (weight_top_coeff \<rho> \<alpha> c)"
proof -
  have zero: "weight_top_coeff \<rho> \<alpha> c x = 0"
    if "x \<in> codomain c" "x \<notin> chart_overlap c d" for x
  proof -
    have "inv_chart c x \<notin> domain d"
      using chart_overlap_def image_domain_eq that by fastforce
    then show ?thesis
      using localized top_form_support_chart[OF compatible c] that
      by (force simp: weight_top_coeff_def)
  qed
  have subset: "chart_overlap c d \<subseteq> codomain c"
    by (auto simp: chart_overlap_def)
  have "integral (codomain c) (weight_top_coeff \<rho> \<alpha> c) =
    integral (codomain c) (\<lambda>x. if x \<in> chart_overlap c d then
        weight_top_coeff \<rho> \<alpha> c x else 0)"
    by (rule integral_cong) (use zero in auto)
  also have "\<dots> = integral (chart_overlap c d) (weight_top_coeff \<rho> \<alpha> c)"
    using subset by (simp add: integral_restrict_Int inf.absorb1)
  finally show ?thesis .
qed

lemma localized_chart_integral_eq_form:
  assumes c: "c \<in> oriented_charts"
    and d: "d \<in> oriented_charts"
    and compatible: "top_coeff_compatible \<alpha>"
    and localized: "\<And>p. p \<in> top_form_support \<alpha> \<Longrightarrow> \<rho> p \<noteq> 0 \<Longrightarrow> p \<in> domain c \<inter> domain d"
    and integrable: "weight_top_coeff \<rho> \<alpha> d absolutely_integrable_on chart_overlap d c"
  shows "integral (codomain c) (weight_top_coeff \<rho> \<alpha> c) =
    integral (codomain d) (weight_top_coeff \<rho> \<alpha> d)" (is "?lhs = ?rhs")
proof -
  have "?lhs = integral (chart_overlap c d) (weight_top_coeff \<rho> \<alpha> c)"
    using localized
    using c chart_integral_localized_form compatible by auto
  also have "\<dots> = integral (chart_overlap d c) (weight_top_coeff \<rho> \<alpha> d)"
    by (rule weighted_overlap_integral[OF c d compatible integrable])
  also have "\<dots> = ?rhs"
    using chart_integral_localized_form compatible d localized by (metis Int_iff)
  finally show ?thesis .
qed

lemma weight_top_coeff_partition:
  assumes c: "c \<in> oriented_charts"
    and "x \<in> codomain c"
    and compatible: "top_coeff_compatible \<alpha>"
    and unity: "\<And>p. p \<in> top_form_support \<alpha> \<Longrightarrow> (\<Sum>j\<in>J. \<psi> j p) = 1"
  shows "weight_top_coeff \<rho> \<alpha> c x = (\<Sum>j\<in>J. weight_top_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> c x)"
proof (cases "\<alpha> c x = 0")
  case False
  have "inv_chart c x \<in> top_form_support \<alpha>"
    using top_form_support_chart[OF compatible c] \<open>x \<in> codomain c\<close> False by simp
  with unity show ?thesis
    by (simp add: weight_top_coeff_def
        sum_distrib_left[symmetric] sum_distrib_right[symmetric] algebra_simps)
qed (simp add: weight_top_coeff_def)

lemma chart_integral_partition:
  assumes c: "c \<in> oriented_charts"
    and "finite J"
    and compatible: "top_coeff_compatible \<alpha>"
    and unity: "\<And>p. p \<in> top_form_support \<alpha> \<Longrightarrow> (\<Sum>j\<in>J. \<psi> j p) = 1"
    and integrable: "\<And>j. j \<in> J \<Longrightarrow>
        weight_top_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> c integrable_on codomain c"
  shows "integral (codomain c) (weight_top_coeff \<rho> \<alpha> c) =
    (\<Sum>j\<in>J. integral (codomain c) (weight_top_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> c))"
proof -
  have "integral (codomain c) (weight_top_coeff \<rho> \<alpha> c) =
    integral (codomain c) (\<lambda>x. \<Sum>j\<in>J. weight_top_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> c x)"
    by (rule integral_cong)
       (use weight_top_coeff_partition[OF c _ compatible unity] in auto)
  also have "\<dots> = (\<Sum>j\<in>J. integral (codomain c) (weight_top_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> c))"
    by (rule integral_sum[OF \<open>finite J\<close> integrable])
  finally show ?thesis .
qed

definition chart_partition_integral ::
    "(('a, 'e) chart \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow>
      (('a, 'e) chart \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('a, 'e) chart set \<Rightarrow> real"
  where "chart_partition_integral \<alpha> \<phi> F \<equiv>
    (\<Sum>c\<in>F. integral (codomain c) (weight_top_coeff (\<phi> c) \<alpha> c))"

theorem chart_partition_integral_independent:
  assumes compatible: "top_coeff_compatible \<alpha>"
    and "finite F" and "finite G"
    and F: "F \<subseteq> oriented_charts"
    and G: "G \<subseteq> oriented_charts"
    and unityF: "\<And>p. p \<in> top_form_support \<alpha> \<Longrightarrow> (\<Sum>c\<in>F. \<phi> c p) = 1"
    and unityG: "\<And>p. p \<in> top_form_support \<alpha> \<Longrightarrow> (\<Sum>d\<in>G. \<psi> d p) = 1"
    and supportF: "\<And>c p. c \<in> F \<Longrightarrow> p \<in> carrier \<Longrightarrow> \<phi> c p \<noteq> 0 \<Longrightarrow> p \<in> domain c"
    and supportG: "\<And>d p. d \<in> G \<Longrightarrow> p \<in> carrier \<Longrightarrow> \<psi> d p \<noteq> 0 \<Longrightarrow> p \<in> domain d"
    and integrableF: "\<And>c d. c \<in> F \<Longrightarrow> d \<in> G \<Longrightarrow>
      weight_top_coeff (\<lambda>p. \<phi> c p * \<psi> d p) \<alpha> c absolutely_integrable_on codomain c"
    and integrableG: "\<And>c d. c \<in> F \<Longrightarrow> d \<in> G \<Longrightarrow>
      weight_top_coeff (\<lambda>p. \<phi> c p * \<psi> d p) \<alpha> d absolutely_integrable_on codomain d"
  shows "chart_partition_integral \<alpha> \<phi> F = chart_partition_integral \<alpha> \<psi> G"
proof -
  let ?weight = "\<lambda>c d p. \<phi> c p * \<psi> d p"
  let ?piece = "\<lambda>c d e. integral (codomain e) (weight_top_coeff (?weight c d) \<alpha> e)"
  have local: "?piece c d c = ?piece c d d" if "c \<in> F" and "d \<in> G" for c d
  proof -
    have loc: "\<And>p. p \<in> carrier \<Longrightarrow> ?weight c d p \<noteq> 0 \<Longrightarrow> p \<in> domain c \<inter> domain d"
      using supportF[OF \<open>c \<in> F\<close>] supportG[OF \<open>d \<in> G\<close>] by auto
    have measurable: "chart_overlap d c \<in> sets lebesgue"
      using chart_overlap_open[of d c]
      by (metis borel_open sets_lborel sets_completionI_sets)
    have subset: "chart_overlap d c \<subseteq> codomain d"
      by (auto simp: chart_overlap_def)
    have abs_overlap: "weight_top_coeff (?weight c d) \<alpha> d
        absolutely_integrable_on chart_overlap d c"
      using set_integrable_subset[OF
        integrableG[OF that] measurable subset] .
    show ?thesis
      by (rule localized_chart_integral_eq[OF subsetD[OF F \<open>c \<in> F\<close>] subsetD[OF G \<open>d \<in> G\<close>]
          compatible loc abs_overlap])
  qed
  have intF: "weight_top_coeff (?weight c d) \<alpha> c integrable_on codomain c"
    if "c \<in> F" "d \<in> G" for c d
    using integrableF[OF that]
    by (simp add: absolutely_integrable_on_def)
  have intG: "weight_top_coeff (\<lambda>p. \<psi> d p * \<phi> c p) \<alpha> d integrable_on codomain d"
    if "c \<in> F" "d \<in> G" for c d
    using integrableG that unfolding absolutely_integrable_on_def
    by (metis (no_types, lifting) ext mult.commute)
  have right: "chart_partition_integral \<alpha> \<psi> G = (\<Sum>d\<in>G. \<Sum>c\<in>F. ?piece c d d)"
  proof -
    have "chart_partition_integral \<alpha> \<psi> G =
      (\<Sum>d\<in>G. \<Sum>c\<in>F. integral (codomain d) (weight_top_coeff (\<lambda>p. \<psi> d p * \<phi> c p) \<alpha> d))"
      unfolding chart_partition_integral_def
      by (rule sum.cong[OF refl])
         (use G \<open>finite F\<close> compatible unityF intG in
          \<open>auto intro: chart_integral_partition\<close>)
    also have "\<dots> = (\<Sum>d\<in>G. \<Sum>c\<in>F. ?piece c d d)"
      by (simp add: weight_top_coeff_def mult.commute)
    finally show ?thesis .
  qed
  have "chart_partition_integral \<alpha> \<phi> F = (\<Sum>c\<in>F. \<Sum>d\<in>G. ?piece c d c)"
    unfolding chart_partition_integral_def
    by (rule sum.cong[OF refl])
       (use F \<open>finite G\<close> compatible unityG intF in
        \<open>auto intro: chart_integral_partition\<close>)
  also have "\<dots> = (\<Sum>c\<in>F. \<Sum>d\<in>G. ?piece c d d)"
    by (rule sum.cong[OF refl], rule sum.cong[OF refl]) (use local in auto)
  also have "\<dots> = (\<Sum>d\<in>G. \<Sum>c\<in>F. ?piece c d d)"
    by (rule sum.swap)
  also have "\<dots> = chart_partition_integral \<alpha> \<psi> G" by (rule right[symmetric])
  finally show ?thesis .
qed

theorem chart_partition_integral_independent_smooth:
  assumes compatible: "top_coeff_compatible \<alpha>"
    and "compact K"
    and Kcarrier: "K \<subseteq> carrier"
    and support: "top_form_support \<alpha> \<subseteq> K"
    and coeff_cont: "\<And>c. c \<in> oriented_charts \<Longrightarrow> continuous_on (codomain c) (\<alpha> c)"
    and "finite F" and "finite G"
    and F: "F \<subseteq> oriented_charts"
    and G: "G \<subseteq> oriented_charts"
    and unityF: "\<And>p. p \<in> top_form_support \<alpha> \<Longrightarrow> (\<Sum>c\<in>F. \<phi> c p) = 1"
    and unityG: "\<And>p. p \<in> top_form_support \<alpha> \<Longrightarrow> (\<Sum>d\<in>G. \<psi> d p) = 1"
    and diffF: "\<And>c. c \<in> F \<Longrightarrow> diff_fun k charts (\<phi> c)"
    and diffG: "\<And>d. d \<in> G \<Longrightarrow> diff_fun k charts (\<psi> d)"
    and locF: "\<And>c. c \<in> F \<Longrightarrow> csupport_on carrier (\<phi> c) \<inter> carrier \<subseteq> domain c"
    and locG: "\<And>d. d \<in> G \<Longrightarrow> csupport_on carrier (\<psi> d) \<inter> carrier \<subseteq> domain d"
  shows "chart_partition_integral \<alpha> \<phi> F = chart_partition_integral \<alpha> \<psi> G"
proof (rule chart_partition_integral_independent
    [OF compatible \<open>finite F\<close> \<open>finite G\<close> F G unityF unityG])
  show "\<And>c p. c \<in> F \<Longrightarrow> p \<in> carrier \<Longrightarrow> \<phi> c p \<noteq> 0 \<Longrightarrow> p \<in> domain c"
    using locF
    by (auto simp: csupport_on_def support_on_def intro: in_closureI)
  show "\<And>d p. d \<in> G \<Longrightarrow> p \<in> carrier \<Longrightarrow> \<psi> d p \<noteq> 0 \<Longrightarrow> p \<in> domain d"
    using locG
    by (auto simp: csupport_on_def support_on_def intro: in_closureI)
  fix c d
  assume c: "c \<in> F" and d: "d \<in> G"
  have diff: "diff_fun k charts (\<lambda>p. \<phi> c p * \<psi> d p)"
    using diff_fun_times[OF diffF[OF c] diffG[OF d]]
    by (simp add: times_fun_def)
  have loc_c: "K \<inter> csupport_on carrier (\<lambda>p. \<phi> c p * \<psi> d p) \<subseteq> domain c"
    using csupport_on_mono[of carrier
      "\<lambda>p. \<phi> c p * \<psi> d p" "\<phi> c"] locF[OF c] Kcarrier
    by auto
  have loc_d: "K \<inter> csupport_on carrier (\<lambda>p. \<phi> c p * \<psi> d p) \<subseteq> domain d"
    using csupport_on_mono[of carrier
      "\<lambda>p. \<phi> c p * \<psi> d p" "\<psi> d"] locG[OF d] Kcarrier
    by auto
  show "weight_top_coeff (\<lambda>p. \<phi> c p * \<psi> d p) \<alpha> c absolutely_integrable_on codomain c"
    by (rule chart_weight_absolutely_integrable
      [OF subsetD[OF F c] compatible \<open>compact K\<close> Kcarrier support
        coeff_cont[OF subsetD[OF F c]] diff loc_c])
  show "weight_top_coeff (\<lambda>p. \<phi> c p * \<psi> d p) \<alpha> d absolutely_integrable_on codomain d"
    by (rule chart_weight_absolutely_integrable
      [OF subsetD[OF G d] compatible \<open>compact K\<close> Kcarrier support
        coeff_cont[OF subsetD[OF G d]] diff loc_d])
qed

definition chart_partition_on ::
    "'a set \<Rightarrow> (('a, 'e) chart \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('a, 'e) chart set \<Rightarrow> bool" where
  "chart_partition_on S \<phi> F \<longleftrightarrow> finite F \<and> F \<subseteq> oriented_charts \<and>
    (\<forall>p\<in>S. (\<Sum>c\<in>F. \<phi> c p) = 1) \<and> (\<forall>c\<in>F. diff_fun k charts (\<phi> c)) \<and>
    (\<forall>c\<in>F. csupport_on carrier (\<phi> c) \<inter> carrier \<subseteq> domain c)"

lemma oriented_compact_partition:
  assumes "compact K" "K \<subseteq> carrier"
  shows "\<exists>\<phi> F. chart_partition_on K \<phi> F"
  unfolding chart_partition_on_def
  by (rule compact_partition_of_unityE[OF oriented_cover _ assms]) auto

lemma chart_partition_on_subset:
  assumes "chart_partition_on S \<phi> F" "T \<subseteq> S"
  shows "chart_partition_on T \<phi> F"
  using assms unfolding chart_partition_on_def by blast

lemma oriented_partition_for_support:
  assumes "compact K" "K \<subseteq> carrier" "top_form_support \<alpha> \<subseteq> K"
  shows "\<exists>\<phi> F. chart_partition_on (top_form_support \<alpha>) \<phi> F"
  using oriented_compact_partition[OF \<open>compact K\<close> \<open>K \<subseteq> carrier\<close>]
    chart_partition_on_subset \<open>top_form_support \<alpha> \<subseteq> K\<close> by blast

definition admissible_top_partition where
  "admissible_top_partition \<alpha> \<phi> F \<longleftrightarrow> chart_partition_on (top_form_support \<alpha>) \<phi> F"

lemmas admissible_top_partition_iff = admissible_top_partition_def[unfolded chart_partition_on_def]
lemmas admissible_top_partition_exists = oriented_partition_for_support[folded admissible_top_partition_def]

lemma admissible_top_partition_integral_unique:
  assumes compatible: "top_coeff_compatible \<alpha>"
    and "compact K"
    and "K \<subseteq> carrier"
    and support: "top_form_support \<alpha> \<subseteq> K"
    and coeff_cont: "\<And>c. c \<in> oriented_charts \<Longrightarrow> continuous_on (codomain c) (\<alpha> c)"
    and \<phi>: "admissible_top_partition \<alpha> \<phi> F"
    and \<psi>: "admissible_top_partition \<alpha> \<psi> G"
  shows "chart_partition_integral \<alpha> \<phi> F = chart_partition_integral \<alpha> \<psi> G"
  using \<phi> \<psi>
  unfolding admissible_top_partition_iff
  by (intro chart_partition_integral_independent_smooth
    [OF compatible \<open>compact K\<close> \<open>K \<subseteq> carrier\<close> support coeff_cont])
     auto

definition integral_top :: "(('a, 'e) chart \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow> real"
  where "integral_top \<alpha> \<equiv> (SOME I. \<exists>\<phi> F. admissible_top_partition \<alpha> \<phi> F \<and> I =
    chart_partition_integral \<alpha> \<phi> F)"

lemma top_form_support_cong:
  assumes "\<And>c x. c \<in> oriented_charts \<Longrightarrow> x \<in> codomain c \<Longrightarrow> \<alpha> c x = \<beta> c x"
  shows "top_form_support \<alpha> = top_form_support \<beta>"
using assms top_form_support_def by auto

lemma chart_partition_integral_cong:
  assumes eq: "\<And>c x. c \<in> oriented_charts \<Longrightarrow> x \<in> codomain c \<Longrightarrow> \<alpha> c x = \<beta> c x"
    and F: "F \<subseteq> oriented_charts"
  shows "chart_partition_integral \<alpha> \<phi> F = chart_partition_integral \<beta> \<phi> F"
  unfolding chart_partition_integral_def
proof (rule sum.cong[OF refl])
  fix c
  assume "c \<in> F"
  show "integral (codomain c) (weight_top_coeff (\<phi> c) \<alpha> c) =
      integral (codomain c) (weight_top_coeff (\<phi> c) \<beta> c)"
    by (rule integral_cong)
       (use eq[OF subsetD[OF F \<open>c \<in> F\<close>]] in
        \<open>auto simp: weight_top_coeff_def\<close>)
qed

theorem integral_top_ext:
  assumes "\<And>c x. c \<in> oriented_charts \<Longrightarrow> x \<in> codomain c \<Longrightarrow> \<alpha> c x = \<beta> c x"
  shows "integral_top \<alpha> = integral_top \<beta>"
proof -
  have support: "top_form_support \<alpha> = top_form_support \<beta>"
    by (rule top_form_support_cong[OF assms])
  have adm: "admissible_top_partition \<alpha> \<phi> F = admissible_top_partition \<beta> \<phi> F" for \<phi> F
    by (simp add: admissible_top_partition_iff support)
  have term_eq: "admissible_top_partition \<alpha> \<phi> F \<Longrightarrow>
      chart_partition_integral \<alpha> \<phi> F = chart_partition_integral \<beta> \<phi> F" for \<phi> F
    using chart_partition_integral_cong[OF assms]
    by (auto simp: admissible_top_partition_iff)
  have P: "(\<exists>\<phi> F. admissible_top_partition \<alpha> \<phi> F \<and>
      I = chart_partition_integral \<alpha> \<phi> F) =
    (\<exists>\<phi> F. admissible_top_partition \<beta> \<phi> F \<and> I = chart_partition_integral \<beta> \<phi> F)"
    for I
  proof
    assume "\<exists>\<phi> F. admissible_top_partition \<alpha> \<phi> F \<and> I = chart_partition_integral \<alpha> \<phi> F"
    then obtain \<phi> F where a: "admissible_top_partition \<alpha> \<phi> F"
      and i: "I = chart_partition_integral \<alpha> \<phi> F"
      by blast
    have b: "admissible_top_partition \<beta> \<phi> F"
      using a adm[of \<phi> F] by simp
    have "I = chart_partition_integral \<beta> \<phi> F"
      using i term_eq[OF a] by simp
    with b show "\<exists>\<phi> F. admissible_top_partition \<beta> \<phi> F \<and>
      I = chart_partition_integral \<beta> \<phi> F"
      by blast
  next
    assume "\<exists>\<phi> F. admissible_top_partition \<beta> \<phi> F \<and> I = chart_partition_integral \<beta> \<phi> F"
    then obtain \<phi> F where b: "admissible_top_partition \<beta> \<phi> F"
      and i: "I = chart_partition_integral \<beta> \<phi> F"
      by blast
    have a: "admissible_top_partition \<alpha> \<phi> F"
      using b adm[of \<phi> F] by simp
    have "I = chart_partition_integral \<alpha> \<phi> F"
      using i term_eq[OF a] by simp
    with a show "\<exists>\<phi> F. admissible_top_partition \<alpha> \<phi> F \<and>
      I = chart_partition_integral \<alpha> \<phi> F"
      by blast
  qed
  show ?thesis
    unfolding integral_top_def using P by simp
qed

theorem integral_top_eq_partition:
  assumes compatible: "top_coeff_compatible \<alpha>"
    and "compact K"
    and "K \<subseteq> carrier"
    and support: "top_form_support \<alpha> \<subseteq> K"
    and coeff_cont: "\<And>c. c \<in> oriented_charts \<Longrightarrow> continuous_on (codomain c) (\<alpha> c)"
    and partition: "admissible_top_partition \<alpha> \<phi> F"
  shows "integral_top \<alpha> = chart_partition_integral \<alpha> \<phi> F"
proof -
  let ?P = "\<lambda>I. \<exists>\<phi> F. admissible_top_partition \<alpha> \<phi> F \<and> I = chart_partition_integral \<alpha> \<phi> F"
  have "\<exists>I. ?P I"
    using partition by blast
  then have "?P (SOME I. ?P I)"
    by (rule someI_ex)
  then obtain \<psi> G where \<psi>: "admissible_top_partition \<alpha> \<psi> G"
    and eq: "(SOME I. ?P I) = chart_partition_integral \<alpha> \<psi> G"
    using partition by blast
  show ?thesis
    unfolding integral_top_def
    using eq admissible_top_partition_integral_unique
      [OF compatible \<open>compact K\<close> \<open>K \<subseteq> carrier\<close> support coeff_cont
        \<psi> partition]
    by simp
qed

lemma top_coeff_compatible_add:
  assumes "top_coeff_compatible \<alpha>"
    and "top_coeff_compatible \<beta>"
  shows "top_coeff_compatible (\<lambda>c x. \<alpha> c x + \<beta> c x)"
  using assms
  by (auto simp: top_coeff_compatible_def pull_top_def algebra_simps)

lemma top_form_support_add:
  "top_form_support (\<lambda>c x. \<alpha> c x + \<beta> c x) \<subseteq> top_form_support \<alpha> \<union> top_form_support \<beta>"
  by (auto simp: top_form_support_def)

lemma chart_partition_integral_add:
  assumes "finite F"
    and F: "F \<subseteq> oriented_charts"
    and compatible_\<alpha>: "top_coeff_compatible \<alpha>"
    and compatible_\<beta>: "top_coeff_compatible \<beta>"
    and "compact K"
    and Kcarrier: "K \<subseteq> carrier"
    and support_\<alpha>: "top_form_support \<alpha> \<subseteq> K"
    and support_\<beta>: "top_form_support \<beta> \<subseteq> K"
    and cont_\<alpha>: "\<And>c. c \<in> oriented_charts \<Longrightarrow> continuous_on (codomain c) (\<alpha> c)"
    and cont_\<beta>: "\<And>c. c \<in> oriented_charts \<Longrightarrow> continuous_on (codomain c) (\<beta> c)"
    and diff: "\<And>c. c \<in> F \<Longrightarrow> diff_fun k charts (\<phi> c)"
    and loc: "\<And>c. c \<in> F \<Longrightarrow> csupport_on carrier (\<phi> c) \<inter> carrier \<subseteq> domain c"
  shows "chart_partition_integral (\<lambda>c x. \<alpha> c x + \<beta> c x) \<phi> F =
    chart_partition_integral \<alpha> \<phi> F + chart_partition_integral \<beta> \<phi> F"
proof -
  have eq: "integral (codomain c) (weight_top_coeff (\<phi> c) (\<lambda>c x. \<alpha> c x + \<beta> c x) c) =
    integral (codomain c) (weight_top_coeff (\<phi> c) \<alpha> c) +
      integral (codomain c) (weight_top_coeff (\<phi> c) \<beta> c)"
    if "c \<in> F" for c
  proof -
    have locK: "K \<inter> csupport_on carrier (\<phi> c) \<subseteq> domain c"
      using loc[OF that] Kcarrier by auto
    have ia: "weight_top_coeff (\<phi> c) \<alpha> c integrable_on codomain c"
      using chart_weight_absolutely_integrable
        [OF subsetD[OF F that] compatible_\<alpha> \<open>compact K\<close> Kcarrier
          support_\<alpha> cont_\<alpha>[OF subsetD[OF F that]]
          diff[OF that] locK]
      by (simp add: absolutely_integrable_on_def)
    have ib: "weight_top_coeff (\<phi> c) \<beta> c integrable_on codomain c"
      using chart_weight_absolutely_integrable
        [OF subsetD[OF F that] compatible_\<beta> \<open>compact K\<close> Kcarrier
          support_\<beta> cont_\<beta>[OF subsetD[OF F that]]
          diff[OF that] locK]
      by (simp add: absolutely_integrable_on_def)
    have coeff: "weight_top_coeff (\<phi> c) (\<lambda>c x. \<alpha> c x + \<beta> c x) c =
        (\<lambda>x. weight_top_coeff (\<phi> c) \<alpha> c x + weight_top_coeff (\<phi> c) \<beta> c x)"
      by (force simp: weight_top_coeff_def algebra_simps)
    show ?thesis
      unfolding coeff
      by (rule integral_add[OF ia ib])
  qed
  show ?thesis
    by (simp add: eq chart_partition_integral_def sum.distrib \<open>finite F\<close>)
qed

theorem integral_top_add:
  assumes compatible_\<alpha>: "top_coeff_compatible \<alpha>"
    and compatible_\<beta>: "top_coeff_compatible \<beta>"
    and "compact KA"
    and "compact KB"
    and "KA \<subseteq> carrier"
    and "KB \<subseteq> carrier"
    and supportA: "top_form_support \<alpha> \<subseteq> KA"
    and supportB: "top_form_support \<beta> \<subseteq> KB"
    and contA: "\<And>c. c \<in> oriented_charts \<Longrightarrow> continuous_on (codomain c) (\<alpha> c)"
    and contB: "\<And>c. c \<in> oriented_charts \<Longrightarrow> continuous_on (codomain c) (\<beta> c)"
  shows "integral_top (\<lambda>c x. \<alpha> c x + \<beta> c x) = integral_top \<alpha> + integral_top \<beta>"
proof -
  let ?K = "KA \<union> KB"
  have compact: "compact ?K"
    by (rule compact_Un[OF \<open>compact KA\<close> \<open>compact KB\<close>])
  have Kcarrier: "?K \<subseteq> carrier"
    using \<open>KA \<subseteq> carrier\<close> \<open>KB \<subseteq> carrier\<close> by auto
  have support_sum: "top_form_support (\<lambda>c x. \<alpha> c x + \<beta> c x) \<subseteq> ?K"
    using supportA supportB top_form_support_add by blast
  obtain \<phi> :: "('a, 'e) chart \<Rightarrow> 'a \<Rightarrow> real"
    and F where
    finite: "finite F" and F: "F \<subseteq> oriented_charts"
    and unity: "\<forall>p\<in>?K. (\<Sum>c\<in>F. \<phi> c p) = 1"
    and diff: "\<forall>c\<in>F. diff_fun k charts (\<phi> c)"
    and loc: "\<forall>c\<in>F. csupport_on carrier (\<phi> c) \<inter> carrier \<subseteq> domain c"
    using oriented_compact_partition[OF compact Kcarrier] unfolding chart_partition_on_def by blast
  have part_a: "admissible_top_partition \<alpha> \<phi> F"
    using finite F unity diff loc supportA
    by (auto simp: admissible_top_partition_iff)
  have part_b: "admissible_top_partition \<beta> \<phi> F"
    using finite F unity diff loc supportB
    by (auto simp: admissible_top_partition_iff)
  have part_sum: "admissible_top_partition (\<lambda>c x. \<alpha> c x + \<beta> c x) \<phi> F"
    using finite F unity diff loc support_sum
    by (auto simp: admissible_top_partition_iff)
  have compatible_sum: "top_coeff_compatible (\<lambda>c x. \<alpha> c x + \<beta> c x)"
    by (rule top_coeff_compatible_add[OF compatible_\<alpha> compatible_\<beta>])
  have cont_sum: "continuous_on (codomain c) (\<lambda>x. \<alpha> c x + \<beta> c x)"
    if "c \<in> oriented_charts" for c
    using contA[OF that] contB[OF that]
    by (auto intro!: continuous_intros)
  have "integral_top (\<lambda>c x. \<alpha> c x + \<beta> c x) =
      chart_partition_integral (\<lambda>c x. \<alpha> c x + \<beta> c x) \<phi> F"
    by (rule integral_top_eq_partition[OF compatible_sum compact Kcarrier support_sum
        cont_sum part_sum])
  moreover have "integral_top \<alpha> = chart_partition_integral \<alpha> \<phi> F"
    using \<open>KA \<subseteq> carrier\<close> \<open>compact KA\<close> compatible_\<alpha> contA integral_top_eq_partition part_a
          supportA by blast
  moreover have "integral_top \<beta> = chart_partition_integral \<beta> \<phi> F"
    using \<open>KB \<subseteq> carrier\<close> \<open>compact KB\<close> compatible_\<beta> contB integral_top_eq_partition part_b
          supportB by blast
  ultimately show ?thesis
    using diff loc supportA supportB contA contB
      chart_partition_integral_add
        [OF finite F compatible_\<alpha> compatible_\<beta> compact Kcarrier]
    by force
qed

theorem integral_top_local_chart:
  assumes c: "c \<in> oriented_charts"
    and compatible: "top_coeff_compatible \<alpha>"
    and compact: "compact K"
    and Kcarrier: "K \<subseteq> carrier"
    and "K \<subseteq> domain c"
    and support: "top_form_support \<alpha> \<subseteq> K"
    and coeff_cont: "\<And>d. d \<in> oriented_charts \<Longrightarrow> continuous_on (codomain d) (\<alpha> d)"
  shows "integral_top \<alpha> = integral (codomain c) (\<alpha> c)"
proof -
  obtain \<phi> F where partition: "admissible_top_partition \<alpha> \<phi> F"
    using admissible_top_partition_exists[OF compact Kcarrier support] by blast
  then have "finite F"
    and F: "F \<subseteq> oriented_charts"
    and unity: "\<And>p. p \<in> top_form_support \<alpha> \<Longrightarrow> (\<Sum>d\<in>F. \<phi> d p) = 1"
    and diff: "\<And>d. d \<in> F \<Longrightarrow> diff_fun k charts (\<phi> d)"
    and loc: "\<And>d. d \<in> F \<Longrightarrow> csupport_on carrier (\<phi> d) \<inter> carrier \<subseteq> domain d"
    by (auto simp: admissible_top_partition_iff)
  have int_c: "weight_top_coeff (\<phi> d) \<alpha> c absolutely_integrable_on codomain c"
    if "d \<in> F" for d
  proof -
    have locK: "K \<inter> csupport_on carrier (\<phi> d) \<subseteq> domain c"
      using \<open>K \<subseteq> domain c\<close> by auto
    show ?thesis
      by (rule chart_weight_absolutely_integrable[OF c compatible compact Kcarrier support
          coeff_cont[OF c] diff[OF that] locK])
  qed
  have local: "integral (codomain d) (weight_top_coeff (\<phi> d) \<alpha> d) =
      integral (codomain c) (weight_top_coeff (\<phi> d) \<alpha> c)"
    if d: "d \<in> F" for d
  proof -
    have localized: "p \<in> domain d \<inter> domain c"
      if ps: "p \<in> top_form_support \<alpha>" and "\<phi> d p \<noteq> 0" for p
    proof -
      have "p \<in> carrier"
        using ps by (auto simp: top_form_support_def)
      with \<open>\<phi> d p \<noteq> 0\<close> have "p \<in> csupport_on carrier (\<phi> d)"
        by (auto simp: csupport_on_def support_on_def intro: in_closureI)
      then have "p \<in> domain d"
        using \<open>p \<in> carrier\<close> loc[OF d] by blast
      moreover have "p \<in> domain c"
        using ps support \<open>K \<subseteq> domain c\<close> by auto
      ultimately show "p \<in> domain d \<inter> domain c"
        by auto
    qed
    have measurable: "chart_overlap c d \<in> sets lebesgue"
      using chart_overlap_open[of c d]
      by (metis borel_open sets_lborel sets_completionI_sets)
    have subset: "chart_overlap c d \<subseteq> codomain c"
      by (auto simp: chart_overlap_def)
    have int_overlap: "weight_top_coeff (\<phi> d) \<alpha> c
        absolutely_integrable_on chart_overlap c d"
      by (rule set_integrable_subset[OF int_c[OF d] measurable subset])
    show ?thesis
      by (rule localized_chart_integral_eq_form[OF subsetD[OF F d] c compatible
          localized int_overlap])
  qed
  have expansion: "integral (codomain c) (\<alpha> c) =
      (\<Sum>d\<in>F. integral (codomain c) (weight_top_coeff (\<phi> d) \<alpha> c))"
  proof -
    have "weight_top_coeff (\<lambda>p. 1 * \<phi> d p) \<alpha> c integrable_on codomain c"
      if "d \<in> F" for d
      using int_c[OF that] by (simp add: absolutely_integrable_on_def)
    with c \<open>finite F\<close> compatible unity
    have "integral (codomain c) (weight_top_coeff (\<lambda>_. 1) \<alpha> c) =
      (\<Sum>d\<in>F. integral (codomain c) (weight_top_coeff (\<lambda>p. (1::real) * \<phi> d p) \<alpha> c))"
      by (rule chart_integral_partition)
    moreover have "weight_top_coeff (\<lambda>_. 1) \<alpha> c = \<alpha> c"
      by (force simp: weight_top_coeff_def)
    then show ?thesis
      using calculation by (simp add: weight_top_coeff_def)
  qed
  have "integral_top \<alpha> = chart_partition_integral \<alpha> \<phi> F"
    by (rule integral_top_eq_partition
      [OF compatible compact Kcarrier support coeff_cont partition])
  also have "\<dots> = (\<Sum>d\<in>F. integral (codomain c) (weight_top_coeff (\<phi> d) \<alpha> c))"
    unfolding chart_partition_integral_def
    by (rule sum.cong[OF refl]) (use local in auto)
  also have "\<dots> = integral (codomain c) (\<alpha> c)"
    using expansion by simp
  finally show ?thesis .
qed

lemma top_coeff_compatible_scale:
  assumes "top_coeff_compatible \<alpha>"
  shows "top_coeff_compatible (\<lambda>c x. r * \<alpha> c x)"
  using assms
  by (auto simp: top_coeff_compatible_def pull_top_def algebra_simps)

lemma top_form_support_scale:
  "top_form_support (\<lambda>c x. r * \<alpha> c x) \<subseteq> top_form_support \<alpha>"
  by (auto simp: top_form_support_def)

lemma chart_partition_integral_scale:
  assumes "finite F"
  shows "chart_partition_integral (\<lambda>c x. r * \<alpha> c x) \<phi> F =
    r * chart_partition_integral \<alpha> \<phi> F"
proof -
  have eq: "weight_top_coeff (\<phi> c) (\<lambda>c x. r * \<alpha> c x) c =
      (\<lambda>x. r * weight_top_coeff (\<phi> c) \<alpha> c x)" for c
    by (force simp add: weight_top_coeff_def algebra_simps)
  show ?thesis
    by (simp add: eq chart_partition_integral_def sum_distrib_left assms)
qed

theorem integral_top_scale:
  assumes compatible: "top_coeff_compatible \<alpha>"
    and "compact K"
    and "K \<subseteq> carrier"
    and support: "top_form_support \<alpha> \<subseteq> K"
    and coeff_cont: "\<And>c. c \<in> oriented_charts \<Longrightarrow> continuous_on (codomain c) (\<alpha> c)"
  shows "integral_top (\<lambda>c x. r * \<alpha> c x) = r * integral_top \<alpha>"
proof -
  obtain \<phi> F where partition: "admissible_top_partition \<alpha> \<phi> F"
    using admissible_top_partition_exists[OF \<open>compact K\<close> \<open>K \<subseteq> carrier\<close> support] by blast
  have supp_scale: "top_form_support (\<lambda>c x. r * \<alpha> c x) \<subseteq> K"
    using support top_form_support_scale by fastforce
  have part_scale: "admissible_top_partition (\<lambda>c x. r * \<alpha> c x) \<phi> F"
    using partition top_form_support_scale
    by (auto simp: admissible_top_partition_iff top_form_support_def)
  have cont_scale: "continuous_on (codomain c) (\<lambda>x. r * \<alpha> c x)"
    if "c \<in> oriented_charts" for c
    using coeff_cont[OF that]
    by (auto intro!: continuous_intros)
  have i_scale: "integral_top (\<lambda>c x. r * \<alpha> c x) =
      chart_partition_integral (\<lambda>c x. r * \<alpha> c x) \<phi> F"
    by (rule integral_top_eq_partition[OF top_coeff_compatible_scale[OF compatible]
        \<open>compact K\<close> \<open>K \<subseteq> carrier\<close> supp_scale cont_scale part_scale])
  have i_\<alpha>: "integral_top \<alpha> = chart_partition_integral \<alpha> \<phi> F"
    by (rule integral_top_eq_partition[OF assms partition])
  have "finite F"
    using partition by (simp add: admissible_top_partition_iff)
  show ?thesis
    using i_scale i_\<alpha> chart_partition_integral_scale[OF \<open>finite F\<close>] by simp
qed

lemma integral_top_zero:
  "integral_top (\<lambda>c x. 0) = 0"
proof -
  have compatible: "top_coeff_compatible (\<lambda>c x. 0)"
    by (simp add: top_coeff_compatible_def pull_top_def)
  have support: "top_form_support (\<lambda>c x. 0) = {}"
    by (simp add: top_form_support_def)
  have "admissible_top_partition (\<lambda>c x. 0) (\<lambda>c p. 0) {}"
    by (simp add: admissible_top_partition_iff support)
  with support have "integral_top (\<lambda>c x. 0) = chart_partition_integral (\<lambda>c x. 0) (\<lambda>c p. 0) {}"
    by (intro integral_top_eq_partition [OF compatible]) auto
  then show ?thesis
    by (simp add: chart_partition_integral_def)
qed

lemma linear_top_functional_sum:
  fixes L :: "(('i \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow> real)"
  assumes add: "\<And>\<alpha> \<beta>. L (\<lambda>c x. \<alpha> c x + \<beta> c x) = L \<alpha> + L \<beta>"
    and zero: "L (\<lambda>c x. 0) = 0"
    and "finite F"
  shows "L (\<lambda>c x. \<Sum>i\<in>F. \<beta> i c x) = (\<Sum>i\<in>F. L (\<beta> i))"
  using \<open>finite F\<close>
  by (induction F) (use zero add in auto)

definition agrees_with_chart_integrals where
  "agrees_with_chart_integrals L \<longleftrightarrow>
    (\<forall>\<beta> c C. c \<in> oriented_charts \<and> top_coeff_compatible \<beta> \<and>
       compact C \<and> C \<subseteq> carrier \<and> C \<subseteq> domain c \<and> top_form_support \<beta> \<subseteq> C \<and>
       (\<forall>d\<in>oriented_charts. continuous_on (codomain d) (\<beta> d)) \<longrightarrow>
       L \<beta> = integral (codomain c) (\<beta> c))"

lemma integral_top_agrees_with_chart_integrals: "agrees_with_chart_integrals integral_top"
  unfolding agrees_with_chart_integrals_def using integral_top_local_chart by blast

theorem integral_top_unique:
  fixes L :: "((('a, 'e) chart \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow> real)"
  assumes ext: "\<And>\<alpha> \<beta>. (\<And>c x. c \<in> oriented_charts \<Longrightarrow> x \<in> codomain c \<Longrightarrow> \<alpha> c x =
      \<beta> c x) \<Longrightarrow> L \<alpha> = L \<beta>"
    and add: "\<And>\<alpha> \<beta>. L (\<lambda>c x. \<alpha> c x + \<beta> c x) = L \<alpha> + L \<beta>"
    and zero: "L (\<lambda>c x. 0) = 0"
    and local: "agrees_with_chart_integrals L"
    and compatible: "top_coeff_compatible \<alpha>"
    and compact: "compact K"
    and Kcarrier: "K \<subseteq> carrier"
    and support: "top_form_support \<alpha> \<subseteq> K"
    and coeff_cont: "\<And>c. c \<in> oriented_charts \<Longrightarrow> continuous_on (codomain c) (\<alpha> c)"
  shows "L \<alpha> = integral_top \<alpha>"
proof -
  obtain \<phi> F where partition: "admissible_top_partition \<alpha> \<phi> F"
    using admissible_top_partition_exists[OF compact Kcarrier support] by blast
  then have "finite F"
    and F: "F \<subseteq> oriented_charts"
    and unity: "\<And>p. p \<in> top_form_support \<alpha> \<Longrightarrow> (\<Sum>c\<in>F. \<phi> c p) = 1"
    and diff: "\<And>c. c \<in> F \<Longrightarrow> diff_fun k charts (\<phi> c)"
    and loc: "\<And>c. c \<in> F \<Longrightarrow> csupport_on carrier (\<phi> c) \<inter> carrier \<subseteq> domain c"
    by (auto simp: admissible_top_partition_iff)
  have \<alpha>_eq: "\<alpha> d x = (\<Sum>c\<in>F. weight_top_coeff (\<phi> c) \<alpha> d x)"
    if "d \<in> oriented_charts" and "x \<in> codomain d" for d x
  proof -
    have "weight_top_coeff (\<lambda>_. 1) \<alpha> d x =
        (\<Sum>c\<in>F. weight_top_coeff (\<lambda>p. (1::real) * \<phi> c p) \<alpha> d x)"
      by (rule weight_top_coeff_partition [OF that compatible unity])
    then show ?thesis
      by (simp add: weight_top_coeff_def)
  qed
  have "L \<alpha> = L (\<lambda>d x. \<Sum>c\<in>F. weight_top_coeff (\<phi> c) \<alpha> d x)"
    by (rule ext) (use \<alpha>_eq in auto)
  moreover have "L (\<lambda>d x. \<Sum>c\<in>F. weight_top_coeff (\<phi> c) \<alpha> d x) =
      (\<Sum>c\<in>F. L (weight_top_coeff (\<phi> c) \<alpha>))"
    by (rule linear_top_functional_sum[OF add zero \<open>finite F\<close>])
  moreover have "L (weight_top_coeff (\<phi> c) \<alpha>) =
      integral (codomain c) (weight_top_coeff (\<phi> c) \<alpha> c)"
    if c: "c \<in> F" for c
  proof -
    let ?C = "K \<inter> csupport_on carrier (\<phi> c)"
    have "compact ?C"
      by (rule compact_Int_closed[OF compact]) simp
    have "?C \<subseteq> carrier"
      using Kcarrier by auto
    have "?C \<subseteq> domain c"
      using Kcarrier loc[OF c] by auto
    have support_piece: "top_form_support (weight_top_coeff (\<phi> c) \<alpha>) \<subseteq> ?C"
      using top_form_support_weight[OF compatible, of "\<phi> c"]
        support by auto
    have cont_piece: "continuous_on (codomain d) (weight_top_coeff (\<phi> c) \<alpha> d)"
      if "d \<in> oriented_charts" for d
      by (rule weight_top_coeff_continuous[OF diff[OF c] coeff_cont that])
    show ?thesis
      by (rule local[unfolded agrees_with_chart_integrals_def, rule_format, where C="?C"])
         (use F c weight_top_coeff_compatible[OF compatible, of "\<phi> c"]
            \<open>compact ?C\<close> \<open>?C \<subseteq> carrier\<close> \<open>?C \<subseteq> domain c\<close> support_piece cont_piece in auto)
  qed
  ultimately have "L \<alpha> = (\<Sum>c\<in>F. integral (codomain c) (weight_top_coeff (\<phi> c) \<alpha> c))"
    by simp
  also have "\<dots> = integral_top \<alpha>"
    using integral_top_eq_partition
      [OF compatible compact Kcarrier support coeff_cont partition]
    by (simp add: chart_partition_integral_def)
  finally show ?thesis .
qed

end

end
