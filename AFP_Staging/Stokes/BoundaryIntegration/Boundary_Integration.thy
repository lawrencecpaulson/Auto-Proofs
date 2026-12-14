theory Boundary_Integration
  imports
    Boundary_Charts
    Oriented_Integration
begin

context positively_oriented_C2_halfspace_atlas
begin

lemma compact_boundary_restriction:
  assumes "compact K" and "K \<subseteq> M"
  shows "compact (K \<inter> boundary_carrier)"
  using compact_Int_closedin[OF _ boundary_carrier_closed, of K] assms
  by (simp add: compactin_subtopology)

lemma boundary_carrier_locally_compact:
  "locally_compact_space (top_of_set boundary_carrier)"
  using locally_compact_space_closed_subset[OF carrier_locally_compact boundary_carrier_closed]
    boundary_subset_carrier by (simp add: subtopology_subtopology inf.absorb_iff2)

definition boundary_top_coeff_compatible :: "('i \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow> bool"
  where "boundary_top_coeff_compatible \<alpha> \<longleftrightarrow> (\<forall>i\<in>I. \<forall>j\<in>I. \<forall>y\<in>boundary_overlap i j.
      \<alpha> i y = pull_top (boundary_transition i j) (\<alpha> j) y)"

definition boundary_form_support :: "('i \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow> 'a set"
  where "boundary_form_support \<alpha> =
    {p\<in>boundary_carrier. \<exists>i\<in>I. p \<in> D i \<and> \<alpha> i (snd (to_chart i p)) \<noteq> 0}"

definition weight_boundary_coeff ::
    "('a \<Rightarrow> real) \<Rightarrow> ('i \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow> 'i \<Rightarrow> 'e \<Rightarrow> real"
  where "weight_boundary_coeff \<rho> \<alpha> i y = \<rho> (from_chart i (0,y)) * \<alpha> i y"

lemma weight_boundary_coeff_compatible:
  assumes "boundary_top_coeff_compatible \<alpha>"
  shows "boundary_top_coeff_compatible (weight_boundary_coeff \<rho> \<alpha>)"
proof (unfold boundary_top_coeff_compatible_def, intro ballI)
  fix i j y
  assume "i \<in> I" and "j \<in> I"
    and y: "y \<in> boundary_overlap i j"
  have "\<alpha> i y = pull_top (boundary_transition i j) (\<alpha> j) y"
    using assms \<open>i \<in> I\<close> \<open>j \<in> I\<close> y
    by (auto simp: boundary_top_coeff_compatible_def)
  moreover have "from_chart j (0,boundary_transition i j y) = from_chart i (0,y)"
    by (rule boundary_transition_chart_point[OF \<open>i \<in> I\<close> \<open>j \<in> I\<close> y])
  ultimately show "weight_boundary_coeff \<rho> \<alpha> i y =
      pull_top (boundary_transition i j) (weight_boundary_coeff \<rho> \<alpha> j) y"
    by (simp add: weight_boundary_coeff_def pull_top_def algebra_simps)
qed

lemma boundary_form_support_chart:
  assumes compatible: "boundary_top_coeff_compatible \<alpha>"
    and i: "i \<in> I" and p: "p \<in> boundary_carrier \<inter> D i"
  shows "p \<in> boundary_form_support \<alpha> \<longleftrightarrow> \<alpha> i (snd (to_chart i p)) \<noteq> 0"
proof
  let ?y = "snd (to_chart i p)"
  have pD: "p \<in> D i" using p by auto
  have "fst (to_chart i p) = 0"
    using p boundary_chart_classify[OF i pD] by auto
  then have xy: "(0,?y) = to_chart i p"
    by (cases "to_chart i p") auto
  then have yi: "(0,?y) \<in> C i"
    using halfspace_chart.chart_image[OF chart[OF i]]
      pD by auto
  have pfrom: "from_chart i (0,?y) = p"
    using halfspace_chart.to_from[OF chart[OF i] pD]
      xy by simp
  assume "p \<in> boundary_form_support \<alpha>"
  then obtain j where "j \<in> I" "p \<in> D j"
    and coeff_nonzero: "\<alpha> j (snd (to_chart j p)) \<noteq> 0"
    by (auto simp: boundary_form_support_def)
  have overlap: "?y \<in> boundary_overlap i j"
    using yi pfrom \<open>p \<in> D j\<close>
    by (simp add: boundary_overlap_def halfspace_face_def)
  have "boundary_transition i j ?y = snd (to_chart j p)"
    using pfrom by (simp add: boundary_transition_def)
  with compatible i \<open>j \<in> I\<close> overlap have coeff: "\<alpha> i ?y =
      eucl.det (frechet_derivative (boundary_transition i j) (at ?y)) *
      \<alpha> j (snd (to_chart j p))"
    by (auto simp: boundary_top_coeff_compatible_def pull_top_def)
  have "0 < eucl.det
      (frechet_derivative (boundary_transition i j) (at ?y))"
    by (rule positive_boundary_transition[OF i \<open>j \<in> I\<close> overlap])
  with coeff coeff_nonzero show "\<alpha> i ?y \<noteq> 0"
    by simp
next
  assume "\<alpha> i (snd (to_chart i p)) \<noteq> 0"
  with p i show "p \<in> boundary_form_support \<alpha>"
    by (auto simp: boundary_form_support_def)
qed

lemma boundary_chart_coeff_absolutely_integrable:
  assumes compatible: "boundary_top_coeff_compatible \<alpha>"
    and "i \<in> I"
    and "compact K"
    and Kchart: "K \<subseteq> boundary_carrier \<inter> D i"
    and support: "boundary_form_support \<alpha> \<subseteq> K"
    and continuous: "continuous_on (halfspace_face (C i)) (\<alpha> i)"
  shows "\<alpha> i absolutely_integrable_on halfspace_face (C i)"
proof -
  let ?b = "\<lambda>p. snd (to_chart i p)"
  let ?E = "halfspace_face (C i)"
  have homeo: "homeomorphism
      (boundary_carrier \<inter> D i) ?E ?b (\<lambda>y. from_chart i (0,y))"
    by (rule boundary_restricted_homeomorphism[OF \<open>i \<in> I\<close>])
  have cont: "continuous_on K ?b"
    by (rule continuous_on_subset[OF homeomorphism_cont1[OF homeo] Kchart])
  have compact_image: "compact (?b ` K)"
    by (rule compact_continuous_image[OF cont \<open>compact K\<close>])
  have "?b ` K \<subseteq> ?E"
    using Kchart homeomorphism_image1[OF homeo] by auto
  with continuous have continuous_image: "continuous_on (?b ` K) (\<alpha> i)"
    by (rule continuous_on_subset)
  have "\<alpha> i y = 0" if "y \<in> ?E" "y \<notin> ?b ` K" for y
  proof -
    let ?p = "from_chart i (0,y)"
    have p: "?p \<in> boundary_carrier \<inter> D i"
      using homeomorphism_image2[OF homeo] \<open>y \<in> ?E\<close> by auto
    have "?b ?p = y"
      by (rule homeomorphism_apply2[OF homeo \<open>y \<in> ?E\<close>])
    with \<open>y \<notin> ?b ` K\<close> have "?p \<notin> K"
      by (metis imageI)
    with support have "?p \<notin> boundary_form_support \<alpha>"
      by blast
    then show ?thesis
      using boundary_form_support_chart[OF compatible \<open>i \<in> I\<close> p] \<open>?b ?p = y\<close> by auto
  qed
  with compact_image continuous_image \<open>?b ` K \<subseteq> ?E\<close> show ?thesis
    by (rule absolutely_integrable_compact_support)
qed

lemma boundary_form_support_weight:
  shows "boundary_form_support (weight_boundary_coeff \<rho> \<alpha>)
    \<subseteq> boundary_form_support \<alpha> \<inter> {p\<in>boundary_carrier. \<rho> p \<noteq> 0}"
proof
  fix p
  assume p: "p \<in> boundary_form_support (weight_boundary_coeff \<rho> \<alpha>)"
  then obtain i where "i \<in> I" "p \<in> D i"
    and coeff_nonzero: "weight_boundary_coeff \<rho> \<alpha> i (snd (to_chart i p)) \<noteq> 0"
    by (auto simp: boundary_form_support_def)
  have pB: "p \<in> boundary_carrier"
    using p by (simp add: boundary_form_support_def)
  then have i0: "fst (to_chart i p) = 0"
    using boundary_chart_classify[OF \<open>i \<in> I\<close> \<open>p \<in> D i\<close>] by simp
  have "from_chart i (0,snd (to_chart i p)) = p"
  proof -
    have "(0,snd (to_chart i p)) = to_chart i p"
      using i0 by (cases "to_chart i p") auto
    then show ?thesis
      using halfspace_chart.to_from[OF
        chart[OF \<open>i \<in> I\<close>] \<open>p \<in> D i\<close>]
      by simp
  qed
  with coeff_nonzero have "\<rho> p * \<alpha> i (snd (to_chart i p)) \<noteq> 0"
    by (simp add: weight_boundary_coeff_def)
  with pB \<open>i \<in> I\<close> \<open>p \<in> D i\<close> coeff_nonzero
  show "p \<in> boundary_form_support \<alpha> \<inter> {p\<in>boundary_carrier. \<rho> p \<noteq> 0}"
    by (auto simp: boundary_form_support_def)
qed

lemma weight_boundary_coeff_continuous:
  assumes "i \<in> I"
    and \<rho>_cont: "continuous_on boundary_carrier \<rho>"
    and \<alpha>_cont: "continuous_on (halfspace_face (C i)) (\<alpha> i)"
  shows "continuous_on (halfspace_face (C i)) (weight_boundary_coeff \<rho> \<alpha> i)"
proof -
  let ?E = "halfspace_face (C i)"
  have homeo: "homeomorphism (boundary_carrier \<inter> D i) ?E
      (\<lambda>p. snd (to_chart i p)) (\<lambda>y. from_chart i (0,y))"
    by (rule boundary_restricted_homeomorphism[OF \<open>i \<in> I\<close>])
  then have inverse_cont: "continuous_on ?E (\<lambda>y. from_chart i (0,y))"
    by (rule homeomorphism_cont2)
  have image: "(\<lambda>y. from_chart i (0,y)) ` ?E \<subseteq> boundary_carrier"
    using homeomorphism_image2[OF homeo] by auto
  have "continuous_on ?E (\<lambda>y. \<rho> (from_chart i (0,y)))"
    by (rule continuous_on_compose2[OF \<rho>_cont inverse_cont image])
  with \<alpha>_cont show ?thesis
    by (auto simp: weight_boundary_coeff_def intro!: continuous_intros)
qed

lemma boundary_weight_absolutely_integrable:
  assumes compatible: "boundary_top_coeff_compatible \<alpha>"
    and "i \<in> I"
    and "compact K"
    and supportK: "boundary_form_support \<alpha> \<subseteq> K"
    and "closed L"
    and supportL: "{p\<in>boundary_carrier. \<rho> p \<noteq> 0} \<subseteq> L"
    and local: "K \<inter> L \<subseteq> boundary_carrier \<inter> D i"
    and \<rho>_cont: "continuous_on boundary_carrier \<rho>"
    and \<alpha>_cont: "continuous_on (halfspace_face (C i)) (\<alpha> i)"
  shows "weight_boundary_coeff \<rho> \<alpha> i
    absolutely_integrable_on halfspace_face (C i)"
proof -
  have compactKL: "compact (K \<inter> L)"
    by (rule compact_Int_closed[OF \<open>compact K\<close> \<open>closed L\<close>])
  have support: "boundary_form_support (weight_boundary_coeff \<rho> \<alpha>) \<subseteq> K \<inter> L"
    using boundary_form_support_weight[of \<rho> \<alpha>]
      supportK supportL by auto
  have compatible': "boundary_top_coeff_compatible (weight_boundary_coeff \<rho> \<alpha>)"
    by (rule weight_boundary_coeff_compatible[OF compatible])
  have "continuous_on (halfspace_face (C i))
      (weight_boundary_coeff \<rho> \<alpha> i)"
    using weight_boundary_coeff_continuous
      [where i=i and \<rho>=\<rho> and \<alpha>=\<alpha>]
      \<open>i \<in> I\<close> \<rho>_cont \<alpha>_cont by blast
  with compatible' \<open>i \<in> I\<close> compactKL local support show ?thesis
    by (rule boundary_chart_coeff_absolutely_integrable)
qed

lemma boundary_transition_image:
  assumes "i \<in> I" and "j \<in> I"
  shows "boundary_transition i j ` boundary_overlap i j = boundary_overlap j i"
  by (rule homeomorphism_image1[OF boundary_transition_homeomorphism[OF assms]])

lemma boundary_transition_inj:
  assumes "i \<in> I" and "j \<in> I"
  shows "inj_on (boundary_transition i j) (boundary_overlap i j)"
proof (rule inj_onI)
  fix x y
  assume x: "x \<in> boundary_overlap i j"
    and y: "y \<in> boundary_overlap i j"
    and eq: "boundary_transition i j x = boundary_transition i j y"
  have "boundary_transition j i (boundary_transition i j x) = x"
    by (rule homeomorphism_apply1
      [OF boundary_transition_homeomorphism[OF assms] x])
  moreover have "boundary_transition j i (boundary_transition i j y) = y"
    by (rule homeomorphism_apply1
      [OF boundary_transition_homeomorphism[OF assms] y])
  ultimately show "x = y" using eq by metis
qed

lemma boundary_transition_differentiable:
  assumes "i \<in> I" and "j \<in> I"
    and y: "y \<in> boundary_overlap i j"
  shows "boundary_transition i j differentiable (at y)"
proof -
  have C2: "Ck_on 2 (boundary_transition i j) (boundary_overlap i j)"
    by (rule boundary_transition_C2[OF \<open>i \<in> I\<close> \<open>j \<in> I\<close>])
  have C1: "Ck_on (Suc 0) (boundary_transition i j) (boundary_overlap i j)"
    by (rule Ck_on_mono[OF C2]) simp
  show ?thesis
    using Ck_on_Suc_iff[of 0 "boundary_transition i j"
      "boundary_overlap i j", THEN iffD1, OF C1] y
    by blast
qed

theorem boundary_overlap_integral:
  fixes \<alpha> \<beta> :: "'e \<Rightarrow> real"
  assumes i: "i \<in> I" and j: "j \<in> I"
    and integrable: "\<beta> absolutely_integrable_on boundary_overlap j i"
    and compatible: "\<And>y. y \<in> boundary_overlap i j \<Longrightarrow> \<alpha> y =
        pull_top (boundary_transition i j) \<beta> y"
  shows "integral (boundary_overlap i j) \<alpha> = integral (boundary_overlap j i) \<beta>"
proof -
  have measurable: "boundary_overlap i j \<in> sets lebesgue"
    using boundary_overlap_open[OF i j]
    by (metis borel_open sets_lborel sets_completionI_sets)
  have integrable': "\<beta> absolutely_integrable_on
      (boundary_transition i j ` boundary_overlap i j)"
    using integrable by (simp add: boundary_transition_image[OF i j])
  have "integral (boundary_overlap i j) \<alpha> =
      integral (boundary_transition i j ` boundary_overlap i j) \<beta>"
    by (rule oriented_chart_overlap_integral
      [OF measurable boundary_transition_differentiable[OF i j]
        boundary_transition_inj[OF i j] positive_boundary_transition[OF i j]
        integrable' compatible])
  then show ?thesis
    by (simp add: boundary_transition_image[OF i j])
qed

lemma boundary_chart_integral_localized:
  assumes i: "i \<in> I"
    and localized: "\<And>p. p \<in> boundary_carrier \<Longrightarrow> \<rho> p \<noteq> 0 \<Longrightarrow> p \<in> D i \<inter> D j"
  shows "integral (halfspace_face (C i)) (weight_boundary_coeff \<rho> \<alpha> i) =
    integral (boundary_overlap i j) (weight_boundary_coeff \<rho> \<alpha> i)"
proof -
  let ?E = "halfspace_face (C i)"
  have zero: "weight_boundary_coeff \<rho> \<alpha> i y = 0"
    if "y \<in> ?E" "y \<notin> boundary_overlap i j" for y
  proof -
    let ?p = "from_chart i (0,y)"
    have xi: "(0,y) \<in> C i"
      using that by (simp add: halfspace_face_def)
    then have "?p \<in> D i"
      using halfspace_chart.inverse_image[OF chart[OF i]] by auto
    have pB: "?p \<in> boundary_carrier"
      using boundary_chart_classify[OF i \<open>?p \<in> D i\<close>]
        halfspace_chart.from_to[OF chart[OF i] xi]
      by simp
    have "?p \<notin> D j"
      using that by (simp add: boundary_overlap_def)
    then have "\<rho> ?p = 0"
      using localized[OF pB] by auto
    then show ?thesis
      by (simp add: weight_boundary_coeff_def)
  qed
  have subset: "boundary_overlap i j \<subseteq> ?E"
    by (auto simp: boundary_overlap_def)
  have "integral ?E (weight_boundary_coeff \<rho> \<alpha> i) =
    integral ?E (\<lambda>y. if y \<in> boundary_overlap i j
      then weight_boundary_coeff \<rho> \<alpha> i y else 0)"
    by (rule integral_cong) (use zero in auto)
  also have "\<dots> = integral (boundary_overlap i j) (weight_boundary_coeff \<rho> \<alpha> i)"
    using subset by (simp add: integral_restrict_Int inf.absorb1)
  finally show ?thesis .
qed

lemma boundary_localized_chart_integral_eq:
  assumes i: "i \<in> I" and j: "j \<in> I"
    and compatible: "boundary_top_coeff_compatible \<alpha>"
    and localized: "\<And>p. p \<in> boundary_carrier \<Longrightarrow> \<rho> p \<noteq> 0 \<Longrightarrow> p \<in> D i \<inter> D j"
    and integrable: "weight_boundary_coeff \<rho> \<alpha> j
      absolutely_integrable_on boundary_overlap j i"
  shows "integral (halfspace_face (C i)) (weight_boundary_coeff \<rho> \<alpha> i) =
    integral (halfspace_face (C j)) (weight_boundary_coeff \<rho> \<alpha> j)"
proof -
  have "boundary_top_coeff_compatible (weight_boundary_coeff \<rho> \<alpha>)"
    by (rule weight_boundary_coeff_compatible[OF compatible])
  with i j have coeff: "\<And>y. y \<in> boundary_overlap i j \<Longrightarrow> weight_boundary_coeff \<rho> \<alpha> i y =
      pull_top (boundary_transition i j) (weight_boundary_coeff \<rho> \<alpha> j) y"
    by (auto simp: boundary_top_coeff_compatible_def)
  have localized': "\<And>p. p \<in> boundary_carrier \<Longrightarrow> \<rho> p \<noteq> 0 \<Longrightarrow> p \<in> D j \<inter> D i"
    using localized by auto
  have "integral (halfspace_face (C i)) (weight_boundary_coeff \<rho> \<alpha> i) =
      integral (boundary_overlap i j) (weight_boundary_coeff \<rho> \<alpha> i)"
    by (rule boundary_chart_integral_localized[OF i localized])
  also have "\<dots> = integral (boundary_overlap j i) (weight_boundary_coeff \<rho> \<alpha> j)"
    by (rule boundary_overlap_integral[OF i j integrable coeff])
  also have "\<dots> = integral (halfspace_face (C j)) (weight_boundary_coeff \<rho> \<alpha> j)"
    by (rule boundary_chart_integral_localized[OF j localized', symmetric])
  finally show ?thesis .
qed

lemma boundary_chart_integral_localized_form:
  assumes compatible: "boundary_top_coeff_compatible \<alpha>"
    and i: "i \<in> I"
    and localized: "\<And>p. p \<in> boundary_form_support \<alpha> \<Longrightarrow> \<rho> p \<noteq> 0 \<Longrightarrow> p \<in> D j"
  shows "integral (halfspace_face (C i)) (weight_boundary_coeff \<rho> \<alpha> i) =
    integral (boundary_overlap i j) (weight_boundary_coeff \<rho> \<alpha> i)"
proof -
  let ?E = "halfspace_face (C i)"
  have zero: "weight_boundary_coeff \<rho> \<alpha> i y = 0"
    if "y \<in> ?E" "y \<notin> boundary_overlap i j" for y
  proof -
    let ?p = "from_chart i (0,y)"
    have xi: "(0,y) \<in> C i"
      using that by (simp add: halfspace_face_def)
    then have "?p \<in> D i"
      using halfspace_chart.inverse_image[OF chart[OF i]] by auto
    have pB: "?p \<in> boundary_carrier"
      using boundary_chart_classify[OF i \<open>?p \<in> D i\<close>]
        halfspace_chart.from_to[OF chart[OF i] xi]
      by simp
    have py: "snd (to_chart i ?p) = y"
      using halfspace_chart.from_to[OF chart[OF i] xi] by simp
    have "?p \<notin> D j"
      using that by (simp add: boundary_overlap_def)
    show ?thesis
    proof (cases "\<alpha> i y = 0")
      case True
      then show ?thesis
        by (simp add: weight_boundary_coeff_def)
    next
      case False
      have supp: "?p \<in> boundary_form_support \<alpha>"
        using boundary_form_support_chart[OF compatible i]
          pB \<open>?p \<in> D i\<close> py False by auto
      have "\<rho> ?p = 0"
        using localized[OF supp] \<open>?p \<notin> D j\<close> by auto
      then show ?thesis
        by (simp add: weight_boundary_coeff_def)
    qed
  qed
  have subset: "boundary_overlap i j \<subseteq> ?E"
    by (auto simp: boundary_overlap_def)
  have "integral ?E (weight_boundary_coeff \<rho> \<alpha> i) =
    integral ?E (\<lambda>y. if y \<in> boundary_overlap i j
      then weight_boundary_coeff \<rho> \<alpha> i y else 0)"
    by (rule integral_cong) (use zero in auto)
  also have "\<dots> = integral (boundary_overlap i j) (weight_boundary_coeff \<rho> \<alpha> i)"
    using subset by (simp add: integral_restrict_Int inf.absorb1)
  finally show ?thesis .
qed

lemma boundary_localized_chart_integral_eq_form:
  assumes i: "i \<in> I" and j: "j \<in> I"
    and compatible: "boundary_top_coeff_compatible \<alpha>"
    and localized: "\<And>p. p \<in> boundary_form_support \<alpha> \<Longrightarrow> \<rho> p \<noteq> 0 \<Longrightarrow> p \<in> D i \<inter> D j"
    and integrable: "weight_boundary_coeff \<rho> \<alpha> j
      absolutely_integrable_on boundary_overlap j i"
  shows "integral (halfspace_face (C i)) (weight_boundary_coeff \<rho> \<alpha> i) =
    integral (halfspace_face (C j)) (weight_boundary_coeff \<rho> \<alpha> j)"
proof -
  have "boundary_top_coeff_compatible (weight_boundary_coeff \<rho> \<alpha>)"
    by (rule weight_boundary_coeff_compatible[OF compatible])
  with i j have coeff: "\<And>y. y \<in> boundary_overlap i j \<Longrightarrow> weight_boundary_coeff \<rho> \<alpha> i y =
      pull_top (boundary_transition i j) (weight_boundary_coeff \<rho> \<alpha> j) y"
    by (auto simp: boundary_top_coeff_compatible_def)
  have loc_i: "\<And>p. p \<in> boundary_form_support \<alpha> \<Longrightarrow> \<rho> p \<noteq> 0 \<Longrightarrow> p \<in> D j"
    using localized by auto
  have loc_j: "\<And>p. p \<in> boundary_form_support \<alpha> \<Longrightarrow> \<rho> p \<noteq> 0 \<Longrightarrow> p \<in> D i"
    using localized by auto
  have "integral (halfspace_face (C i)) (weight_boundary_coeff \<rho> \<alpha> i) =
      integral (boundary_overlap i j) (weight_boundary_coeff \<rho> \<alpha> i)"
    by (rule boundary_chart_integral_localized_form[OF compatible i loc_i])
  also have "\<dots> = integral (boundary_overlap j i) (weight_boundary_coeff \<rho> \<alpha> j)"
    by (rule boundary_overlap_integral[OF i j integrable coeff])
  also have "\<dots> = integral (halfspace_face (C j)) (weight_boundary_coeff \<rho> \<alpha> j)"
    by (rule boundary_chart_integral_localized_form
      [OF compatible j loc_j, symmetric])
  finally show ?thesis .
qed

lemma weight_boundary_coeff_partition:
  assumes "i \<in> I"
    and y: "y \<in> halfspace_face (C i)"
    and compatible: "boundary_top_coeff_compatible \<alpha>"
    and unity: "\<And>p. p \<in> boundary_form_support \<alpha> \<Longrightarrow> (\<Sum>j\<in>J. \<psi> j p) = 1"
  shows "weight_boundary_coeff \<rho> \<alpha> i y =
    (\<Sum>j\<in>J. weight_boundary_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> i y)"
proof -
  let ?p = "from_chart i (0,y)"
  have homeo: "homeomorphism (boundary_carrier \<inter> D i) (halfspace_face (C i))
      (\<lambda>p. snd (to_chart i p)) (\<lambda>z. from_chart i (0,z))"
    by (rule boundary_restricted_homeomorphism[OF \<open>i \<in> I\<close>])
  have p: "?p \<in> boundary_carrier \<inter> D i"
    using homeomorphism_image2[OF homeo] y by auto
  have py: "snd (to_chart i ?p) = y"
    by (rule homeomorphism_apply2[OF homeo y])
  show ?thesis
  proof (cases "\<alpha> i y = 0")
    case True
    then show ?thesis
      by (simp add: weight_boundary_coeff_def)
  next
    case False
    have "?p \<in> boundary_form_support \<alpha>"
      using boundary_form_support_chart[OF compatible \<open>i \<in> I\<close> p]
        py False by simp
    then have "(\<Sum>j\<in>J. \<psi> j ?p) = 1"
      by (rule unity)
    then show ?thesis
      by (simp add: weight_boundary_coeff_def sum_distrib_left[symmetric]
        sum_distrib_right[symmetric] algebra_simps)
  qed
qed

lemma boundary_chart_integral_partition:
  assumes "i \<in> I" and "finite J"
    and compatible: "boundary_top_coeff_compatible \<alpha>"
    and unity: "\<And>p. p \<in> boundary_form_support \<alpha> \<Longrightarrow> (\<Sum>j\<in>J. \<psi> j p) = 1"
    and integrable: "\<And>j. j \<in> J \<Longrightarrow> weight_boundary_coeff (\<lambda>p. \<rho> p * \<psi> j p)
        \<alpha> i integrable_on halfspace_face (C i)"
  shows "integral (halfspace_face (C i)) (weight_boundary_coeff \<rho> \<alpha> i) =
    (\<Sum>j\<in>J. integral (halfspace_face (C i)) (weight_boundary_coeff
        (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> i))"
proof -
  have "integral (halfspace_face (C i)) (weight_boundary_coeff \<rho> \<alpha> i) =
    integral (halfspace_face (C i)) (\<lambda>y. \<Sum>j\<in>J.
        weight_boundary_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> i y)"
    by (rule integral_cong)
       (use weight_boundary_coeff_partition
         [OF \<open>i \<in> I\<close> _ compatible unity] in auto)
  also have "\<dots> = (\<Sum>j\<in>J. integral (halfspace_face (C i)) (weight_boundary_coeff
        (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> i))"
    by (rule integral_sum[OF \<open>finite J\<close> integrable])
  finally show ?thesis .
qed

definition boundary_chart_partition_integral ::
    "('i \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow> ('i \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> 'i set \<Rightarrow> real"
  where "boundary_chart_partition_integral \<alpha> \<phi> F =
    (\<Sum>i\<in>F. integral (halfspace_face (C i)) (weight_boundary_coeff (\<phi> i) \<alpha> i))"

theorem boundary_chart_partition_integral_independent:
  assumes compatible: "boundary_top_coeff_compatible \<alpha>"
    and "finite F" and "finite G"
    and F: "F \<subseteq> I" and G: "G \<subseteq> I"
    and unityF: "\<And>p. p \<in> boundary_form_support \<alpha> \<Longrightarrow> (\<Sum>i\<in>F. \<phi> i p) = 1"
    and unityG: "\<And>p. p \<in> boundary_form_support \<alpha> \<Longrightarrow> (\<Sum>j\<in>G. \<psi> j p) = 1"
    and supportF: "\<And>i p. i \<in> F \<Longrightarrow> p \<in> boundary_carrier \<Longrightarrow> \<phi> i p \<noteq> 0 \<Longrightarrow> p \<in> D i"
    and supportG: "\<And>j p. j \<in> G \<Longrightarrow> p \<in> boundary_carrier \<Longrightarrow> \<psi> j p \<noteq> 0 \<Longrightarrow> p \<in> D j"
    and integrableF: "\<And>i j. i \<in> F \<Longrightarrow> j \<in> G \<Longrightarrow> weight_boundary_coeff
        (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> i absolutely_integrable_on halfspace_face (C i)"
    and integrableG: "\<And>i j. i \<in> F \<Longrightarrow> j \<in> G \<Longrightarrow> weight_boundary_coeff
        (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j absolutely_integrable_on halfspace_face (C j)"
  shows "boundary_chart_partition_integral \<alpha> \<phi> F =
    boundary_chart_partition_integral \<alpha> \<psi> G"
proof -
  have local: "integral (halfspace_face (C i)) (weight_boundary_coeff
        (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> i) = integral (halfspace_face (C j))
      (weight_boundary_coeff (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j)"
    if ii: "i \<in> F" and jj: "j \<in> G" for i j
  proof -
    have loc: "\<And>p. p \<in> boundary_carrier \<Longrightarrow> \<phi> i p * \<psi> j p \<noteq> 0 \<Longrightarrow> p \<in> D i \<inter> D j"
      using supportF[OF ii] supportG[OF jj] by auto
    have measurable: "boundary_overlap j i \<in> sets lebesgue"
      using boundary_overlap_open[OF subsetD[OF G jj]
        subsetD[OF F ii]]
      by (metis borel_open sets_lborel sets_completionI_sets)
    have subset: "boundary_overlap j i \<subseteq> halfspace_face (C j)"
      by (auto simp: boundary_overlap_def)
    have abs_overlap: "weight_boundary_coeff
        (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j absolutely_integrable_on boundary_overlap j i"
      using set_integrable_subset
        [OF integrableG[OF that] measurable subset] .
    show ?thesis
      by (rule boundary_localized_chart_integral_eq
        [OF subsetD[OF F ii] subsetD[OF G jj] compatible loc abs_overlap])
  qed
  have intF: "weight_boundary_coeff
      (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> i integrable_on halfspace_face (C i)"
    if "i \<in> F" "j \<in> G" for i j
    using integrableF[OF that]
    by (simp add: absolutely_integrable_on_def)
  have intG: "weight_boundary_coeff
      (\<lambda>p. \<psi> j p * \<phi> i p) \<alpha> j integrable_on halfspace_face (C j)"
    if "i \<in> F" "j \<in> G" for i j
  proof -
    have eq: "weight_boundary_coeff (\<lambda>p. \<psi> j p * \<phi> i p) \<alpha> j =
        weight_boundary_coeff (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j"
      by (simp add: weight_boundary_coeff_def mult.commute)
    show ?thesis
      unfolding eq using integrableG[OF that]
      by (simp add: absolutely_integrable_on_def)
  qed
  have left: "boundary_chart_partition_integral \<alpha> \<phi> F =
    (\<Sum>i\<in>F. \<Sum>j\<in>G. integral (halfspace_face (C i)) (weight_boundary_coeff
          (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> i))"
    unfolding boundary_chart_partition_integral_def
    by (rule sum.cong[OF refl])
       (use F \<open>finite G\<close> compatible unityG intF in
        \<open>auto intro: boundary_chart_integral_partition\<close>)
  have right: "boundary_chart_partition_integral \<alpha> \<psi> G =
    (\<Sum>j\<in>G. \<Sum>i\<in>F. integral (halfspace_face (C j)) (weight_boundary_coeff
          (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j))"
  proof -
    have "boundary_chart_partition_integral \<alpha> \<psi> G =
      (\<Sum>j\<in>G. \<Sum>i\<in>F. integral (halfspace_face (C j)) (weight_boundary_coeff
            (\<lambda>p. \<psi> j p * \<phi> i p) \<alpha> j))"
      unfolding boundary_chart_partition_integral_def
      by (rule sum.cong[OF refl])
         (use G \<open>finite F\<close> compatible unityF intG in
          \<open>auto intro: boundary_chart_integral_partition\<close>)
    also have "\<dots> = (\<Sum>j\<in>G. \<Sum>i\<in>F. integral (halfspace_face (C j))
          (weight_boundary_coeff (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j))"
      by (simp add: weight_boundary_coeff_def mult.commute)
    finally show ?thesis .
  qed
  have "(\<Sum>i\<in>F. \<Sum>j\<in>G. integral (halfspace_face (C i)) (weight_boundary_coeff
          (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> i)) =
    (\<Sum>i\<in>F. \<Sum>j\<in>G. integral (halfspace_face (C j)) (weight_boundary_coeff
          (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j))"
    by (rule sum.cong[OF refl], rule sum.cong[OF refl])
       (use local in auto)
  also have "\<dots> = (\<Sum>j\<in>G. \<Sum>i\<in>F. integral (halfspace_face (C j))
        (weight_boundary_coeff (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j))"
    by (rule sum.swap)
  finally show ?thesis using left right by simp
qed

definition admissible_boundary_partition ::
    "('i \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow> ('i \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> 'i set \<Rightarrow> bool"
  where "admissible_boundary_partition \<alpha> \<phi> F \<longleftrightarrow>
    finite F \<and> F \<subseteq> I \<and> (\<forall>p\<in>boundary_form_support \<alpha>. (\<Sum>i\<in>F. \<phi> i p) = 1) \<and>
    (\<forall>i\<in>F. continuous_on boundary_carrier (\<phi> i) \<and> (\<exists>L. closed L \<and>
        {p\<in>boundary_carrier. \<phi> i p \<noteq> 0} \<subseteq> L \<and> L \<subseteq> boundary_carrier \<inter> D i))"

theorem boundary_partition_integral_independent_admissible:
  assumes compatible: "boundary_top_coeff_compatible \<alpha>"
    and "compact K"
    and support: "boundary_form_support \<alpha> \<subseteq> K"
    and coeff_cont: "\<And>i. i \<in> I \<Longrightarrow> continuous_on (halfspace_face (C i)) (\<alpha> i)"
    and \<phi>: "admissible_boundary_partition \<alpha> \<phi> F"
    and \<psi>: "admissible_boundary_partition \<alpha> \<psi> G"
  shows "boundary_chart_partition_integral \<alpha> \<phi> F =
    boundary_chart_partition_integral \<alpha> \<psi> G"
proof (rule boundary_chart_partition_integral_independent[OF compatible])
  show "finite F" and "finite G"
    using \<phi> \<psi> by (auto simp: admissible_boundary_partition_def)
  show "F \<subseteq> I" and "G \<subseteq> I"
    using \<phi> \<psi> by (auto simp: admissible_boundary_partition_def)
  show "\<And>p. p \<in> boundary_form_support \<alpha> \<Longrightarrow> (\<Sum>i\<in>F. \<phi> i p) = 1"
    using \<phi> by (auto simp: admissible_boundary_partition_def)
  show "\<And>p. p \<in> boundary_form_support \<alpha> \<Longrightarrow> (\<Sum>j\<in>G. \<psi> j p) = 1"
    using \<psi> by (auto simp: admissible_boundary_partition_def)
  show "\<And>i p. i \<in> F \<Longrightarrow> p \<in> boundary_carrier \<Longrightarrow> \<phi> i p \<noteq> 0 \<Longrightarrow> p \<in> D i"
    using \<phi> unfolding admissible_boundary_partition_def by blast
  show "\<And>j p. j \<in> G \<Longrightarrow> p \<in> boundary_carrier \<Longrightarrow> \<psi> j p \<noteq> 0 \<Longrightarrow> p \<in> D j"
    using \<psi> unfolding admissible_boundary_partition_def by blast
  fix i j
  assume "i \<in> F" and "j \<in> G"
  obtain L where "closed L"
    and weight_support: "{p\<in>boundary_carrier. \<phi> i p \<noteq> 0} \<subseteq> L"
    and chart_support: "L \<subseteq> boundary_carrier \<inter> D i"
    and cont_\<phi>: "continuous_on boundary_carrier (\<phi> i)"
    using \<phi> \<open>i \<in> F\<close>
    by (auto simp: admissible_boundary_partition_def)
  obtain N where "closed N"
    and second_support: "{p\<in>boundary_carrier. \<psi> j p \<noteq> 0} \<subseteq> N"
    and second_chart: "N \<subseteq> boundary_carrier \<inter> D j"
    and cont_\<psi>: "continuous_on boundary_carrier (\<psi> j)"
    using \<psi> \<open>j \<in> G\<close>
    by (auto simp: admissible_boundary_partition_def)
  have closedLN: "closed (L \<inter> N)"
    by (rule closed_Int[OF \<open>closed L\<close> \<open>closed N\<close>])
  have supportLN: "{p\<in>boundary_carrier. \<phi> i p * \<psi> j p \<noteq> 0} \<subseteq> L \<inter> N"
    using weight_support second_support by auto
  have cont: "continuous_on boundary_carrier (\<lambda>p. \<phi> i p * \<psi> j p)"
    using cont_\<phi> cont_\<psi> by (auto intro!: continuous_intros)
  have local_i: "K \<inter> (L \<inter> N) \<subseteq> boundary_carrier \<inter> D i"
    using chart_support by auto
  have local_j: "K \<inter> (L \<inter> N) \<subseteq> boundary_carrier \<inter> D j"
    using second_chart by auto
  have "i \<in> I"
    using \<phi> \<open>i \<in> F\<close> by (auto simp: admissible_boundary_partition_def)
  have "j \<in> I"
    using \<psi> \<open>j \<in> G\<close> by (auto simp: admissible_boundary_partition_def)
  show "weight_boundary_coeff
      (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> i absolutely_integrable_on halfspace_face (C i)"
    by (rule boundary_weight_absolutely_integrable
      [OF compatible \<open>i \<in> I\<close> \<open>compact K\<close> support closedLN supportLN
        local_i cont coeff_cont[OF \<open>i \<in> I\<close>]])
  show "weight_boundary_coeff
      (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j absolutely_integrable_on halfspace_face (C j)"
    by (rule boundary_weight_absolutely_integrable
      [OF compatible \<open>j \<in> I\<close> \<open>compact K\<close> support closedLN supportLN
        local_j cont coeff_cont[OF \<open>j \<in> I\<close>]])
qed

definition integral_boundary_top :: "('i \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow> real"
  where "integral_boundary_top \<alpha> =
    (SOME z. \<exists>\<phi> F. admissible_boundary_partition \<alpha> \<phi> F \<and>
      z = boundary_chart_partition_integral \<alpha> \<phi> F)"

theorem integral_boundary_top_eq_partition:
  assumes compatible: "boundary_top_coeff_compatible \<alpha>"
    and "compact K"
    and support: "boundary_form_support \<alpha> \<subseteq> K"
    and coeff_cont: "\<And>i. i \<in> I \<Longrightarrow> continuous_on (halfspace_face (C i)) (\<alpha> i)"
    and partition: "admissible_boundary_partition \<alpha> \<phi> F"
  shows "integral_boundary_top \<alpha> = boundary_chart_partition_integral \<alpha> \<phi> F"
proof -
  let ?P = "\<lambda>z. \<exists>\<psi> G. admissible_boundary_partition \<alpha> \<psi> G \<and> z =
      boundary_chart_partition_integral \<alpha> \<psi> G"
  have "\<exists>z. ?P z"
    using partition by blast
  then have "?P (SOME z. ?P z)"
    by (rule someI_ex)
  then obtain \<psi> G where \<psi>: "admissible_boundary_partition \<alpha> \<psi> G"
    and eq: "(SOME z. ?P z) = boundary_chart_partition_integral \<alpha> \<psi> G"
    by blast
  show ?thesis
    unfolding integral_boundary_top_def
    using eq boundary_partition_integral_independent_admissible
      [OF compatible \<open>compact K\<close> support coeff_cont \<psi> partition]
    by simp
qed

theorem integral_boundary_top_local_chart:
  assumes i: "i \<in> I"
    and compatible: "boundary_top_coeff_compatible \<alpha>"
    and "compact K"
    and Kchart: "K \<subseteq> boundary_carrier \<inter> D i"
    and support: "boundary_form_support \<alpha> \<subseteq> K"
    and coeff_cont: "\<And>j. j \<in> I \<Longrightarrow> continuous_on (halfspace_face (C j)) (\<alpha> j)"
    and partition: "admissible_boundary_partition \<alpha> \<phi> F"
  shows "integral_boundary_top \<alpha> = integral (halfspace_face (C i)) (\<alpha> i)"
proof -
  have "finite F"
    and "F \<subseteq> I"
    and unity: "\<And>p. p \<in> boundary_form_support \<alpha> \<Longrightarrow> (\<Sum>j\<in>F. \<phi> j p) = 1"
    using partition by (auto simp: admissible_boundary_partition_def)
  have int_i: "weight_boundary_coeff (\<phi> j) \<alpha> i
      absolutely_integrable_on halfspace_face (C i)"
    if "j \<in> F" for j
  proof -
    obtain L where "closed L"
      and weight_support: "{p\<in>boundary_carrier. \<phi> j p \<noteq> 0} \<subseteq> L"
      and cont: "continuous_on boundary_carrier (\<phi> j)"
      using partition \<open>j \<in> F\<close>
      by (auto simp: admissible_boundary_partition_def)
    have local: "K \<inter> L \<subseteq> boundary_carrier \<inter> D i"
      using Kchart by auto
    show ?thesis
      by (rule boundary_weight_absolutely_integrable
        [OF compatible i \<open>compact K\<close> support \<open>closed L\<close>
          weight_support local cont coeff_cont[OF i]])
  qed
  have local: "integral (halfspace_face (C j))
      (weight_boundary_coeff (\<phi> j) \<alpha> j) =
    integral (halfspace_face (C i)) (weight_boundary_coeff (\<phi> j) \<alpha> i)"
    if jj: "j \<in> F" for j
  proof -
    obtain L where L: "closed L"
      "{p\<in>boundary_carrier. \<phi> j p \<noteq> 0} \<subseteq> L"
      "L \<subseteq> boundary_carrier \<inter> D j"
      using partition jj
      by (auto simp: admissible_boundary_partition_def)
    have loc: "\<And>p. p \<in> boundary_form_support \<alpha> \<Longrightarrow> \<phi> j p \<noteq> 0 \<Longrightarrow> p \<in> D j \<inter> D i"
      using L support Kchart
      by (auto simp: boundary_form_support_def)
    have measurable: "boundary_overlap i j \<in> sets lebesgue"
      using boundary_overlap_open[OF i subsetD[OF \<open>F \<subseteq> I\<close> jj]]
      by (metis borel_open sets_lborel sets_completionI_sets)
    have subset: "boundary_overlap i j \<subseteq> halfspace_face (C i)"
      by (auto simp: boundary_overlap_def)
    have int_overlap: "weight_boundary_coeff
        (\<phi> j) \<alpha> i absolutely_integrable_on boundary_overlap i j"
      by (rule set_integrable_subset[OF int_i[OF jj] measurable subset])
    show ?thesis
      by (rule boundary_localized_chart_integral_eq_form
        [OF subsetD[OF \<open>F \<subseteq> I\<close> jj] i compatible loc int_overlap])
  qed
  have expansion: "integral (halfspace_face (C i)) (\<alpha> i) =
      (\<Sum>j\<in>F. integral (halfspace_face (C i)) (weight_boundary_coeff (\<phi> j) \<alpha> i))"
  proof -
    have int: "weight_boundary_coeff
      (\<lambda>p. (1::real) * \<phi> j p) \<alpha> i integrable_on halfspace_face (C i)"
      if "j \<in> F" for j
      using int_i[OF that]
      by (simp add: absolutely_integrable_on_def)
    have eq: "weight_boundary_coeff (\<lambda>_. 1) \<alpha> i = \<alpha> i"
      by (rule ext) (simp add: weight_boundary_coeff_def)
    have "integral (halfspace_face (C i)) (weight_boundary_coeff (\<lambda>_. 1) \<alpha> i) =
    (\<Sum>j\<in>F. integral (halfspace_face (C i)) (weight_boundary_coeff
        (\<lambda>p. (1::real) * \<phi> j p) \<alpha> i))"
      by (rule boundary_chart_integral_partition
        [OF i \<open>finite F\<close> compatible unity int])
    then show ?thesis
      by (simp add: eq weight_boundary_coeff_def)
  qed
  have "integral_boundary_top \<alpha> = boundary_chart_partition_integral \<alpha> \<phi> F"
    by (rule integral_boundary_top_eq_partition
      [OF compatible \<open>compact K\<close> support coeff_cont partition])
  also have "\<dots> =
      (\<Sum>j\<in>F. integral (halfspace_face (C i)) (weight_boundary_coeff (\<phi> j) \<alpha> i))"
    unfolding boundary_chart_partition_integral_def
    by (rule sum.cong[OF refl]) (use local in auto)
  also have "\<dots> = integral (halfspace_face (C i)) (\<alpha> i)"
    using expansion by simp
  finally show ?thesis .
qed

theorem boundary_single_chart_integral_independent:
  assumes "i \<in> I" and j: "j \<in> I"
    and compatible: "boundary_top_coeff_compatible \<alpha>"
    and "compact K_i"
    and K_i_chart: "K_i \<subseteq> boundary_carrier \<inter> D i"
    and support_i: "boundary_form_support \<alpha> \<subseteq> K_i"
    and "compact K_j"
    and K_j_chart: "K_j \<subseteq> boundary_carrier \<inter> D j"
    and support_j: "boundary_form_support \<alpha> \<subseteq> K_j"
    and cont_j: "continuous_on (halfspace_face (C j)) (\<alpha> j)"
  shows "integral (halfspace_face (C i)) (\<alpha> i) =
    integral (halfspace_face (C j)) (\<alpha> j)"
proof -
  have localized: "\<And>p. p \<in> boundary_form_support \<alpha> \<Longrightarrow>
      (1::real) \<noteq> 0 \<Longrightarrow> p \<in> D i \<inter> D j"
    using K_i_chart support_i K_j_chart support_j by auto
  have int_j: "\<alpha> j absolutely_integrable_on halfspace_face (C j)"
    by (rule boundary_chart_coeff_absolutely_integrable
      [OF compatible j \<open>compact K_j\<close> K_j_chart support_j cont_j])
  have measurable: "boundary_overlap j i \<in> sets lebesgue"
    using boundary_overlap_open[OF j \<open>i \<in> I\<close>]
    by (metis borel_open sets_lborel sets_completionI_sets)
  have "boundary_overlap j i \<subseteq> halfspace_face (C j)"
    by (auto simp: boundary_overlap_def)
  with int_j measurable
  have int_overlap: "\<alpha> j absolutely_integrable_on boundary_overlap j i"
    by (rule set_integrable_subset)
  have weight_eq: "\<And>k. weight_boundary_coeff (\<lambda>_. 1) \<alpha> k = \<alpha> k"
    by (rule ext) (simp add: weight_boundary_coeff_def)
  have "weight_boundary_coeff
      (\<lambda>_. 1) \<alpha> j absolutely_integrable_on boundary_overlap j i"
    using int_overlap by (simp only: weight_eq)
  with \<open>i \<in> I\<close> j compatible localized have "integral (halfspace_face (C i))
      (weight_boundary_coeff (\<lambda>_. 1) \<alpha> i) =
    integral (halfspace_face (C j)) (weight_boundary_coeff (\<lambda>_. 1) \<alpha> j)"
    by (rule boundary_localized_chart_integral_eq_form)
  then show ?thesis
    by (simp only: weight_eq)
qed

definition admissible_boundary_single_chart ::
    "('i \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow> 'i \<Rightarrow> 'a set \<Rightarrow> bool"
  where "admissible_boundary_single_chart \<alpha> i K \<longleftrightarrow> i \<in> I \<and> compact K \<and>
    K \<subseteq> boundary_carrier \<inter> D i \<and> boundary_form_support \<alpha> \<subseteq> K"

definition integral_boundary_single_top :: "('i \<Rightarrow> 'e \<Rightarrow> real) \<Rightarrow> real"
  where "integral_boundary_single_top \<alpha> =
    (if \<exists>i K. admissible_boundary_single_chart \<alpha> i K
      then (SOME z. \<exists>i K. admissible_boundary_single_chart \<alpha> i K \<and>
        z = integral (halfspace_face (C i)) (\<alpha> i)) else 0)"

theorem integral_boundary_single_top_local_chart:
  assumes chart_i: "admissible_boundary_single_chart \<alpha> i K"
    and compatible: "boundary_top_coeff_compatible \<alpha>"
    and coeff_cont: "\<And>j. j \<in> I \<Longrightarrow> continuous_on (halfspace_face (C j)) (\<alpha> j)"
  shows "integral_boundary_single_top \<alpha> = integral (halfspace_face (C i)) (\<alpha> i)"
proof -
  let ?P = "\<lambda>z. \<exists>j L. admissible_boundary_single_chart \<alpha> j L \<and> z =
      integral (halfspace_face (C j)) (\<alpha> j)"
  have ex: "\<exists>j K. admissible_boundary_single_chart \<alpha> j K"
    using chart_i by blast
  have "?P (SOME z. ?P z)"
    by (rule someI_ex) (use chart_i in blast)
  then obtain j L where chart_j: "admissible_boundary_single_chart \<alpha> j L"
    and eq: "(SOME z. ?P z) = integral (halfspace_face (C j)) (\<alpha> j)"
    by blast
  have "i \<in> I" and "compact K"
    and K_i_chart: "K \<subseteq> boundary_carrier \<inter> D i"
    and support_i: "boundary_form_support \<alpha> \<subseteq> K"
    using chart_i
    by (auto simp: admissible_boundary_single_chart_def)
  have "j \<in> I" and "compact L"
    and K_j_chart: "L \<subseteq> boundary_carrier \<inter> D j"
    and support_j: "boundary_form_support \<alpha> \<subseteq> L"
    using chart_j
    by (auto simp: admissible_boundary_single_chart_def)
  have "integral (halfspace_face (C j)) (\<alpha> j) =
      integral (halfspace_face (C i)) (\<alpha> i)"
    by (rule boundary_single_chart_integral_independent
      [OF \<open>j \<in> I\<close> \<open>i \<in> I\<close> compatible \<open>compact L\<close> K_j_chart support_j
        \<open>compact K\<close> K_i_chart support_i coeff_cont[OF \<open>i \<in> I\<close>]])
  with eq ex show ?thesis
    by (simp only: integral_boundary_single_top_def if_True)
qed

theorem integral_boundary_single_top_eq_partition:
  assumes chart_i: "admissible_boundary_single_chart \<alpha> i K"
    and compatible: "boundary_top_coeff_compatible \<alpha>"
    and coeff_cont: "\<And>j. j \<in> I \<Longrightarrow> continuous_on (halfspace_face (C j)) (\<alpha> j)"
    and partition: "admissible_boundary_partition \<alpha> \<phi> F"
  shows "integral_boundary_single_top \<alpha> = integral_boundary_top \<alpha>"
proof -
  have "i \<in> I" and "compact K"
    and Kchart: "K \<subseteq> boundary_carrier \<inter> D i"
    and support: "boundary_form_support \<alpha> \<subseteq> K"
    using chart_i
    by (auto simp: admissible_boundary_single_chart_def)
  have "integral_boundary_single_top \<alpha> =
      integral (halfspace_face (C i)) (\<alpha> i)"
    by (rule integral_boundary_single_top_local_chart
      [OF chart_i compatible coeff_cont])
  moreover have "integral_boundary_top \<alpha> = integral (halfspace_face (C i)) (\<alpha> i)"
    by (rule integral_boundary_top_local_chart
      [OF \<open>i \<in> I\<close> compatible \<open>compact K\<close> Kchart support coeff_cont partition])
  ultimately show ?thesis
    by simp
qed

lemma boundary_single_chart_lborel_eq_integral:
  assumes chart_i: "admissible_boundary_single_chart \<alpha> i K"
    and compatible: "boundary_top_coeff_compatible \<alpha>"
    and continuous: "continuous_on (halfspace_face (C i)) (\<alpha> i)"
  shows "(LINT y : halfspace_face (C i) | lborel. \<alpha> i y) =
    integral (halfspace_face (C i)) (\<alpha> i)"
proof -
  have "i \<in> I" and "compact K"
    and Kchart: "K \<subseteq> boundary_carrier \<inter> D i"
    and support: "boundary_form_support \<alpha> \<subseteq> K"
    using chart_i
    by (auto simp: admissible_boundary_single_chart_def)
  have abs_i: "\<alpha> i absolutely_integrable_on halfspace_face (C i)"
    by (rule boundary_chart_coeff_absolutely_integrable
      [OF compatible \<open>i \<in> I\<close> \<open>compact K\<close> Kchart support continuous])
  have "open (halfspace_face (C i))"
    by (rule halfspace_face_open)
       (rule halfspace_chart.open_C[OF chart[OF \<open>i \<in> I\<close>]])
  then have face_borel: "halfspace_face (C i) \<in> sets borel"
    by (rule borel_open)
  have "(\<lambda>y. indicator
      (halfspace_face (C i)) y *\<^sub>R \<alpha> i y) \<in> borel_measurable lborel"
    using borel_measurable_continuous_on_indicator
      [OF face_borel continuous]
    by (simp add: sets_lborel)
  with abs_i have lborel_int: "set_integrable lborel (halfspace_face (C i)) (\<alpha> i)"
    by (simp add: absolutely_integrable_on_def
      set_integrable_def integrable_completion)
  show ?thesis
    by (rule set_borel_integral_eq_integral[OF lborel_int])
qed

lemma integral_boundary_single_top_zero_coeff:
  "integral_boundary_single_top (\<lambda>j y. 0) = 0"
proof (cases "\<exists>i K. admissible_boundary_single_chart (\<lambda>j y. 0) i K")
  case False
  then show ?thesis
    by (simp only: integral_boundary_single_top_def if_False)
next
  case True
  let ?P = "\<lambda>z. \<exists>i K. admissible_boundary_single_chart (\<lambda>j y. 0) i K \<and> z =
      integral (halfspace_face (C i)) ((\<lambda>j y. 0) i)"
  have "\<exists>z. ?P z"
    using True by blast
  then have "?P (SOME z. ?P z)"
    by (rule someI_ex)
  then have eq: "(SOME z. ?P z) = 0"
    by auto
  show ?thesis
    unfolding integral_boundary_single_top_def
    using True eq by simp
qed

lemma integral_boundary_top_zero_coeff:
  "integral_boundary_top (\<lambda>j y. 0) = 0"
proof -
  have compatible: "boundary_top_coeff_compatible (\<lambda>j y. 0)"
    by (simp add: boundary_top_coeff_compatible_def pull_top_def)
  have support: "boundary_form_support (\<lambda>j y. 0) \<subseteq> {}"
    by (simp add: boundary_form_support_def)
  have continuous: "\<And>j. j \<in> I \<Longrightarrow>
      continuous_on (halfspace_face (C j)) ((\<lambda>j y. 0) j)"
    by (intro continuous_intros)
  have "admissible_boundary_partition (\<lambda>j y. 0) (\<lambda>j p. 0) {}"
    by (simp add: admissible_boundary_partition_def boundary_form_support_def)
  with compatible compact_empty support continuous
  have "integral_boundary_top (\<lambda>j y. 0) =
      boundary_chart_partition_integral (\<lambda>j y. 0) (\<lambda>j p. 0) {}"
    by (rule integral_boundary_top_eq_partition)
  then show ?thesis
    by (simp add: boundary_chart_partition_integral_def)
qed

lemma boundary_zero_integrals_agree:
  "integral_boundary_single_top (\<lambda>j y. 0) = integral_boundary_top (\<lambda>j y. 0)"
  by (simp only: integral_boundary_single_top_zero_coeff
    integral_boundary_top_zero_coeff)

theorem integral_boundary_top_empty:
  assumes empty: "boundary_carrier = {}"
  shows "integral_boundary_top \<alpha> = 0"
proof -
  have compatible: "boundary_top_coeff_compatible \<alpha>"
  proof (unfold boundary_top_coeff_compatible_def, intro ballI)
    fix i j y
    assume "i \<in> I" and "j \<in> I"
      and y: "y \<in> boundary_overlap i j"
    have "boundary_overlap i j = {}"
      using boundary_overlap_image[OF \<open>i \<in> I\<close>]
      by (simp add: empty)
    with y show "\<alpha> i y = pull_top (boundary_transition i j) (\<alpha> j) y"
      by simp
  qed
  have support: "boundary_form_support \<alpha> \<subseteq> {}"
    by (simp add: boundary_form_support_def empty)
  have coeff_cont: "continuous_on (halfspace_face (C i)) (\<alpha> i)"
    if "i \<in> I" for i
  proof -
    have "halfspace_face (C i) = {}"
      using homeomorphism_image1
        [OF boundary_restricted_homeomorphism[OF that]]
      by (simp add: empty)
    then show ?thesis by simp
  qed
  have partition: "admissible_boundary_partition \<alpha> (\<lambda>_. \<lambda>_. 0) {}"
    by (simp add: admissible_boundary_partition_def
      boundary_form_support_def empty)
  have "integral_boundary_top \<alpha> =
      boundary_chart_partition_integral \<alpha> (\<lambda>_. \<lambda>_. 0) {}"
    by (rule integral_boundary_top_eq_partition
      [OF compatible _ support coeff_cont partition])
       simp
  then show ?thesis
    by (simp add: boundary_chart_partition_integral_def)
qed

end

end
