theory One_Dimensional_Manifold
  imports One_Dimensional_Atlas
    "HOL-Analysis.Change_Of_Vars"
    "HOL-Analysis.Higher_Differentiability_Multi"
    Smooth_Cutoff
begin

theorem oriented_real_integral_change_of_variables:
  fixes g :: "real \<Rightarrow> real"
    and g' :: "real \<Rightarrow> real \<Rightarrow> real"
    and \<alpha> \<beta> :: "real \<Rightarrow> real"
  assumes measurable: "S \<in> sets lebesgue"
    and derivative: "\<And>x. x \<in> S \<Longrightarrow> (g has_derivative g' x) (at x within S)"
    and "inj_on g S"
    and integrable: "\<beta> absolutely_integrable_on (g ` S)"
    and chart_sign: "\<epsilon>_j * \<epsilon>_j = 1"
    and oriented: "\<And>x. x \<in> S \<Longrightarrow> \<bar>eucl.det (g' x)\<bar> = \<epsilon>_i * \<epsilon>_j * eucl.det (g' x)"
    and compatible: "\<And>x. x \<in> S \<Longrightarrow> \<alpha> x = eucl.det (g' x) * \<beta> (g x)"
  shows "\<epsilon>_i * integral S \<alpha> = \<epsilon>_j * integral (g ` S) \<beta>"
proof -
  have change: "integral (g ` S) \<beta> =
      integral S (\<lambda>x. \<bar>eucl.det (g' x)\<bar> *\<^sub>R \<beta> (g x))"
  proof (rule integral_change_of_variables[where f=\<beta> and g=g and g'=g' and S=S])
    show "S \<in> sets lebesgue"
      by (rule measurable)
    show "\<And>x. x \<in> S \<Longrightarrow> (g has_derivative g' x) (at x within S)"
      by (rule derivative)
    show "inj_on g S"
      by (rule \<open>inj_on g S\<close>)
    show "\<beta> absolutely_integrable_on g ` S \<or>
        (\<lambda>x. \<bar>eucl.det (g' x)\<bar> *\<^sub>R \<beta> (g x)) absolutely_integrable_on S"
      using integrable by blast
  qed
  have pointwise: "\<epsilon>_i * \<alpha> x = \<epsilon>_j * (\<bar>eucl.det (g' x)\<bar> *\<^sub>R \<beta> (g x))"
    if "x \<in> S" for x
  proof -
    have "\<epsilon>_j * \<bar>eucl.det (g' x)\<bar> = \<epsilon>_i * eucl.det (g' x)"
      using oriented[OF that] chart_sign
      by (simp add: mult_ac)
    then show ?thesis
      by (simp add: compatible[OF that] mult_ac)
  qed
  have "integral S (\<lambda>x. \<epsilon>_i * \<alpha> x) =
      integral S (\<lambda>x. \<epsilon>_j * (\<bar>eucl.det (g' x)\<bar> *\<^sub>R \<beta> (g x)))"
    by (rule integral_cong) (use pointwise in auto)
  then show ?thesis
    by (simp add: change)
qed

locale halfline_chart =
  fixes M :: "'a::t2_space set"
    and D :: "'a set"
    and C :: "real set"
    and to_chart :: "'a \<Rightarrow> real"
    and from_chart :: "real \<Rightarrow> 'a"
  assumes open_D: "openin (top_of_set M) D"
    and open_C: "openin (top_of_set {0::real..}) C"
    and homeo: "homeomorphism D C to_chart from_chart"
begin

lemmas domain_subset_carrier = openin_imp_subset[OF open_D]
lemmas codomain_subset_halfline = openin_imp_subset[OF open_C]
lemmas to_from = homeomorphism_apply1[OF homeo]
lemmas from_to = homeomorphism_apply2[OF homeo]
lemmas chart_image = homeomorphism_image1[OF homeo]
lemmas inverse_image = homeomorphism_image2[OF homeo]
lemmas chart_continuous = homeomorphism_cont1[OF homeo]

end

locale halfline_atlas =
  fixes M :: "'a::t2_space set"
    and I :: "'i set"
    and D :: "'i \<Rightarrow> 'a set"
    and C :: "'i \<Rightarrow> real set"
    and to_chart :: "'i \<Rightarrow> 'a \<Rightarrow> real"
    and from_chart :: "'i \<Rightarrow> real \<Rightarrow> 'a"
  assumes chart: "\<And>i. i \<in> I \<Longrightarrow>
      halfline_chart M (D i) (C i) (to_chart i) (from_chart i)"
    and cover: "M \<subseteq> (\<Union>i\<in>I. D i)"
    and face_compatible: "\<And>i j p. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow> p \<in> D i \<Longrightarrow>
        p \<in> D j \<Longrightarrow> (to_chart i p = 0 \<longleftrightarrow> to_chart j p = 0)"
begin

definition overlap where
  "overlap i j = to_chart i ` (D i \<inter> D j)"

definition transition where
  "transition i j t = to_chart j (from_chart i t)"

lemma overlap_subset_codomain:
  assumes "i \<in> I"
  shows "overlap i j \<subseteq> C i"
  using halfline_chart.chart_image[OF chart[OF assms]]
  by (auto simp: overlap_def)

lemma overlap_preimage:
  assumes "i \<in> I"
  shows "overlap i j = {t\<in>C i. from_chart i t \<in> D j}"
proof
  show "overlap i j \<subseteq> {t\<in>C i. from_chart i t \<in> D j}"
    using halfline_chart.chart_image[OF chart[OF assms]]
      halfline_chart.to_from[OF chart[OF assms]]
    by (auto simp: overlap_def)
  show "{t\<in>C i. from_chart i t \<in> D j} \<subseteq> overlap i j"
  proof
    fix t assume t: "t \<in> {t\<in>C i. from_chart i t \<in> D j}"
    then have p: "from_chart i t \<in> D i"
      using halfline_chart.inverse_image[OF chart[OF assms]] by auto
    have "to_chart i (from_chart i t) = t"
      by (rule halfline_chart.from_to[OF chart[OF assms]])
         (use t in auto)
    moreover have
      "to_chart i (from_chart i t) \<in> to_chart i ` (D i \<inter> D j)"
      using p t by blast
    ultimately have "t \<in> to_chart i ` (D i \<inter> D j)"
      by simp
    then show "t \<in> overlap i j"
      by (simp add: overlap_def)
  qed
qed

lemma overlap_open:
  assumes "i \<in> I" and "j \<in> I"
  shows "openin (top_of_set (C i)) (overlap i j)"
proof -
  have "D i \<subseteq> M"
    by (rule halfline_chart.domain_subset_carrier[OF chart[OF \<open>i \<in> I\<close>]])
  moreover have "openin (top_of_set M) (D j)"
    by (rule halfline_chart.open_D[OF chart[OF \<open>j \<in> I\<close>]])
  ultimately have rel: "openin (top_of_set (D i)) (D i \<inter> D j)"
    by (auto simp: openin_open)
  show ?thesis
    by (rule homeomorphism_imp_open_map
      [OF halfline_chart.homeo[OF chart[OF \<open>i \<in> I\<close>]] rel, folded overlap_def])
qed

lemma overlap_measurable:
  assumes "i \<in> I" and "j \<in> I"
  shows "overlap i j \<in> sets lebesgue"
proof -
  have measurable_halfline: "{0::real..} \<in> sets lebesgue"
    by (simp add: sets_completionI_sets sets_lborel)
  have "C i \<in> sets lebesgue"
    by (rule lebesgue_openin[OF halfline_chart.open_C[OF chart[OF \<open>i \<in> I\<close>]]
        measurable_halfline])
  with overlap_open[OF assms] show ?thesis by (rule lebesgue_openin)
qed

lemma transition_overlap:
  assumes "i \<in> I" and "j \<in> I"
    and "t \<in> overlap i j"
  shows "transition i j t \<in> overlap j i"
proof -
  have "from_chart i t \<in> D i \<inter> D j"
    using \<open>t \<in> overlap i j\<close> overlap_preimage[OF \<open>i \<in> I\<close>]
      halfline_chart.inverse_image[OF chart[OF \<open>i \<in> I\<close>]]
    by auto
  then show ?thesis
    by (auto simp: transition_def overlap_def)
qed

lemma transition_inverse:
  assumes i: "i \<in> I" and "j \<in> I"
    and "t \<in> overlap i j"
  shows "transition j i (transition i j t) = t"
proof -
  have "t \<in> C i"
    using \<open>t \<in> overlap i j\<close> overlap_subset_codomain[OF i] by auto
  have p: "from_chart i t \<in> D j"
    using \<open>t \<in> overlap i j\<close> overlap_preimage[OF i] by auto
  show ?thesis
    using halfline_chart.to_from[OF chart[OF \<open>j \<in> I\<close>] p]
      halfline_chart.from_to[OF chart[OF i] \<open>t \<in> C i\<close>]
    by (simp add: transition_def)
qed

lemma transition_point:
  assumes "i \<in> I" and "j \<in> I"
    and "t \<in> overlap i j"
  shows "from_chart j (transition i j t) = from_chart i t"
proof -
  have p: "from_chart i t \<in> D j"
    using \<open>t \<in> overlap i j\<close> overlap_preimage[OF \<open>i \<in> I\<close>] by auto
  show ?thesis
    using halfline_chart.to_from[OF chart[OF \<open>j \<in> I\<close>] p]
    by (simp add: transition_def)
qed

lemma transition_injective:
  assumes "i \<in> I" and "j \<in> I"
  shows "inj_on (transition i j) (overlap i j)"
proof (rule inj_onI)
  fix x y
  assume "x \<in> overlap i j"
    and "y \<in> overlap i j"
    and eq: "transition i j x = transition i j y"
  have x_id: "transition j i (transition i j x) = x"
    by (rule transition_inverse[OF assms \<open>x \<in> overlap i j\<close>])
  have y_id: "transition j i (transition i j y) = y"
    by (rule transition_inverse[OF assms \<open>y \<in> overlap i j\<close>])
  have "transition j i (transition i j x) = transition j i (transition i j y)"
    using eq by simp
  then show "x = y"
    using x_id y_id by argo
qed

lemma transition_image:
  assumes "i \<in> I" and "j \<in> I"
  shows "transition i j ` overlap i j = overlap j i"
proof
  show "transition i j ` overlap i j \<subseteq> overlap j i"
  proof
    fix t assume "t \<in> transition i j ` overlap i j"
    then obtain u where "u \<in> overlap i j"
      and t: "t = transition i j u"
      by blast
    show "t \<in> overlap j i"
      unfolding t by (rule transition_overlap[OF assms \<open>u \<in> overlap i j\<close>])
  qed
  show "overlap j i \<subseteq> transition i j ` overlap i j"
  proof
    fix t assume "t \<in> overlap j i"
    with \<open>j \<in> I\<close> \<open>i \<in> I\<close> have p: "transition j i t \<in> overlap i j"
      by (rule transition_overlap)
    have "transition i j (transition j i t) = t"
      by (rule transition_inverse[OF \<open>j \<in> I\<close> \<open>i \<in> I\<close> \<open>t \<in> overlap j i\<close>])
    moreover have
      "transition i j (transition j i t) \<in> transition i j ` overlap i j"
      using p by blast
    ultimately have "t \<in> transition i j ` overlap i j"
      by simp
    then show "t \<in> transition i j ` overlap i j" .
  qed
qed

definition boundary_carrier where
  "boundary_carrier = {p\<in>M. \<exists>i\<in>I. p \<in> D i \<and> to_chart i p = 0}"

definition interior_carrier where
  "interior_carrier = M - boundary_carrier"

lemmas domain_subset_carrier = halfline_chart.domain_subset_carrier[OF chart]

lemma boundary_subset_carrier:
  "boundary_carrier \<subseteq> M"
  by (auto simp: boundary_carrier_def)

lemma boundary_chart_classify:
  assumes "i \<in> I"
    and "p \<in> D i"
  shows "p \<in> boundary_carrier \<longleftrightarrow> to_chart i p = 0"
proof
  assume "p \<in> boundary_carrier"
  then obtain j where "j \<in> I" "p \<in> D j"
    and chart_zero: "to_chart j p = 0"
    by (auto simp: boundary_carrier_def)
  show "to_chart i p = 0"
    using face_compatible[OF \<open>i \<in> I\<close> \<open>j \<in> I\<close> \<open>p \<in> D i\<close> \<open>p \<in> D j\<close>] chart_zero by simp
next
  assume "to_chart i p = 0"
  moreover have "p \<in> M"
    using domain_subset_carrier[OF \<open>i \<in> I\<close>] \<open>p \<in> D i\<close> by auto
  ultimately show "p \<in> boundary_carrier"
    using assms by (auto simp: boundary_carrier_def)
qed

lemma boundary_chart_singleton:
  assumes i: "i \<in> I"
    and p: "p \<in> boundary_carrier \<inter> D i"
  shows "boundary_carrier \<inter> D i = {p}"
proof
  show "boundary_carrier \<inter> D i \<subseteq> {p}"
  proof
    fix q assume q: "q \<in> boundary_carrier \<inter> D i"
    have p0: "to_chart i p = 0"
      using p boundary_chart_classify[OF i] by auto
    have q0: "to_chart i q = 0"
      using q boundary_chart_classify[OF i] by auto
    have "q = from_chart i (to_chart i q)"
      using q
      by (simp add: halfline_chart.to_from[OF chart[OF i]])
    also have "\<dots> = from_chart i (to_chart i p)"
      by (simp add: p0 q0)
    also have "\<dots> = p"
      using p
      by (simp add: halfline_chart.to_from[OF chart[OF i]])
    finally show "q \<in> {p}" by simp
  qed
  show "{p} \<subseteq> boundary_carrier \<inter> D i"
    using p by simp
qed

lemma boundary_singleton_open:
  assumes "p \<in> boundary_carrier"
  shows "openin (top_of_set boundary_carrier) {p}"
proof -
  have "p \<in> M"
    using boundary_subset_carrier assms by auto
  obtain i where i: "i \<in> I" "p \<in> D i"
    using cover \<open>p \<in> M\<close> by blast
  have "openin (top_of_set M) (D i)"
    by (rule halfline_chart.open_D[OF chart[OF \<open>i \<in> I\<close>]])
  then obtain U where U: "open U" "D i = M \<inter> U"
    by (auto simp: openin_open)
  have pDi: "p \<in> boundary_carrier \<inter> D i"
    using assms i by auto
  have "boundary_carrier \<inter> D i = {p}"
    by (rule boundary_chart_singleton[OF \<open>i \<in> I\<close> pDi])
  with U boundary_subset_carrier have eq: "{p} = boundary_carrier \<inter> U"
    by auto
  show ?thesis
    unfolding eq
    using \<open>open U\<close> by (auto simp: openin_open)
qed

lemma boundary_discrete:
  "discrete_topology boundary_carrier = top_of_set boundary_carrier"
  by (simp add: discrete_topology_unique boundary_singleton_open)

lemma chart_interior_open:
  assumes "i \<in> I"
  shows "openin (top_of_set M) {p\<in>D i. 0 < to_chart i p}"
proof -
  have d_open: "openin (top_of_set M) (D i)"
    by (rule halfline_chart.open_D[OF chart[OF assms]])
  have "continuous_on (D i) (to_chart i)"
    by (rule halfline_chart.chart_continuous[OF chart[OF assms]])
  moreover have "open ({0<..}::real set)"
    by simp
  ultimately have rel: "openin (top_of_set (D i)) (D i \<inter> (to_chart i) -` {0<..})"
    by (simp add: continuous_openin_preimage_eq)
  have "openin (top_of_set M) (D i \<inter> (to_chart i) -` {0<..})"
    by (rule openin_trans[OF rel d_open])
  moreover have
      "D i \<inter> (to_chart i) -` {0<..} = {p\<in>D i. 0 < to_chart i p}"
    by auto
  ultimately show ?thesis by simp
qed

lemma interior_carrier_union:
  "interior_carrier = (\<Union>i\<in>I. {p\<in>D i. 0 < to_chart i p})"
proof
  show "interior_carrier \<subseteq> (\<Union>i\<in>I. {p\<in>D i. 0 < to_chart i p})"
  proof
    fix p assume p: "p \<in> interior_carrier"
    then have "p \<in> M"
      by (simp add: interior_carrier_def)
    obtain i where i: "i \<in> I" "p \<in> D i"
      using cover \<open>p \<in> M\<close> by blast
    have nonnegative: "0 \<le> to_chart i p"
      using halfline_chart.chart_image[OF chart[OF \<open>i \<in> I\<close>]]
        halfline_chart.codomain_subset_halfline
          [OF chart[OF \<open>i \<in> I\<close>]] \<open>p \<in> D i\<close>
      by auto
    have "to_chart i p \<noteq> 0"
      using p boundary_chart_classify[OF i]
      by (auto simp: interior_carrier_def)
    with nonnegative show
      "p \<in> (\<Union>i\<in>I. {p\<in>D i. 0 < to_chart i p})"
      using i by auto
  qed
  show "(\<Union>i\<in>I. {p\<in>D i. 0 < to_chart i p}) \<subseteq> interior_carrier"
    using domain_subset_carrier
      boundary_chart_classify
    by (auto simp: interior_carrier_def)
qed

lemma interior_carrier_open:
  "openin (top_of_set M) interior_carrier"
  unfolding interior_carrier_union
  by (intro openin_Union)
     (auto intro: chart_interior_open)

lemma boundary_carrier_closed:
  "closedin (top_of_set M) boundary_carrier"
  using boundary_subset_carrier interior_carrier_open
  by (auto simp: closedin_def interior_carrier_def)

lemma carrier_locally_compact:
  "locally_compact_space (top_of_set M)"
  by (rule locally_compact_chart_cover[OF cover
        halfline_chart.open_D[OF chart] halfline_chart.homeo[OF chart]])
     (auto intro: locally_open_subset[OF closed_imp_locally_compact[OF closed_atLeast]
        halfline_chart.open_C[OF chart]])

lemma compact_boundary_finite:
  assumes "compact K"
    and "K \<subseteq> M"
  shows "finite (K \<inter> boundary_carrier)"
proof -
  have compM: "compactin (top_of_set M) K"
    using assms
    by (simp add: compactin_subtopology)
  have "compactin (top_of_set M) (K \<inter> boundary_carrier)"
    by (rule compact_Int_closedin[OF compM boundary_carrier_closed])
  then have "compactin (top_of_set boundary_carrier) (K \<inter> boundary_carrier)"
    by (simp add: compactin_subtopology)
  then have "compactin (discrete_topology boundary_carrier) (K \<inter> boundary_carrier)"
    by (simp add: boundary_discrete)
  then show ?thesis
    by (simp add: compactin_discrete_topology)
qed

definition selected_boundary where
  "selected_boundary F = (\<lambda>i. from_chart i 0) ` {i\<in>F. 0 \<in> C i}"

lemma selected_boundary_finite:
  assumes "finite F"
  shows "finite (selected_boundary F)"
  using assms by (simp add: selected_boundary_def)

lemma selected_boundary_subset:
  assumes "F \<subseteq> I"
  shows "selected_boundary F \<subseteq> boundary_carrier"
proof
  fix p assume "p \<in> selected_boundary F"
  then obtain i where i: "i \<in> F" "0 \<in> C i"
    and p: "p = from_chart i 0"
    by (auto simp: selected_boundary_def)
  have iI: "i \<in> I"
    using assms i by auto
  have "p \<in> D i"
    using halfline_chart.inverse_image[OF chart[OF iI]]
      \<open>0 \<in> C i\<close> p by auto
  have p0: "to_chart i p = 0"
    using halfline_chart.from_to[OF chart[OF iI] \<open>0 \<in> C i\<close>]
      p by simp
  have "p \<in> M"
    using domain_subset_carrier[OF iI] \<open>p \<in> D i\<close> by auto
  then show "p \<in> boundary_carrier"
    using iI \<open>p \<in> D i\<close> p0
    by (auto simp: boundary_carrier_def)
qed

lemma selected_boundary_on_compact_support:
  assumes "F \<subseteq> I"
    and coverF: "K \<subseteq> (\<Union>i\<in>F. D i)"
  shows "K \<inter> selected_boundary F = K \<inter> boundary_carrier"
proof
  show "K \<inter> selected_boundary F \<subseteq> K \<inter> boundary_carrier"
    using selected_boundary_subset[OF \<open>F \<subseteq> I\<close>] by auto
  show "K \<inter> boundary_carrier \<subseteq> K \<inter> selected_boundary F"
  proof
    fix p assume p: "p \<in> K \<inter> boundary_carrier"
    then obtain i where i: "i \<in> F" "p \<in> D i"
      using coverF by auto
    have iI: "i \<in> I"
      using \<open>F \<subseteq> I\<close> i by auto
    have p0: "to_chart i p = 0"
      using boundary_chart_classify[OF iI \<open>p \<in> D i\<close>]
        p by auto
    then have "0 \<in> C i"
      using halfline_chart.chart_image[OF chart[OF iI]]
        \<open>p \<in> D i\<close> by auto
    have "from_chart i 0 = p"
      using halfline_chart.to_from[OF chart[OF iI] \<open>p \<in> D i\<close>]
        p0 by simp
    then show "p \<in> K \<inter> selected_boundary F"
      using p \<open>i \<in> F\<close> \<open>0 \<in> C i\<close>
      by (auto simp: selected_boundary_def)
  qed
qed

end

locale oriented_C1_halfline_atlas =
  halfline_atlas M I D C to_chart from_chart
  for M :: "'a::t2_space set"
    and I :: "'i set"
    and D :: "'i \<Rightarrow> 'a set"
    and C :: "'i \<Rightarrow> real set"
    and to_chart :: "'i \<Rightarrow> 'a \<Rightarrow> real"
    and from_chart :: "'i \<Rightarrow> real \<Rightarrow> 'a" +
  fixes \<epsilon> :: "'i \<Rightarrow> real"
    and transition_deriv :: "'i \<Rightarrow> 'i \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real"
  assumes chart_sign: "\<And>i. i \<in> I \<Longrightarrow> \<epsilon> i * \<epsilon> i = 1"
    and transition_differentiable:
      "\<And>i j t. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow> t \<in> overlap i j \<Longrightarrow> (transition i j has_derivative
        transition_deriv i j t) (at t within overlap i j)"
    and transition_oriented:
      "\<And>i j t. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow> t \<in> overlap i j \<Longrightarrow>
        \<bar>eucl.det (transition_deriv i j t)\<bar> =
          \<epsilon> i * \<epsilon> j * eucl.det (transition_deriv i j t)"
    and local_transition_C1:
      "\<And>i j t. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow> t \<in> overlap i j \<Longrightarrow> \<exists>U F. open U \<and> t \<in> U \<and>
        Ck_on 1 F U \<and> (\<forall>s\<in>U \<inter> overlap i j. F s = transition i j s)"
    and boundary_chart_sign:
      "\<And>i j p. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow> p \<in> boundary_carrier \<Longrightarrow> p \<in> D i \<Longrightarrow> p \<in> D j \<Longrightarrow> \<epsilon> i =
        \<epsilon> j"
begin

lemma oriented_transition_integral:
  fixes \<alpha> \<beta> :: "real \<Rightarrow> real"
  assumes i: "i \<in> I" and j: "j \<in> I"
    and integrable: "\<beta> absolutely_integrable_on overlap j i"
    and compatible: "\<And>t. t \<in> overlap i j \<Longrightarrow> \<alpha> t =
        eucl.det (transition_deriv i j t) * \<beta> (transition i j t)"
  shows "\<epsilon> i * integral (overlap i j) \<alpha> = \<epsilon> j * integral (overlap j i) \<beta>"
proof -
  have "\<epsilon> i * integral (overlap i j) \<alpha> =
      \<epsilon> j * integral (transition i j ` overlap i j) \<beta>"
    by (rule oriented_real_integral_change_of_variables[where g="transition i j"
        and g'="transition_deriv i j" and S="overlap i j" and \<alpha>=\<alpha>
        and \<beta>=\<beta> and \<epsilon>_i="\<epsilon> i" and \<epsilon>_j="\<epsilon> j", OF overlap_measurable[OF i j]
          transition_differentiable[OF i j] transition_injective[OF i j]])
       (use integrable chart_sign[OF j]
         transition_oriented[OF i j] compatible
         transition_image[OF i j] in auto)
  then show ?thesis
    using transition_image[OF i j] by simp
qed

definition boundary_orientation where
  "boundary_orientation p =
    (SOME s. \<exists>i\<in>I. p \<in> D i \<and> to_chart i p = 0 \<and> s = - \<epsilon> i)"

lemma boundary_orientation_chart:
  assumes p: "p \<in> boundary_carrier"
    and i: "i \<in> I" "p \<in> D i"
  shows "boundary_orientation p = - \<epsilon> i"
proof -
  have "to_chart i p = 0"
    using boundary_chart_classify[OF i] p by auto
  with i have witness: "\<exists>k\<in>I. p \<in> D k \<and> to_chart k p = 0 \<and> - \<epsilon> i = - \<epsilon> k"
    by blast
  have unique: "s = - \<epsilon> i"
    if "\<exists>k\<in>I. p \<in> D k \<and> to_chart k p = 0 \<and> s = - \<epsilon> k" for s
    using that boundary_chart_sign[OF \<open>i \<in> I\<close> _ p \<open>p \<in> D i\<close>] by auto
  show ?thesis
    unfolding boundary_orientation_def
    by (rule someI2
      [where P="\<lambda>s. \<exists>k\<in>I. p \<in> D k \<and> to_chart k p = 0 \<and> s = - \<epsilon> k" and a="- \<epsilon> i",
        OF witness unique])
qed

theorem oriented_one_dimensional_finite_atlas_stokes:
  fixes \<omega> :: "'a \<Rightarrow> real"
    and \<phi> :: "'i \<Rightarrow> 'a \<Rightarrow> real"
    and G g :: "'i \<Rightarrow> real \<Rightarrow> real"
  assumes "finite F"
    and FI: "F \<subseteq> I"
    and coverF: "K \<subseteq> (\<Union>i\<in>F. D i)"
    and \<omega>_support: "\<And>p. p \<in> M \<Longrightarrow> p \<notin> K \<Longrightarrow> \<omega> p = 0"
    and partition: "\<And>p. p \<in> K \<Longrightarrow> (\<Sum>i\<in>F. \<phi> i p) = 1"
    and \<phi>_outside: "\<And>i p. i \<in> F \<Longrightarrow> p \<in> M \<Longrightarrow> p \<notin> D i \<Longrightarrow> \<phi> i p = 0"
    and compactL: "\<And>i. i \<in> F \<Longrightarrow> compact (L i)"
    and LC: "\<And>i. i \<in> F \<Longrightarrow> L i \<subseteq> C i"
    and zeroG: "\<And>i t. i \<in> F \<Longrightarrow> t \<in> C i \<Longrightarrow> t \<notin> L i \<Longrightarrow> G i t = 0"
    and deriv: "\<And>i t. i \<in> F \<Longrightarrow> t \<in> C i \<Longrightarrow>
        (G i has_vector_derivative g i t) (at t within {0..})"
    and cont: "\<And>i. i \<in> F \<Longrightarrow> continuous_on (C i) (g i)"
    and boundary_value: "\<And>i. i \<in> F \<Longrightarrow> 0 \<in> C i \<Longrightarrow> G i 0 =
        \<phi> i (from_chart i 0) * \<omega> (from_chart i 0)"
  shows "(\<Sum>i\<in>F. \<epsilon> i * (LINT t : C i | lborel. g i t)) =
    finite_boundary_zero_integral (K \<inter> boundary_carrier)
      (\<lambda>p. boundary_orientation p * \<omega> p)"
proof -
  let ?B = "selected_boundary F"
  have "finite ?B"
    by (rule selected_boundary_finite[OF \<open>finite F\<close>])
  have subsetB: "?B \<subseteq> boundary_carrier"
    by (rule selected_boundary_subset[OF FI])
  have unity: "(\<Sum>i\<in>F. if 0 \<in> C i \<and> from_chart i 0 = p then \<phi> i p else 0) = 1"
    if p: "p \<in> ?B" and "\<omega> p \<noteq> 0" for p
  proof -
    have "p \<in> M"
      using subsetB p boundary_subset_carrier by auto
    have "p \<in> K"
      using \<omega>_support[OF \<open>p \<in> M\<close>] \<open>\<omega> p \<noteq> 0\<close> by auto
    have eq: "(if 0 \<in> C i \<and> from_chart i 0 = p then \<phi> i p else 0) = \<phi> i p"
      if "i \<in> F" for i
    proof (cases "p \<in> D i")
      case True
      have iI: "i \<in> I"
        using FI that by auto
      have zero: "to_chart i p = 0"
        using boundary_chart_classify[OF iI True]
          subsetB p by auto
      then have "0 \<in> C i"
        using halfline_chart.chart_image[OF chart[OF iI]]
          True by auto
      have "from_chart i 0 = p"
        using halfline_chart.to_from[OF chart[OF iI] True]
          zero by simp
      then show ?thesis using \<open>0 \<in> C i\<close> by simp
    next
      case False
      have "p \<in> M"
        using subsetB p boundary_subset_carrier by auto
      then show ?thesis
        using \<phi>_outside[OF that \<open>p \<in> M\<close> False] by simp
    qed
    have "(\<Sum>i\<in>F. if 0 \<in> C i \<and> from_chart i 0 = p then \<phi> i p else 0) =
        (\<Sum>i\<in>F. \<phi> i p)"
      by (rule sum.cong[OF refl]) (use eq in auto)
    then show ?thesis
      using partition[OF \<open>p \<in> K\<close>] by simp
  qed
  have "(\<Sum>i\<in>F. \<epsilon> i * (LINT t : C i | lborel. g i t)) =
      finite_boundary_zero_integral ?B (\<lambda>p. boundary_orientation p * \<omega> p)"
  proof -
    have "(\<Sum>i\<in>F. \<epsilon> i * (LINT t : C i | lborel. g i t)) =
      finite_boundary_zero_integral ?B (\<lambda>p. - (- boundary_orientation p) * \<omega> p)"
    proof (rule Stokes_one_dimensional_finite_atlas_gluing[where F=F and B="?B"
        and C=C and K=L and G=G and g=g and \<epsilon>=\<epsilon> and \<phi>=\<phi> and \<omega>=\<omega>
        and face="\<lambda>i. 0 \<in> C i" and point="\<lambda>i. from_chart i 0"
        and \<sigma>="\<lambda>p. - boundary_orientation p"])
      show "finite F" by (rule \<open>finite F\<close>)
      show "finite ?B" by (rule \<open>finite ?B\<close>)
      show "\<And>i. i \<in> F \<Longrightarrow> openin (top_of_set {0::real..}) (C i)"
        using FI halfline_chart.open_C[OF chart] by auto
      show "\<And>i. i \<in> F \<Longrightarrow> compact (L i)"
        by (rule compactL)
      show "\<And>i. i \<in> F \<Longrightarrow> L i \<subseteq> C i"
        by (rule LC)
      show "\<And>i t. i \<in> F \<Longrightarrow> t \<in> C i \<Longrightarrow> t \<notin> L i \<Longrightarrow> G i t = 0"
        by (rule zeroG)
      show "\<And>i t. i \<in> F \<Longrightarrow> t \<in> C i \<Longrightarrow>
          (G i has_vector_derivative g i t) (at t within {0..})"
        by (rule deriv)
      show "\<And>i. i \<in> F \<Longrightarrow> continuous_on (C i) (g i)"
        by (rule cont)
      show "\<And>i. i \<in> F \<Longrightarrow> (0 \<in> C i) = (0 \<in> C i)"
        by simp
      show "\<And>i. i \<in> F \<Longrightarrow> 0 \<in> C i \<Longrightarrow> from_chart i 0 \<in> ?B"
        by (auto simp: selected_boundary_def)
      show "\<And>i. i \<in> F \<Longrightarrow> 0 \<in> C i \<Longrightarrow> G i 0 =
          \<phi> i (from_chart i 0) * \<omega> (from_chart i 0)"
        by (rule boundary_value)
      show "\<And>i. i \<in> F \<Longrightarrow> 0 \<in> C i \<Longrightarrow> \<epsilon> i = - boundary_orientation (from_chart i 0)"
      proof -
        fix i assume "i \<in> F"
          and "0 \<in> C i"
        have "i \<in> I"
          using FI \<open>i \<in> F\<close> by auto
        have pB: "from_chart i 0 \<in> ?B"
          using \<open>i \<in> F\<close> \<open>0 \<in> C i\<close>
          by (auto simp: selected_boundary_def)
        have pD: "from_chart i 0 \<in> D i"
          using halfline_chart.inverse_image
            [OF chart[OF \<open>i \<in> I\<close>]] \<open>0 \<in> C i\<close> by auto
        have "boundary_orientation (from_chart i 0) = - \<epsilon> i"
          by (rule boundary_orientation_chart[OF _ \<open>i \<in> I\<close> pD])
             (use subsetB pB in auto)
        then show "\<epsilon> i = - boundary_orientation (from_chart i 0)"
          by simp
      qed
      show "\<And>p. p \<in> ?B \<Longrightarrow> \<omega> p \<noteq> 0 \<Longrightarrow>
          (\<Sum>i\<in>F. if 0 \<in> C i \<and> from_chart i 0 = p then \<phi> i p else 0) = 1"
        by (rule unity)
    qed
    then show ?thesis
      by simp
  qed
  moreover have "finite_boundary_zero_integral ?B (\<lambda>p. boundary_orientation p * \<omega> p) =
    finite_boundary_zero_integral (K \<inter> boundary_carrier)
      (\<lambda>p. boundary_orientation p * \<omega> p)"
  proof -
    have sum_eq:
      "(\<Sum>p\<in>?B. boundary_orientation p * \<omega> p) =
        (\<Sum>p\<in>?B \<inter> K. boundary_orientation p * \<omega> p)"
      by (rule sum.mono_neutral_right[OF \<open>finite ?B\<close>])
         (use \<omega>_support subsetB
           boundary_subset_carrier in auto)
    have "?B \<inter> K = K \<inter> boundary_carrier"
      using selected_boundary_on_compact_support
        [OF FI coverF] by auto
    then show ?thesis
      using sum_eq
      by (simp add: finite_boundary_zero_integral_def)
  qed
  ultimately show ?thesis by simp
qed

end

end
