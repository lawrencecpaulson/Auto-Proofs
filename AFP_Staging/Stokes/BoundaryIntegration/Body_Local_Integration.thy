theory Body_Local_Integration
  imports Body_Overlap Smooth_Cutoff
begin

lemma product_pull_near_top_differentiable_C2:
  fixes f g A :: "(real \<times> 'e::euclidean_space) \<Rightarrow> (real \<times> 'e)"
  assumes C2f: "Ck_on 2 f U" and "p \<in> U"
    and C2g: "Ck_on 2 g V" and "f p \<in> V"
    and dA: "A differentiable (at (f p))"
  shows "product_pull_near_top f g A differentiable (at p)"
proof -
  let ?F = "cart_map_of_product f"
  let ?G = "cart_map_of_product g"
  let ?B = "cart_form_of_product A"
  let ?v = "product_to_cart p"
  have C2F: "Ck_on 2 ?F (cart_to_product -` U)"
    by (rule Ck_on_cart_map_of_product[OF C2f])
  have C2G: "Ck_on 2 ?G (cart_to_product -` V)"
    by (rule Ck_on_cart_map_of_product[OF C2g])
  have dB: "?B differentiable (at (?F ?v))"
    using cart_form_of_product_differentiable[OF dA] by simp
  have dPB: "pull_near_top ?F ?G ?B differentiable (at ?v)"
    by (rule pull_near_top_differentiable_C2[OF C2F _ C2G _ dB])
       (use \<open>p \<in> U\<close> \<open>f p \<in> V\<close> in
         \<open>auto simp: cart_map_of_product_def\<close>)
  show ?thesis
    unfolding product_pull_near_top_def
    by (rule product_form_of_cart_differentiable[OF dPB])
qed

lemma closure_product_open_halfspace:
  "closure (open_halfspace :: (real \<times> 'e::euclidean_space) set) =
    closed_halfspace"
proof -
  let ?a = "(1::real,0::'e)"
  have "?a \<noteq> 0"
    by (simp add: zero_prod_def)
  have open_eq: "(open_halfspace :: (real \<times> 'e) set) = {p. ?a \<bullet> p > 0}"
    by (auto simp: open_halfspace_def inner_prod_def)
  have closed_eq: "(closed_halfspace :: (real \<times> 'e) set) = {p. ?a \<bullet> p \<ge> 0}"
    by (auto simp: closed_halfspace_def inner_prod_def)
  show ?thesis
    using closure_halfspace_gt[OF \<open>?a \<noteq> 0\<close>, of 0]
    by (simp add: open_eq closed_eq)
qed

lemma face_in_closure_open_halfspace:
  fixes y :: "'e::euclidean_space"
  assumes "open U" "(0,y) \<in> U"
  shows "(0,y) \<in> closure (U \<inter> open_halfspace)"
proof -
  have "(0,y) \<in> closure (open_halfspace :: (real \<times> 'e) set)"
    by (simp add: closure_product_open_halfspace closed_halfspace_def)
  then show ?thesis
    using open_Int_closure_subset[OF \<open>open U\<close>, of open_halfspace] \<open>(0,y) \<in> U\<close>
    by auto
qed

lemma continuous_agree_at_closure:
  fixes f g :: "'a::{perfect_space,t2_space} \<Rightarrow> 'b::t2_space"
  assumes cont_f: "continuous (at x) f"
    and cont_g: "continuous (at x) g"
    and "x \<in> closure S"
    and "x \<notin> S"
    and agree: "\<And>q. q \<in> S \<Longrightarrow> f q = g q"
  shows "f x = g x"
proof -
  have nontrivial: "at x within S \<noteq> bot"
    using \<open>x \<in> closure S\<close> \<open>x \<notin> S\<close>
    by (simp add: at_within_eq_bot_iff)
  have "(f \<longlongrightarrow> f x) (at x within S)"
    using cont_f continuous_at_imp_continuous_within
    by (simp add: continuous_within)
  moreover have "eventually (\<lambda>q. f q = g q) (at x within S)"
    using agree
    by (auto simp: eventually_at_filter)
  ultimately have lim_gf: "(g \<longlongrightarrow> f x) (at x within S)"
    by (simp add: tendsto_cong)
  have lim_g: "(g \<longlongrightarrow> g x) (at x within S)"
    using cont_g continuous_at_imp_continuous_within
    by (simp add: continuous_within)
  show ?thesis
    using tendsto_unique[OF nontrivial lim_gf lim_g] by simp
qed

lemma product_exterior_top_continuous_on:
  fixes A :: "real \<times> 'e::euclidean_space \<Rightarrow> real \<times> 'e"
  assumes "continuous_on S (case_prod (product_normal_derivative A))"
    and "\<And>b. b \<in> Basis \<Longrightarrow>
        continuous_on S (case_prod (product_tangential_derivative A b))"
  shows "continuous_on S (product_exterior_top A)"
proof -
  have "continuous_on S (\<lambda>p. case_prod (product_normal_derivative A) p -
      (\<Sum>b\<in>Basis. case_prod (product_tangential_derivative A b) p))"
    by (intro continuous_intros assms)
  moreover have "product_exterior_top A p = case_prod (product_normal_derivative A) p -
      (\<Sum>b\<in>Basis. case_prod (product_tangential_derivative A b) p)" for p
    by (cases p) (simp add: product_exterior_top_coordinate)
  ultimately show ?thesis by simp
qed

context positively_oriented_C2_halfspace_atlas
begin

definition near_top_form_support :: "('i \<Rightarrow> real \<times> 'e \<Rightarrow> real \<times> 'e) \<Rightarrow> 'a set"
  where "near_top_form_support A =
    {p\<in>M. \<exists>i\<in>I. p \<in> D i \<and> A i (to_chart i p) \<noteq> 0}"

lemma boundary_restriction_support:
  fixes A :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> real \<times> 'e"
  assumes "\<And>i y. i \<in> I \<Longrightarrow> y \<in> halfspace_face (C i) \<Longrightarrow> edge i y =
      product_boundary_coeff (A i) y"
  shows "boundary_form_support edge \<subseteq>
    near_top_form_support A \<inter> boundary_carrier"
proof
  fix p
  assume supp: "p \<in> boundary_form_support edge"
  then obtain i where "i \<in> I" "p \<in> D i"
    and coeff_nonzero: "edge i (snd (to_chart i p)) \<noteq> 0"
    by (auto simp: boundary_form_support_def)
  have pB: "p \<in> boundary_carrier"
    using supp by (simp add: boundary_form_support_def)
  then have "fst (to_chart i p) = 0"
    using boundary_chart_classify[OF \<open>i \<in> I\<close> \<open>p \<in> D i\<close>] by simp
  then have xy: "(0,snd (to_chart i p)) = to_chart i p"
    by (cases "to_chart i p") auto
  then have yface: "snd (to_chart i p) \<in> halfspace_face (C i)"
    using halfspace_chart.chart_image[OF chart[OF \<open>i \<in> I\<close>]]
      \<open>p \<in> D i\<close>
    by (auto simp: halfspace_face_def)
  have nonzero: "A i (to_chart i p) \<noteq> 0"
    using coeff_nonzero assms[OF \<open>i \<in> I\<close> yface] xy
    by (auto simp: product_boundary_coeff_def product_normal_coeff_def)
  have "p \<in> M"
    using domain_subset_carrier[OF \<open>i \<in> I\<close>] \<open>p \<in> D i\<close> by auto
  show "p \<in> near_top_form_support A \<inter> boundary_carrier"
    using \<open>p \<in> M\<close> \<open>i \<in> I\<close> \<open>p \<in> D i\<close> nonzero pB
    by (auto simp: near_top_form_support_def)
qed

lemma boundary_restriction_admissible_single:
  fixes A :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> real \<times> 'e"
  assumes "i \<in> I"
    and "compact K"
    and "K \<subseteq> M"
    and "K \<subseteq> D i"
    and support: "near_top_form_support A \<subseteq> K"
    and edge_coeff: "\<And>j y. j \<in> I \<Longrightarrow> y \<in> halfspace_face (C j) \<Longrightarrow> edge j y =
        product_boundary_coeff (A j) y"
  shows "admissible_boundary_single_chart edge i (K \<inter> boundary_carrier)"
proof -
  have compact_edge: "compact (K \<inter> boundary_carrier)"
    by (rule compact_boundary_restriction[OF \<open>compact K\<close> \<open>K \<subseteq> M\<close>])
  have "boundary_form_support edge
      \<subseteq> near_top_form_support A \<inter> boundary_carrier"
    by (rule boundary_restriction_support
      [where A=A and edge=edge, OF edge_coeff])
  with support have "boundary_form_support edge \<subseteq> K \<inter> boundary_carrier"
    by blast
  with \<open>i \<in> I\<close> compact_edge \<open>K \<subseteq> D i\<close> show ?thesis
    by (auto simp: admissible_boundary_single_chart_def)
qed

definition near_top_face_pull_compatible ::
    "('i \<Rightarrow> real \<times> 'e \<Rightarrow> real \<times> 'e) \<Rightarrow> bool"
  where "near_top_face_pull_compatible A \<longleftrightarrow>
    (\<forall>i\<in>I. \<forall>j\<in>I. \<forall>y\<in>boundary_overlap i j. \<forall>U V F G. Ck_on 2 F U \<and> (0,y) \<in> U \<and>
        Ck_on 2 G V \<and> (\<forall>x\<in>U \<inter> closed_halfspace. F x \<in> V \<and> G (F x) = x \<and>
          F x \<in> closed_halfspace \<and> F x = coordinate_transition i j x) \<and>
        (\<forall>x\<in>U. fst x = 0 \<longrightarrow> fst (F x) = 0) \<and> (\<forall>x\<in>V. fst x = 0 \<longrightarrow> fst (G x) = 0)
        \<longrightarrow> A i (0,y) = product_pull_near_top F G (A j) (0,y))"

lemma boundary_coeff_compatible_from_geometric_pull:
  fixes A :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> real \<times> 'e"
  assumes face_pull: "near_top_face_pull_compatible A"
    and edge_coeff: "\<And>i y. i \<in> I \<Longrightarrow> y \<in> halfspace_face (C i) \<Longrightarrow> edge i y =
        product_boundary_coeff (A i) y"
  shows "boundary_top_coeff_compatible edge"
proof (unfold boundary_top_coeff_compatible_def, intro ballI)
  fix i j y
  assume i: "i \<in> I" and j: "j \<in> I"
    and y: "y \<in> boundary_overlap i j"
  obtain U V F G where C2F: "Ck_on 2 F U"
    and xU: "(0,y) \<in> U"
    and C2G: "Ck_on 2 G V"
    and local: "\<forall>x\<in>U \<inter> closed_halfspace. F x \<in> V \<and> G (F x) =
        x \<and> F x \<in> closed_halfspace \<and> F x = coordinate_transition i j x"
    and faceF: "\<forall>x\<in>U. fst x = 0 \<longrightarrow> fst (F x) = 0"
    and faceG: "\<forall>x\<in>V. fst x = 0 \<longrightarrow> fst (G x) = 0"
    using local_transition_extensions_inverse[OF i j y] by blast
  have form: "A i (0,y) = product_pull_near_top F G (A j) (0,y)"
    using face_pull i j y C2F xU C2G
      local faceF faceG
    by (auto simp: near_top_face_pull_compatible_def)
  have law_A: "product_boundary_coeff (product_pull_near_top F G (A j)) y =
      pull_top (boundary_transition i j) (product_boundary_coeff (A j)) y"
    by (rule boundary_coefficient_transition_for_extensions
      [OF i j y C2F xU C2G local faceF faceG])
  have yface: "y \<in> halfspace_face (C i)"
    using y by (auto simp: boundary_overlap_def)
  have "boundary_transition i j y \<in> boundary_overlap j i"
    using homeomorphism_image1
      [OF boundary_transition_homeomorphism[OF i j]]
      y by auto
  then have zface: "boundary_transition i j y \<in> halfspace_face (C j)"
    by (auto simp: boundary_overlap_def)
  have "product_boundary_coeff (A i) y =
      pull_top (boundary_transition i j) (product_boundary_coeff (A j)) y"
    using form law_A
    by (simp add: product_boundary_coeff_def product_normal_coeff_def)
  then show "edge i y = pull_top (boundary_transition i j) (edge j) y"
    using edge_coeff[OF i yface]
      edge_coeff[OF j zface]
    by (simp add: pull_top_def)
qed

lemma boundary_restriction_continuous:
  fixes A :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> real \<times> 'e"
  assumes "i \<in> I"
    and dA: "\<And>x. x \<in> C i \<Longrightarrow> A i differentiable (at x)"
    and edge_coeff: "\<And>y. y \<in> halfspace_face (C i) \<Longrightarrow> edge i y =
        product_boundary_coeff (A i) y"
  shows "continuous_on (halfspace_face (C i)) (edge i)"
proof -
  let ?E = "halfspace_face (C i)"
  have cont_A: "continuous_on (C i) (A i)"
  proof (rule differentiable_imp_continuous_on)
    show "A i differentiable_on C i"
      using dA
      by (auto simp: differentiable_on_def intro: differentiable_at_withinI)
  qed
  have cont_embed: "continuous_on ?E (\<lambda>y. (0::real,y))"
    by (intro continuous_intros)
  have "(\<lambda>y. (0::real,y)) ` ?E \<subseteq> C i"
    by (auto simp: halfspace_face_def)
  with cont_A cont_embed have cont_comp: "continuous_on ?E (\<lambda>y. A i (0,y))"
    by (rule continuous_on_compose2)
  have cont_coeff: "continuous_on ?E (\<lambda>y. - fst (A i (0,y)))"
    by (intro continuous_intros cont_comp)
  have eq: "\<And>y. y \<in> ?E \<Longrightarrow> edge i y = - fst (A i (0,y))"
    using edge_coeff
    by (simp add: product_boundary_coeff_def product_normal_coeff_def)
  show ?thesis
    using cont_coeff by (simp add: eq)
qed

definition body_top_coeff_compatible :: "('i \<Rightarrow> real \<times> 'e \<Rightarrow> real) \<Rightarrow> bool"
  where "body_top_coeff_compatible \<alpha> \<longleftrightarrow> (\<forall>i\<in>I. \<forall>j\<in>I. \<forall>x\<in>body_overlap i j. \<alpha> i x =
        eucl.det (frechet_derivative (coordinate_transition i j) (at x)) *
        \<alpha> j (coordinate_transition i j x))"

definition body_form_support :: "('i \<Rightarrow> real \<times> 'e \<Rightarrow> real) \<Rightarrow> 'a set"
  where "body_form_support \<alpha> =
    {p\<in>interior_carrier. \<exists>i\<in>I. p \<in> D i \<and> \<alpha> i (to_chart i p) \<noteq> 0}"

lemma body_interior_chart_classify:
  assumes i: "i \<in> I" and "p \<in> D i"
  shows "p \<in> interior_carrier \<longleftrightarrow> 0 < fst (to_chart i p)"
proof -
  have "p \<in> M"
    using domain_subset_carrier[OF i] \<open>p \<in> D i\<close> by auto
  have "to_chart i p \<in> C i"
    using halfspace_chart.chart_image[OF chart[OF i]] \<open>p \<in> D i\<close> by auto
  then have "0 \<le> fst (to_chart i p)"
    using halfspace_chart.codomain_subset_halfspace
      [OF chart[OF i]]
    by (auto simp: closed_halfspace_def)
  then show ?thesis
    using \<open>p \<in> M\<close> boundary_chart_classify[OF assms]
    by (auto simp: interior_carrier_def)
qed

lemma body_form_support_chart:
  assumes compatible: "body_top_coeff_compatible \<alpha>"
    and positive: "\<And>i j x. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow> x \<in> body_overlap i j \<Longrightarrow>
        0 < eucl.det (frechet_derivative (coordinate_transition i j) (at x))"
    and i: "i \<in> I"
    and p: "p \<in> interior_carrier \<inter> D i"
  shows "p \<in> body_form_support \<alpha> \<longleftrightarrow> \<alpha> i (to_chart i p) \<noteq> 0"
proof
  assume "p \<in> body_form_support \<alpha>"
  then obtain j where "j \<in> I" "p \<in> D j"
    and coeff_nonzero: "\<alpha> j (to_chart j p) \<noteq> 0"
    by (auto simp: body_form_support_def)
  have pi: "p \<in> D i" using p by auto
  then have xC: "to_chart i p \<in> C i"
    using halfspace_chart.chart_image[OF chart[OF i]] by auto
  have "0 < fst (to_chart i p)"
    using body_interior_chart_classify[OF i pi] p by auto
  then have xij: "to_chart i p \<in> body_overlap i j"
    using xC \<open>p \<in> D j\<close>
      halfspace_chart.to_from[OF chart[OF i] pi]
    by (auto simp: body_overlap_def coordinate_overlap_def open_halfspace_def)
  have "coordinate_transition i j (to_chart i p) = to_chart j p"
    using halfspace_chart.to_from[OF chart[OF i] pi]
    by (simp add: coordinate_transition_def)
  with compatible i \<open>j \<in> I\<close> xij have "\<alpha> i (to_chart i p) = eucl.det (frechet_derivative
        (coordinate_transition i j) (at (to_chart i p))) * \<alpha> j (to_chart j p)"
    by (auto simp: body_top_coeff_compatible_def)
  then show "\<alpha> i (to_chart i p) \<noteq> 0"
    using positive[OF i \<open>j \<in> I\<close> xij] coeff_nonzero by auto
next
  assume "\<alpha> i (to_chart i p) \<noteq> 0"
  with p i show "p \<in> body_form_support \<alpha>"
    by (auto simp: body_form_support_def)
qed

lemma body_chart_integral_localized_form:
  fixes \<alpha> :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> real"
  assumes i: "i \<in> I"
    and compatible: "body_top_coeff_compatible \<alpha>"
    and positive: "\<And>i j x. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow> x \<in> body_overlap i j \<Longrightarrow>
        0 < eucl.det (frechet_derivative (coordinate_transition i j) (at x))"
    and support: "body_form_support \<alpha> \<subseteq> K"
    and "K \<subseteq> D j"
  shows "integral (C i) (\<alpha> i) = integral (body_overlap i j) (\<alpha> i)"
proof (rule body_chart_integral_localized[OF i])
  fix x
  assume x: "x \<in> C i \<inter> open_halfspace"
    and out: "x \<notin> body_overlap i j"
  let ?p = "from_chart i x"
  have xi: "x \<in> C i" and "0 < fst x"
    using x by (auto simp: open_halfspace_def)
  have "?p \<in> D i"
    using halfspace_chart.inverse_image[OF chart[OF i]]
      xi by auto
  have chart_i: "to_chart i ?p = x"
    by (rule halfspace_chart.from_to[OF chart[OF i] xi])
  then have p_int: "?p \<in> interior_carrier"
    using body_interior_chart_classify[OF i \<open>?p \<in> D i\<close>]
      \<open>0 < fst x\<close> by simp
  have "?p \<notin> D j"
    using xi out \<open>0 < fst x\<close> by (simp add: body_overlap_def
      coordinate_overlap_def open_halfspace_def)
  with support \<open>K \<subseteq> D j\<close> show "\<alpha> i x = 0"
    using body_form_support_chart[OF compatible positive i] p_int \<open>?p \<in> D i\<close> chart_i
    by fastforce
qed

theorem body_single_chart_integral_independent:
  fixes \<alpha> :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> real"
  assumes i: "i \<in> I" and j: "j \<in> I"
    and compatible: "body_top_coeff_compatible \<alpha>"
    and positive: "\<And>i j x. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow> x \<in> body_overlap i j \<Longrightarrow>
        0 < eucl.det (frechet_derivative (coordinate_transition i j) (at x))"
    and smooth: "Ck_on 2 (coordinate_transition i j) (body_overlap i j)"
    and support_i: "body_form_support \<alpha> \<subseteq> K_i"
    and "K_i \<subseteq> D i"
    and support_j: "body_form_support \<alpha> \<subseteq> K_j"
    and "K_j \<subseteq> D j"
    and int_j: "\<alpha> j absolutely_integrable_on C j"
  shows "integral (C i) (\<alpha> i) = integral (C j) (\<alpha> j)"
proof -
  have left: "integral (C i) (\<alpha> i) = integral (body_overlap i j) (\<alpha> i)"
    by (rule body_chart_integral_localized_form
      [OF i compatible positive support_j \<open>K_j \<subseteq> D j\<close>])
  have right: "integral (C j) (\<alpha> j) = integral (body_overlap j i) (\<alpha> j)"
    by (rule body_chart_integral_localized_form
      [OF j compatible positive support_i \<open>K_i \<subseteq> D i\<close>])
  have measurable: "body_overlap j i \<in> sets lebesgue"
    using body_overlap_open[OF j i]
    by (metis borel_open sets_lborel sets_completionI_sets)
  have "body_overlap j i \<subseteq> C j"
    by (auto simp: body_overlap_def coordinate_overlap_def)
  with int_j measurable have int_overlap: "\<alpha> j absolutely_integrable_on body_overlap j i"
    by (rule set_integrable_subset)
  have coeff: "\<And>x. x \<in> body_overlap i j \<Longrightarrow>
      \<alpha> i x = eucl.det (frechet_derivative (coordinate_transition i j) (at x)) *
        \<alpha> j (coordinate_transition i j x)"
    using compatible i j
    by (auto simp: body_top_coeff_compatible_def)
  have "integral (body_overlap i j) (\<alpha> i) =
      integral (body_overlap j i) (\<alpha> j)"
    by (rule body_overlap_integral[OF i j smooth positive[OF i j]
        int_overlap coeff])
  with left right show ?thesis
    by simp
qed

definition admissible_body_single_chart ::
    "('i \<Rightarrow> real \<times> 'e \<Rightarrow> real) \<Rightarrow> 'i \<Rightarrow> 'a set \<Rightarrow> bool"
  where "admissible_body_single_chart \<alpha> i K \<longleftrightarrow> i \<in> I \<and> compact K \<and>
    K \<subseteq> D i \<and> body_form_support \<alpha> \<subseteq> K \<and> \<alpha> i absolutely_integrable_on C i"

definition integral_body_single_top :: "('i \<Rightarrow> real \<times> 'e \<Rightarrow> real) \<Rightarrow> real"
  where "integral_body_single_top \<alpha> = (SOME z. \<exists>i K.
      admissible_body_single_chart \<alpha> i K \<and> z = integral (C i) (\<alpha> i))"

theorem integral_body_single_top_local_chart:
  fixes \<alpha> :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> real"
  assumes chart_i: "admissible_body_single_chart \<alpha> i K"
    and compatible: "body_top_coeff_compatible \<alpha>"
    and positive: "\<And>i j x. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow> x \<in> body_overlap i j \<Longrightarrow>
        0 < eucl.det (frechet_derivative (coordinate_transition i j) (at x))"
    and smooth: "\<And>i j. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow>
        Ck_on 2 (coordinate_transition i j) (body_overlap i j)"
  shows "integral_body_single_top \<alpha> = integral (C i) (\<alpha> i)"
proof -
  let ?P = "\<lambda>z. \<exists>j L. admissible_body_single_chart \<alpha> j L \<and> z =
      integral (C j) (\<alpha> j)"
  have "\<exists>z. ?P z"
    using chart_i by blast
  then have "?P (SOME z. ?P z)"
    by (rule someI_ex)
  then obtain j L where chart_j: "admissible_body_single_chart \<alpha> j L"
    and eq: "(SOME z. ?P z) = integral (C j) (\<alpha> j)"
    by blast
  have "i \<in> I"
    and support_i: "body_form_support \<alpha> \<subseteq> K"
    and "K \<subseteq> D i"
    using chart_i
    by (auto simp: admissible_body_single_chart_def)
  have "j \<in> I"
    and support_j: "body_form_support \<alpha> \<subseteq> L"
    and "L \<subseteq> D j"
    and "\<alpha> j absolutely_integrable_on C j"
    using chart_j
    by (auto simp: admissible_body_single_chart_def)
  have "integral (C j) (\<alpha> j) = integral (C i) (\<alpha> i)"
    by (rule body_single_chart_integral_independent
      [OF \<open>j \<in> I\<close> \<open>i \<in> I\<close> compatible positive smooth[OF \<open>j \<in> I\<close> \<open>i \<in> I\<close>]
        support_j \<open>L \<subseteq> D j\<close> support_i \<open>K \<subseteq> D i\<close>])
       (use chart_i in
        \<open>auto simp: admissible_body_single_chart_def\<close>)
  with eq show ?thesis
    by (simp only: integral_body_single_top_def)
qed

lemma body_chart_lborel_eq_integral:
  fixes f :: "real \<times> 'e \<Rightarrow> real"
  assumes "i \<in> I"
    and integrable: "f absolutely_integrable_on C i"
    and continuous: "continuous_on (C i) f"
  shows "(LINT x : C i | lborel. f x) = integral (C i) f"
proof -
  obtain U where "open U"
    and chart_domain: "C i = closed_halfspace \<inter> U"
    using halfspace_chart.open_C[OF chart[OF \<open>i \<in> I\<close>]]
    by (auto simp: openin_open)
  have chart_borel: "C i \<in> sets borel"
    using \<open>C i = closed_halfspace \<inter> U\<close> \<open>open U\<close> borel_closed[OF closed_closed_halfspace]
    by auto
  have "(\<lambda>x. indicator (C i) x *\<^sub>R f x) \<in> borel_measurable lborel"
    using borel_measurable_continuous_on_indicator
      [OF chart_borel continuous]
    by (simp add: sets_lborel)
  with integrable have lborel_int: "set_integrable lborel (C i) f"
    by (simp add: absolutely_integrable_on_def
      set_integrable_def integrable_completion)
  show ?thesis
    by (rule set_borel_integral_eq_integral[OF lborel_int])
qed

end

lemma finite_compact_chart_partition:
  fixes X :: "'a::topological_space set"
    and D :: "'i \<Rightarrow> 'a set"
  assumes "finite F"
    and cover: "K \<subseteq> (\<Union>i\<in>F. Q i)"
    and cutoff: "\<And>i. i \<in> F \<Longrightarrow> \<exists>r L. continuous_on X r \<and> closed L \<and>
        {p\<in>X. r p \<noteq> (0::real)} \<subseteq> L \<and> L \<subseteq> D i \<and> (\<forall>p\<in>Q i. r p = 1)"
    and "\<And>i. i \<in> F \<Longrightarrow> Q i \<subseteq> X"
  shows "\<exists>\<phi> :: 'i \<Rightarrow> 'a \<Rightarrow> real. (\<forall>p\<in>K. (\<Sum>i\<in>F. \<phi> i p) = 1) \<and>
    (\<forall>i\<in>F. continuous_on X (\<phi> i)) \<and> (\<forall>i\<in>F. \<exists>L. closed L \<and>
      {p\<in>X. \<phi> i p \<noteq> 0} \<subseteq> L \<and> L \<subseteq> D i)"
proof -
  let ?P = "\<lambda>i z. continuous_on X (fst z) \<and> closed (snd z) \<and>
      {p\<in>X. fst z p \<noteq> (0::real)} \<subseteq> snd z \<and> snd z \<subseteq> D i \<and> (\<forall>p\<in>Q i. fst z p = 1)"
  let ?h = "\<lambda>i. SOME z. ?P i z"
  let ?r = "\<lambda>i. fst (?h i)"
  let ?L = "\<lambda>i. snd (?h i)"
  have data: "?P i (?h i)" if "i \<in> F" for i
    by (rule someI_ex) (use cutoff[OF that] in auto)
  let ?w = "\<lambda>i p. max 0 (?r i p)"
  let ?R = "\<lambda>p. \<Sum>i\<in>F. ?w i p"
  let ?\<phi> = "\<lambda>i p. ?w i p / max 1 (?R p)"
  have nonneg: "0 \<le> ?w i p" for i p by simp
  have R_pos: "1 \<le> ?R p" if "p \<in> K" for p
  proof -
    obtain i where "i \<in> F" "p \<in> Q i"
      using cover \<open>p \<in> K\<close> by auto
    have "?w i p = 1"
      using data[OF \<open>i \<in> F\<close>] \<open>p \<in> Q i\<close> by auto
    have "?w i p \<le> ?R p"
      by (rule member_le_sum[OF \<open>i \<in> F\<close> _ \<open>finite F\<close>])
         (use nonneg in auto)
    then show ?thesis using \<open>?w i p = 1\<close> by simp
  qed
  have unity: "(\<Sum>i\<in>F. ?\<phi> i p) = 1" if "p \<in> K" for p
    using R_pos[OF that]
    by (simp add: sum_divide_distrib[symmetric])
  have contR: "continuous_on X ?R"
    using data by (auto intro!: continuous_intros)
  have cont: "continuous_on X (?\<phi> i)" if "i \<in> F" for i
  proof -
    have "continuous_on X (?w i)"
      using data[OF that] by (auto intro!: continuous_intros)
    moreover have "continuous_on X (\<lambda>p. max 1 (?R p))"
      using contR by (auto intro!: continuous_intros)
    ultimately show ?thesis
      by (auto intro!: continuous_intros)
  qed
  have support: "\<exists>T. closed T \<and> {p\<in>X. ?\<phi> i p \<noteq> 0} \<subseteq> T \<and> T \<subseteq> D i"
    if "i \<in> F" for i
    by (rule exI[of _ "?L i"]) (use data[OF that] in auto)
  show ?thesis
    by (rule exI[where x="?\<phi>"])
       (use unity cont support in auto)
qed

lemma compact_support_chart_partition:
  fixes X :: "'a::t2_space set"
    and D :: "'i \<Rightarrow> 'a set"
  assumes loc: "locally_compact_space (top_of_set X)"
    and haus: "Hausdorff_space (top_of_set X)"
    and "compact K"
    and "K \<subseteq> X"
    and cover: "K \<subseteq> (\<Union>i\<in>I. D i)"
    and openD: "\<And>i. i \<in> I \<Longrightarrow> openin (top_of_set X) (D i)"
    and cutoff: "\<And>i Q. i \<in> I \<Longrightarrow> compact Q \<Longrightarrow> Q \<subseteq> D i \<Longrightarrow> \<exists>r L. continuous_on X r \<and>
        closed L \<and> {p\<in>X. r p \<noteq> (0::real)} \<subseteq> L \<and> L \<subseteq> D i \<and> (\<forall>p\<in>Q. r p = 1)"
  obtains \<phi> :: "'i \<Rightarrow> 'a \<Rightarrow> real" and F where
    "finite F" "F \<subseteq> I"
    "\<And>p. p \<in> K \<Longrightarrow> (\<Sum>i\<in>F. \<phi> i p) = 1"
    "\<And>i. i \<in> F \<Longrightarrow> continuous_on X (\<phi> i)"
    "\<And>i. i \<in> F \<Longrightarrow> \<exists>L. closed L \<and> {p\<in>X. \<phi> i p \<noteq> 0} \<subseteq> L \<and> L \<subseteq> D i"
proof -
  have compactin: "compactin (top_of_set X) K"
    using \<open>compact K\<close> \<open>K \<subseteq> X\<close> by (simp add: compactin_subtopology)
  obtain F Q where F: "finite F" "F \<subseteq> I"
    and coverQ: "K \<subseteq> (\<Union>i\<in>F. Q i)"
    and compactQ: "\<And>i. i \<in> F \<Longrightarrow> compactin (top_of_set X) (Q i)"
    and QD: "\<And>i. i \<in> F \<Longrightarrow> Q i \<subseteq> D i"
    using finite_compact_chart_refinement
      [OF loc haus compactin cover openD] by blast
  have cutoffQ: "\<exists>r L. continuous_on X r \<and> closed L \<and>
      {p\<in>X. r p \<noteq> (0::real)} \<subseteq> L \<and> L \<subseteq> D i \<and> (\<forall>p\<in>Q i. r p = 1)"
    if "i \<in> F" for i
    by (rule cutoff[OF _ _ QD[OF that]])
       (use \<open>F \<subseteq> I\<close> compactQ[OF that] that in \<open>auto simp: compactin_subtopology\<close>)
  have QX: "Q i \<subseteq> X" if "i \<in> F" for i
    using compactQ[OF that] by (simp add: compactin_subtopology)
  let ?P = "\<lambda>\<phi> :: 'i \<Rightarrow> 'a \<Rightarrow> real. (\<forall>p\<in>K. (\<Sum>i\<in>F. \<phi> i p) = 1) \<and>
    (\<forall>i\<in>F. continuous_on X (\<phi> i)) \<and> (\<forall>i\<in>F. \<exists>L. closed L \<and>
      {p\<in>X. \<phi> i p \<noteq> 0} \<subseteq> L \<and> L \<subseteq> D i)"
  have "\<exists>\<phi>. ?P \<phi>"
    by (rule finite_compact_chart_partition[OF \<open>finite F\<close> coverQ])
       (use cutoffQ QX in auto)
  then obtain \<phi> where "?P \<phi>" by blast
  show thesis
    by (rule that[where \<phi>=\<phi> and F=F])
       (use F \<open>?P \<phi>\<close> in auto)
qed

lemma continuous_cutoff_on_locally_compact_set:
  fixes X :: "'a::t2_space set"
  assumes loc: "locally_compact_space (top_of_set X)"
    and open_W: "openin (top_of_set X) W" and "compact K" and "K \<subseteq> W"
  obtains f :: "'a \<Rightarrow> real" and L where "continuous_on X f" "closed L"
    "{p\<in>X. f p \<noteq> 0} \<subseteq> L" "L \<subseteq> W" "\<And>p. p \<in> K \<Longrightarrow> f p = 1"
proof -
  let ?X = "top_of_set X"
  have "compactin ?X K"
    using \<open>compact K\<close> \<open>K \<subseteq> W\<close> openin_subset[OF open_W]
    by (auto simp: compactin_subtopology)
  obtain V L where "openin ?X V" "compactin ?X L" "K \<subseteq> V" "V \<subseteq> L" "L \<subseteq> W"
    by (rule compactin_open_compact_collar[OF loc Hausdorff_space_top_of_set
          \<open>compactin ?X K\<close> open_W \<open>K \<subseteq> W\<close>])
  have regular: "completely_regular_space ?X"
    by (rule locally_compact_regular_imp_completely_regular_space[OF loc])
       (simp add: Hausdorff_space_top_of_set)
  have "closedin ?X (X - V)" using \<open>openin ?X V\<close> by (simp add: closedin_diff)
  moreover have "disjnt K (X - V)" using \<open>K \<subseteq> V\<close> by (auto simp: disjnt_def)
  ultimately obtain f :: "'a \<Rightarrow> real" where cont: "continuous_map ?X euclidean f"
    and zero: "f ` (X - V) \<subseteq> {0}" and one: "f ` K \<subseteq> {1}"
    using Urysohn_completely_regular_compact_closed_alt[OF regular \<open>compactin ?X K\<close>]
    by blast
  have "closed L"
    using \<open>compactin ?X L\<close>
    by (simp add: compactin_subtopology compact_imp_closed)
  with cont zero one \<open>V \<subseteq> L\<close> \<open>L \<subseteq> W\<close> show thesis
    by (intro that[of f L]) (auto, blast)
qed

locale smooth_oriented_C2_halfspace_atlas =
  positively_oriented_C2_halfspace_atlas
    M I D C to_chart from_chart
  for M :: "'a::t2_space set"
    and I :: "'i set"
    and D :: "'i \<Rightarrow> 'a set"
    and C :: "'i \<Rightarrow> (real \<times> 'e::euclidean_space) set"
    and to_chart :: "'i \<Rightarrow> 'a \<Rightarrow> real \<times> 'e"
    and from_chart :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> 'a" +
  assumes smooth_interior_transition: "\<And>i j. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow>
    Ck_on 2 (coordinate_transition i j)
      (coordinate_overlap i j \<inter> open_halfspace)"
    and positive_interior_transition: "\<And>i j x. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow>
    x \<in> coordinate_overlap i j \<inter> open_halfspace
      \<Longrightarrow> 0 < eucl.det (frechet_derivative (coordinate_transition i j) (at x))"
begin

lemma boundary_carrier_completely_regular:
  "completely_regular_space (top_of_set boundary_carrier)"
  by (rule locally_compact_regular_imp_completely_regular_space
    [OF boundary_carrier_locally_compact])
     (rule disjI1, rule Hausdorff_space_top_of_set)

lemma carrier_completely_regular:
  "completely_regular_space (top_of_set M)"
  by (rule locally_compact_regular_imp_completely_regular_space
    [OF carrier_locally_compact])
     (rule disjI1, rule Hausdorff_space_top_of_set)

lemma carrier_single_chart_cutoff:
  assumes "i \<in> I" and "compact K"
    and "K \<subseteq> D i"
  obtains \<phi> :: "'a \<Rightarrow> real" and L where
    "continuous_on M \<phi>"
    "closed L"
    "{p\<in>M. \<phi> p \<noteq> 0} \<subseteq> L"
    "L \<subseteq> D i"
    "\<And>p. p \<in> K \<Longrightarrow> \<phi> p = 1"
  by (rule continuous_cutoff_on_locally_compact_set[OF carrier_locally_compact
        halfspace_chart.open_D[OF chart[OF \<open>i \<in> I\<close>]] \<open>compact K\<close> \<open>K \<subseteq> D i\<close>])
     (rule that)

lemma boundary_single_chart_cutoff:
  assumes "i \<in> I" and "compact K"
    and Kchart: "K \<subseteq> boundary_carrier \<inter> D i"
  obtains \<phi> :: "'a \<Rightarrow> real" and L where
    "continuous_on boundary_carrier \<phi>"
    "closed L"
    "{p\<in>boundary_carrier. \<phi> p \<noteq> 0} \<subseteq> L"
    "L \<subseteq> boundary_carrier \<inter> D i"
    "\<And>p. p \<in> K \<Longrightarrow> \<phi> p = 1"
  by (rule continuous_cutoff_on_locally_compact_set[OF boundary_carrier_locally_compact
        boundary_chart_domain_open[OF \<open>i \<in> I\<close>] \<open>compact K\<close> \<open>K \<subseteq> boundary_carrier \<inter> D i\<close>])
     (rule that)

theorem boundary_partition_exists:
  assumes "compact K"
    and KB: "K \<subseteq> boundary_carrier"
    and support: "boundary_form_support \<alpha> \<subseteq> K"
  shows "\<exists>\<phi> F. admissible_boundary_partition \<alpha> \<phi> F \<and> (\<forall>p\<in>K. (\<Sum>i\<in>F. \<phi> i p) = 1)"
proof -
  let ?E = "\<lambda>i. boundary_carrier \<inter> D i"
  have coverK: "K \<subseteq> (\<Union>i\<in>I. ?E i)"
    using KB cover boundary_subset_carrier by auto
  have openE: "openin (top_of_set boundary_carrier) (?E i)" if "i \<in> I" for i
    by (rule boundary_chart_domain_open[OF that])
  have cutoff: "\<exists>r L. continuous_on boundary_carrier r \<and> closed L \<and>
      {p\<in>boundary_carrier. r p \<noteq> (0::real)} \<subseteq> L \<and> L \<subseteq> ?E i \<and> (\<forall>p\<in>Q. r p = 1)"
    if "i \<in> I" and "compact Q" and "Q \<subseteq> ?E i" for i Q
    by (rule boundary_single_chart_cutoff[OF that]) blast
  show ?thesis
  proof (rule compact_support_chart_partition
      [OF boundary_carrier_locally_compact Hausdorff_space_top_of_set \<open>compact K\<close> KB
        coverK openE cutoff])
    fix \<phi> :: "'i \<Rightarrow> 'a \<Rightarrow> real" and F
    assume F: "finite F" "F \<subseteq> I"
      and unity: "\<And>p. p \<in> K \<Longrightarrow> (\<Sum>i\<in>F. \<phi> i p) = 1"
      and cont: "\<And>i. i \<in> F \<Longrightarrow> continuous_on boundary_carrier (\<phi> i)"
      and local: "\<And>i. i \<in> F \<Longrightarrow>
          \<exists>L. closed L \<and> {p\<in>boundary_carrier. \<phi> i p \<noteq> 0} \<subseteq> L \<and> L \<subseteq> ?E i"
    have part: "admissible_boundary_partition \<alpha> \<phi> F"
      using F unity cont local support
      by (auto simp: admissible_boundary_partition_def)
    show ?thesis
      by (rule exI[where x=\<phi>], rule exI[where x=F], intro conjI)
         (use part unity in auto)
  qed
qed

lemma boundary_top_coeff_compatible_add:
  assumes "boundary_top_coeff_compatible \<alpha>"
    and "boundary_top_coeff_compatible \<beta>"
  shows "boundary_top_coeff_compatible (\<lambda>i y. \<alpha> i y + \<beta> i y)"
  using assms
  by (auto simp: boundary_top_coeff_compatible_def pull_top_def algebra_simps)

lemma boundary_form_support_add:
  "boundary_form_support (\<lambda>i y. \<alpha> i y + \<beta> i y)
    \<subseteq> boundary_form_support \<alpha> \<union> boundary_form_support \<beta>"
  by (auto simp: boundary_form_support_def)

theorem integral_boundary_top_add:
  assumes compatible_\<alpha>: "boundary_top_coeff_compatible \<alpha>"
    and compatible_\<beta>: "boundary_top_coeff_compatible \<beta>"
    and compact_\<alpha>: "compact K_\<alpha>"
    and compact_\<beta>: "compact K_\<beta>"
    and K_\<alpha>: "K_\<alpha> \<subseteq> boundary_carrier"
    and K_\<beta>: "K_\<beta> \<subseteq> boundary_carrier"
    and support_\<alpha>: "boundary_form_support \<alpha> \<subseteq> K_\<alpha>"
    and support_\<beta>: "boundary_form_support \<beta> \<subseteq> K_\<beta>"
    and cont_\<alpha>: "\<And>i. i \<in> I \<Longrightarrow> continuous_on (halfspace_face (C i)) (\<alpha> i)"
    and cont_\<beta>: "\<And>i. i \<in> I \<Longrightarrow> continuous_on (halfspace_face (C i)) (\<beta> i)"
  shows "integral_boundary_top (\<lambda>i y. \<alpha> i y + \<beta> i y) =
    integral_boundary_top \<alpha> + integral_boundary_top \<beta>"
proof -
  let ?\<gamma> = "\<lambda>i y. \<alpha> i y + \<beta> i y"
  let ?K = "K_\<alpha> \<union> K_\<beta>"
  have "compact ?K"
    by (rule compact_Un[OF compact_\<alpha> compact_\<beta>])
  have KB: "?K \<subseteq> boundary_carrier"
    using K_\<alpha> K_\<beta> by auto
  have compat: "boundary_top_coeff_compatible ?\<gamma>"
    by (rule boundary_top_coeff_compatible_add[OF compatible_\<alpha> compatible_\<beta>])
  have support: "boundary_form_support ?\<gamma> \<subseteq> ?K"
    using boundary_form_support_add[of \<alpha> \<beta>]
      support_\<alpha> support_\<beta> by auto
  have cont: "continuous_on (halfspace_face (C i)) (?\<gamma> i)" if "i \<in> I" for i
    using cont_\<alpha>[OF that] cont_\<beta>[OF that]
    by (auto intro!: continuous_intros)
  obtain \<phi> F where partition: "admissible_boundary_partition ?\<gamma> \<phi> F"
    and unity: "\<forall>p\<in>?K. (\<Sum>i\<in>F. \<phi> i p) = 1"
    using boundary_partition_exists[OF \<open>compact ?K\<close> KB support] by blast
  have partition_\<alpha>: "admissible_boundary_partition \<alpha> \<phi> F"
    using partition unity support_\<alpha>
    by (auto simp: admissible_boundary_partition_def)
  have partition_\<beta>: "admissible_boundary_partition \<beta> \<phi> F"
    using partition unity support_\<beta>
    by (auto simp: admissible_boundary_partition_def)
  have int_\<alpha>: "weight_boundary_coeff (\<phi> i) \<alpha> i
      absolutely_integrable_on halfspace_face (C i)"
    if "i \<in> F" for i
  proof -
    obtain L where "closed L"
      and weight_support: "{p\<in>boundary_carrier. \<phi> i p \<noteq> 0} \<subseteq> L"
      and chart_support: "L \<subseteq> boundary_carrier \<inter> D i"
      and cont_\<phi>: "continuous_on boundary_carrier (\<phi> i)"
      using partition \<open>i \<in> F\<close>
      by (auto simp: admissible_boundary_partition_def)
    have "i \<in> I"
      using partition \<open>i \<in> F\<close>
      by (auto simp: admissible_boundary_partition_def)
    show ?thesis
      by (rule boundary_weight_absolutely_integrable
        [OF compatible_\<alpha> \<open>i \<in> I\<close> compact_\<alpha> support_\<alpha> \<open>closed L\<close>
          weight_support _ cont_\<phi> cont_\<alpha>[OF \<open>i \<in> I\<close>]])
         (use chart_support in auto)
  qed
  have int_\<beta>: "weight_boundary_coeff (\<phi> i) \<beta> i
      absolutely_integrable_on halfspace_face (C i)"
    if "i \<in> F" for i
  proof -
    obtain L where "closed L"
      and weight_support: "{p\<in>boundary_carrier. \<phi> i p \<noteq> 0} \<subseteq> L"
      and chart_support: "L \<subseteq> boundary_carrier \<inter> D i"
      and cont_\<phi>: "continuous_on boundary_carrier (\<phi> i)"
      using partition \<open>i \<in> F\<close>
      by (auto simp: admissible_boundary_partition_def)
    have "i \<in> I"
      using partition \<open>i \<in> F\<close>
      by (auto simp: admissible_boundary_partition_def)
    show ?thesis
      by (rule boundary_weight_absolutely_integrable
        [OF compatible_\<beta> \<open>i \<in> I\<close> compact_\<beta> support_\<beta> \<open>closed L\<close>
          weight_support _ cont_\<phi> cont_\<beta>[OF \<open>i \<in> I\<close>]])
         (use chart_support in auto)
  qed
  have "integral (halfspace_face (C i))
      (weight_boundary_coeff (\<phi> i) ?\<gamma> i) =
    integral (halfspace_face (C i)) (weight_boundary_coeff (\<phi> i) \<alpha> i) +
    integral (halfspace_face (C i)) (weight_boundary_coeff (\<phi> i) \<beta> i)"
    if "i \<in> F" for i
  proof -
    have int_a: "weight_boundary_coeff (\<phi> i) \<alpha> i
        integrable_on halfspace_face (C i)"
      using int_\<alpha>[OF that]
      by (simp add: absolutely_integrable_on_def)
    have int_b: "weight_boundary_coeff (\<phi> i) \<beta> i
        integrable_on halfspace_face (C i)"
      using int_\<beta>[OF that]
      by (simp add: absolutely_integrable_on_def)
    show ?thesis
      using integral_add[OF int_a int_b]
      by (simp add: weight_boundary_coeff_def[abs_def] algebra_simps)
  qed
  then have "boundary_chart_partition_integral ?\<gamma> \<phi> F =
      boundary_chart_partition_integral \<alpha> \<phi> F +
      boundary_chart_partition_integral \<beta> \<phi> F"
    by (simp add: boundary_chart_partition_integral_def sum.distrib)
  then show ?thesis
    using integral_boundary_top_eq_partition
      [OF compat \<open>compact ?K\<close> support cont partition]
      integral_boundary_top_eq_partition
      [OF compatible_\<alpha> compact_\<alpha> support_\<alpha>
        cont_\<alpha> partition_\<alpha>]
      integral_boundary_top_eq_partition
      [OF compatible_\<beta> compact_\<beta> support_\<beta>
        cont_\<beta> partition_\<beta>]
    by simp
qed

lemma boundary_top_coeff_compatible_scale:
  assumes "boundary_top_coeff_compatible \<alpha>"
  shows "boundary_top_coeff_compatible (\<lambda>i y. c * \<alpha> i y)"
  using assms
  by (auto simp: boundary_top_coeff_compatible_def pull_top_def algebra_simps)

lemma boundary_form_support_scale:
  "boundary_form_support (\<lambda>i y. c * \<alpha> i y) \<subseteq> boundary_form_support \<alpha>"
  by (auto simp: boundary_form_support_def)

theorem integral_boundary_top_scale:
  assumes compatible: "boundary_top_coeff_compatible \<alpha>"
    and compact: "compact K"
    and KB: "K \<subseteq> boundary_carrier"
    and support: "boundary_form_support \<alpha> \<subseteq> K"
    and cont: "\<And>i. i \<in> I \<Longrightarrow> continuous_on (halfspace_face (C i)) (\<alpha> i)"
  shows "integral_boundary_top (\<lambda>i y. c * \<alpha> i y) = c * integral_boundary_top \<alpha>"
proof -
  let ?\<gamma> = "\<lambda>i y. c * \<alpha> i y"
  have compat_\<gamma>: "boundary_top_coeff_compatible ?\<gamma>"
    by (rule boundary_top_coeff_compatible_scale[OF compatible])
  have support_\<gamma>: "boundary_form_support ?\<gamma> \<subseteq> K"
    using boundary_form_support_scale[of c \<alpha>] support by auto
  have cont_\<gamma>: "continuous_on (halfspace_face (C i)) (?\<gamma> i)" if "i \<in> I" for i
    using cont[OF that] by (auto intro!: continuous_intros)
  obtain \<phi> F where partition: "admissible_boundary_partition \<alpha> \<phi> F"
    using boundary_partition_exists[OF compact KB support] by blast
  then have partition_\<gamma>: "admissible_boundary_partition ?\<gamma> \<phi> F"
    using boundary_form_support_scale[of c \<alpha>]
    by (auto simp: admissible_boundary_partition_def)
  have "integral (halfspace_face (C i))
      (weight_boundary_coeff (\<phi> i) ?\<gamma> i) =
    c * integral (halfspace_face (C i)) (weight_boundary_coeff (\<phi> i) \<alpha> i)" for i
    using integral_cmul[of "halfspace_face (C i)" c "weight_boundary_coeff (\<phi> i) \<alpha> i"]
    by (simp add: weight_boundary_coeff_def[abs_def] algebra_simps scaleR_conv_of_real)
  then have "boundary_chart_partition_integral ?\<gamma> \<phi> F =
      c * boundary_chart_partition_integral \<alpha> \<phi> F"
    by (simp add: boundary_chart_partition_integral_def sum_distrib_left)
  then show ?thesis
    using integral_boundary_top_eq_partition
      [OF compat_\<gamma> compact support_\<gamma>
        cont_\<gamma> partition_\<gamma>]
      integral_boundary_top_eq_partition
      [OF compatible compact support cont partition]
    by simp
qed

theorem integral_boundary_top_compact_local_chart:
  assumes "i \<in> I"
    and "boundary_top_coeff_compatible \<alpha>"
    and "compact K"
    and Kchart: "K \<subseteq> boundary_carrier \<inter> D i"
    and support: "boundary_form_support \<alpha> \<subseteq> K"
    and "\<And>j. j \<in> I \<Longrightarrow> continuous_on (halfspace_face (C j)) (\<alpha> j)"
  shows "integral_boundary_top \<alpha> = integral (halfspace_face (C i)) (\<alpha> i)"
proof -
  have KB: "K \<subseteq> boundary_carrier"
    using Kchart by auto
  obtain \<phi> F where "admissible_boundary_partition \<alpha> \<phi> F"
    using boundary_partition_exists[OF \<open>compact K\<close> KB support] by blast
  with assms show ?thesis
    by (rule integral_boundary_top_local_chart)
qed

lemma boundary_single_chart_partition_exists:
  assumes "admissible_boundary_single_chart \<alpha> i K"
  shows "\<exists>\<phi> F. admissible_boundary_partition \<alpha> \<phi> F"
  using assms boundary_partition_exists[of K \<alpha>]
  by (auto simp: admissible_boundary_single_chart_def)

theorem integral_boundary_single_top_eq_top_chart:
  assumes chart_i: "admissible_boundary_single_chart \<alpha> i K"
    and "boundary_top_coeff_compatible \<alpha>"
    and "\<And>j. j \<in> I \<Longrightarrow> continuous_on (halfspace_face (C j)) (\<alpha> j)"
  shows "integral_boundary_single_top \<alpha> = integral_boundary_top \<alpha>"
proof -
  obtain \<phi> F where "admissible_boundary_partition \<alpha> \<phi> F"
    using boundary_single_chart_partition_exists
      [OF chart_i] by blast
  with assms show ?thesis
    by (rule integral_boundary_single_top_eq_partition)
qed

lemma exterior_top_zero_off_near_support:
  fixes A :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> real \<times> 'e"
  assumes i: "i \<in> I"
    and "compact K"
    and support: "near_top_form_support A \<subseteq> K"
    and x: "x \<in> C i \<inter> open_halfspace"
    and out: "from_chart i x \<notin> K"
  shows "product_exterior_top (A i) x = 0"
proof -
  have "closed K"
    by (rule compact_imp_closed[OF \<open>compact K\<close>])
  let ?V = "D i - K"
  have Vopen: "openin (top_of_set (D i)) ?V"
    using \<open>closed K\<close>
    by (auto simp: openin_open)
  let ?E = "to_chart i ` ?V"
  have "openin (top_of_set (C i)) ?E"
    by (rule homeomorphism_imp_open_map[OF halfspace_chart.homeo[OF chart[OF i]]
        Vopen])
  then obtain U where U: "open U" "?E = C i \<inter> U"
    by (auto simp: openin_open)
  have Ci_open: "open (C i \<inter> open_halfspace)"
    by (rule open_Int_open_halfspace[OF halfspace_chart.open_C[OF chart[OF i]]])
  let ?W = "U \<inter> (C i \<inter> open_halfspace)"
  have "open ?W"
    using \<open>open U\<close> Ci_open by auto
  have "x \<in> ?W"
  proof -
    have "from_chart i x \<in> D i"
      using x halfspace_chart.inverse_image[OF chart[OF i]] by auto
    moreover have "to_chart i (from_chart i x) = x"
      using x halfspace_chart.from_to[OF chart[OF i]] by auto
    ultimately have "x \<in> ?E"
      using out by (metis DiffI image_eqI)
    then show ?thesis using U x by auto
  qed
  have "A i q = 0" if "q \<in> ?W" for q
  proof (rule ccontr)
    assume "A i q \<noteq> 0"
    have "q \<in> C i" using that by auto
    then have qD: "from_chart i q \<in> D i"
      using halfspace_chart.inverse_image[OF chart[OF i]] by auto
    have qout: "from_chart i q \<notin> K"
      using \<open>q \<in> ?W\<close> U halfspace_chart.to_from[OF chart[OF i]] by force
    have "from_chart i q \<in> M"
      using qD domain_subset_carrier[OF i] by auto
    then have "from_chart i q \<in> near_top_form_support A"
      using qD \<open>A i q \<noteq> 0\<close>
        halfspace_chart.from_to[OF chart[OF i] \<open>q \<in> C i\<close>] i
      by (auto simp: near_top_form_support_def)
    then show False using support qout by auto
  qed
  with \<open>open ?W\<close> \<open>x \<in> ?W\<close> have deriv: "frechet_derivative (A i) (at x) =
      frechet_derivative (\<lambda>p. 0) (at x)"
    by (rule frechet_derivative_transform_within_open)
  show ?thesis
    by (simp add: product_exterior_top_def deriv)
qed

lemma exterior_top_support_subset:
  fixes A :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> real \<times> 'e"
  assumes "compact K"
    and support: "near_top_form_support A \<subseteq> K"
    and body_coeff: "\<And>i x. i \<in> I \<Longrightarrow> x \<in> C i \<inter> open_halfspace \<Longrightarrow> body i x =
        product_exterior_top (A i) x"
  shows "body_form_support body \<subseteq> K"
proof
  fix p
  assume "p \<in> body_form_support body"
  then obtain i where "i \<in> I" "p \<in> D i"
    and coeff_nonzero: "body i (to_chart i p) \<noteq> 0"
    and p_int: "p \<in> interior_carrier"
    by (auto simp: body_form_support_def)
  have xC: "to_chart i p \<in> C i"
    using halfspace_chart.chart_image[OF chart[OF \<open>i \<in> I\<close>]]
      \<open>p \<in> D i\<close> by auto
  have x_open: "to_chart i p \<in> open_halfspace"
    using body_interior_chart_classify[OF \<open>i \<in> I\<close> \<open>p \<in> D i\<close>]
      p_int by (simp add: open_halfspace_def)
  have p_eq: "from_chart i (to_chart i p) = p"
    by (rule halfspace_chart.to_from[OF chart[OF \<open>i \<in> I\<close>] \<open>p \<in> D i\<close>])
  show "p \<in> K"
  proof (rule ccontr)
    assume "p \<notin> K"
    then have out: "from_chart i (to_chart i p) \<notin> K"
      using p_eq by simp
    have "product_exterior_top (A i) (to_chart i p) = 0"
      by (rule exterior_top_zero_off_near_support[OF \<open>i \<in> I\<close> \<open>compact K\<close> support])
         (use xC x_open out in auto)
    then show False
      using body_coeff[OF \<open>i \<in> I\<close>] xC x_open coeff_nonzero by auto
  qed
qed

lemma body_chart_coeff_absolutely_integrable:
  assumes i: "i \<in> I"
    and "compact K"
    and "K \<subseteq> D i"
    and support: "body_form_support body \<subseteq> K"
    and continuous: "continuous_on (C i) (body i)"
  shows "body i absolutely_integrable_on C i"
proof -
  let ?Kc = "to_chart i ` K"
  have to_cont: "continuous_on K (to_chart i)"
    by (rule continuous_on_subset[OF homeomorphism_cont1
        [OF halfspace_chart.homeo[OF chart[OF i]]] \<open>K \<subseteq> D i\<close>])
  have "compact ?Kc"
    by (rule compact_continuous_image[OF to_cont \<open>compact K\<close>])
  have "?Kc \<subseteq> C i"
    using \<open>K \<subseteq> D i\<close>
      halfspace_chart.chart_image[OF chart[OF i]]
    by auto
  with continuous have coeff_cont: "continuous_on ?Kc (body i)"
    by (rule continuous_on_subset)
  have int_Kc: "body i absolutely_integrable_on ?Kc"
    by (rule absolutely_integrable_compact_support
      [OF \<open>compact ?Kc\<close> coeff_cont subset_refl])
       simp
  have zero_interior: "body i x = 0"
    if "x \<in> C i \<inter> open_halfspace" "x \<notin> ?Kc" for x
  proof (rule ccontr)
    assume "body i x \<noteq> 0"
    have pD: "from_chart i x \<in> D i"
      using that halfspace_chart.inverse_image
        [OF chart[OF i]] by auto
    have p_int: "from_chart i x \<in> interior_carrier"
      using body_interior_chart_classify[OF i pD]
        halfspace_chart.from_to[OF chart[OF i]]
        that by (auto simp: open_halfspace_def)
    have xeq: "to_chart i (from_chart i x) = x"
      using that halfspace_chart.from_to[OF chart[OF i]] by auto
    with p_int pD \<open>body i x \<noteq> 0\<close> i have "from_chart i x \<in> body_form_support body"
      by (auto simp: body_form_support_def intro!: bexI[where x=i])
    with support have "from_chart i x \<in> K"
      by auto
    then have "x \<in> ?Kc"
      using xeq by (metis image_eqI)
    then show False using that by auto
  qed
  have negligible_extra: "negligible {x \<in> C i - ?Kc. body i x \<noteq> 0}"
  proof (rule negligible_subset[OF negligible_product_face])
    show "{x \<in> C i - ?Kc. body i x \<noteq> 0} \<subseteq> {p. fst p = 0}"
    proof
      fix x
      assume x: "x \<in> {x \<in> C i - ?Kc. body i x \<noteq> 0}"
      then have "0 \<le> fst x"
        using halfspace_chart.codomain_subset_halfspace
            [OF chart[OF i]]
        by (auto simp: closed_halfspace_def)
      have "\<not> 0 < fst x"
        using x by (auto simp: open_halfspace_def zero_interior)
      then show "x \<in> {p. fst p = 0}"
        using \<open>0 \<le> fst x\<close> by auto
    qed
  qed
  have negligible_reverse: "negligible {x \<in> ?Kc - C i. body i x \<noteq> 0}"
    by (rule negligible_subset[OF negligible_empty]) (use \<open>?Kc \<subseteq> C i\<close> in auto)
  show ?thesis
    by (rule absolutely_integrable_spike_set
      [OF int_Kc negligible_reverse negligible_extra])
qed

lemma body_transition_C2:
  assumes "i \<in> I" "j \<in> I"
  shows "Ck_on 2 (coordinate_transition i j) (body_overlap i j)"
  using smooth_interior_transition[OF assms]
  by (simp only: body_overlap_def)

lemma positive_body_transition:
  assumes "i \<in> I" "j \<in> I"
    "x \<in> body_overlap i j"
  shows "0 < eucl.det (frechet_derivative (coordinate_transition i j) (at x))"
  using assms unfolding body_overlap_def by (rule positive_interior_transition)

lemma body_transition_homeomorphism:
  assumes i: "i \<in> I" and j: "j \<in> I"
  shows "homeomorphism (body_overlap i j)
    (body_overlap j i) (coordinate_transition i j) (coordinate_transition j i)"
proof (intro homeomorphismI)
  show "continuous_on (body_overlap i j) (coordinate_transition i j)"
    "continuous_on (body_overlap j i) (coordinate_transition j i)"
    using Ck_on_imp_continuous_on body_transition_C2 i j by blast+
  show "coordinate_transition i j ` body_overlap i j \<subseteq> body_overlap j i"
    "coordinate_transition j i ` body_overlap j i \<subseteq> body_overlap i j"
    by (simp_all add: coordinate_transition_body_image i j)
  show "\<And>x. x \<in> body_overlap i j \<Longrightarrow>
      coordinate_transition j i (coordinate_transition i j x) = x"
    "\<And>x. x \<in> body_overlap j i \<Longrightarrow>
      coordinate_transition i j (coordinate_transition j i x) = x"
    by (simp_all add: body_overlap_def coordinate_transition_inverse i j)
qed

lemma geometric_interior_pull_eq_transition:
  fixes A :: "real \<times> 'e \<Rightarrow> real \<times> 'e"
  assumes i: "i \<in> I" and j: "j \<in> I"
    and C2F: "Ck_on 2 F U"
    and local: "\<forall>x\<in>U \<inter> closed_halfspace. F x \<in> V \<and> G (F x) =
        x \<and> F x \<in> closed_halfspace \<and> F x = coordinate_transition i j x"
    and q: "q \<in> U \<inter> body_overlap i j"
  shows "product_pull_near_top F G A q = product_pull_near_top
      (coordinate_transition i j) (coordinate_transition j i) A q"
proof -
  let ?W = "U \<inter> body_overlap i j"
  let ?S = "coordinate_transition i j ` ?W"
  have "open U"
    by (rule Ck_on_open[OF C2F])
  then have "open ?W"
    using body_overlap_open[OF i j] by auto
  have Wrel: "openin (top_of_set (body_overlap i j)) ?W"
    using \<open>open U\<close> by (auto simp: openin_open)
  have "openin (top_of_set (body_overlap j i)) ?S"
    by (rule homeomorphism_imp_open_map
      [OF body_transition_homeomorphism[OF i j] Wrel])
  then have "open ?S"
    using body_overlap_open[OF j i]
    by (auto simp: openin_open)
  have Whalf: "?W \<subseteq> U \<inter> closed_halfspace"
    by (auto simp: body_overlap_def open_halfspace_def closed_halfspace_def)
  with local have eqF: "\<And>x. x \<in> ?W \<Longrightarrow> F x = coordinate_transition i j x"
    by blast
  have eqG: "\<And>z. z \<in> ?S \<Longrightarrow> G z = coordinate_transition j i z"
  proof -
    fix z
    assume "z \<in> ?S"
    then obtain x where xW: "x \<in> ?W"
      and zx: "z = coordinate_transition i j x"
      by blast
    have "x \<in> U \<inter> closed_halfspace"
      using Whalf xW by auto
    with local have Gx: "G (F x) = x"
      by blast
    have xij: "x \<in> coordinate_overlap i j"
      using xW by (auto simp: body_overlap_def)
    have "coordinate_transition j i (coordinate_transition i j x) = x"
      by (rule coordinate_transition_inverse(2) [OF i j xij])
    then show "G z = coordinate_transition j i z"
      using Gx eqF[OF xW]
      by (simp add: zx)
  qed
  have "F q \<in> ?S"
    using q eqF[OF q] by auto
  show ?thesis
    by (rule product_pull_near_top_cong_open
      [where U="?W" and V="?S" and f=F and g=G
        and f'="coordinate_transition i j" and g'="coordinate_transition j i",
        OF \<open>open ?W\<close> q eqF \<open>open ?S\<close> \<open>F q \<in> ?S\<close> eqG])
qed

lemma geometric_face_pull_from_interior_agreement:
  fixes A :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> real \<times> 'e"
  assumes "i \<in> I" and "j \<in> I"
    and y: "y \<in> boundary_overlap i j"
    and C2F: "Ck_on 2 F U"
    and xU: "(0,y) \<in> U"
    and C2G: "Ck_on 2 G V"
    and local: "\<forall>x\<in>U \<inter> closed_halfspace. F x \<in> V \<and> G (F x) =
        x \<and> F x \<in> closed_halfspace \<and> F x = coordinate_transition i j x"
    and dAi: "A i differentiable (at (0,y))"
    and dAj: "A j differentiable (at (F (0,y)))"
    and agree: "\<And>q. q \<in> U \<inter> body_overlap i j \<Longrightarrow> A i q =
        product_pull_near_top F G (A j) q"
  shows "A i (0,y) = product_pull_near_top F G (A j) (0,y)"
proof -
  let ?x = "(0,y)"
  let ?W = "U \<inter> body_overlap i j"
  have xij: "?x \<in> coordinate_overlap i j"
    by (rule boundary_in_coordinate_overlap[OF y])
  obtain W0 where "open W0"
    and overlap_W: "coordinate_overlap i j = closed_halfspace \<inter> W0"
    using coordinate_overlap_open[OF \<open>i \<in> I\<close> \<open>j \<in> I\<close>]
    by (auto simp: openin_open)
  have "?x \<in> W0"
    using xij \<open>open W0\<close> overlap_W by auto
  have W_eq: "?W = (U \<inter> W0) \<inter> open_halfspace"
    unfolding body_overlap_def overlap_W
    by (auto simp: closed_halfspace_def open_halfspace_def)
  have "open U"
    by (rule Ck_on_open[OF C2F])
  have openUW: "open (U \<inter> W0)"
    using \<open>open U\<close> \<open>open W0\<close> by auto
  have "?x \<in> U \<inter> W0"
    using xU \<open>?x \<in> W0\<close> by auto
  have "?x \<in> closure ?W"
    using face_in_closure_open_halfspace
      [OF openUW \<open>?x \<in> U \<inter> W0\<close>]
    by (simp add: W_eq)
  have "?x \<notin> ?W"
    by (auto simp: body_overlap_def open_halfspace_def)
  have "?x \<in> closed_halfspace"
    by (simp add: closed_halfspace_def)
  with local xU have "F ?x \<in> V"
    by blast
  have dpull: "product_pull_near_top F G (A j) differentiable (at ?x)"
    by (rule product_pull_near_top_differentiable_C2[OF C2F xU C2G \<open>F ?x \<in> V\<close> dAj])
  have cont_Ai: "continuous (at ?x) (A i)"
    by (rule differentiable_imp_continuous_within[OF dAi])
  have cont_pull: "continuous (at ?x) (product_pull_near_top F G (A j))"
    by (rule differentiable_imp_continuous_within[OF dpull])
  have "\<And>q. q \<in> ?W \<Longrightarrow> A i q = product_pull_near_top F G (A j) q"
    by (rule agree)
  with cont_Ai cont_pull \<open>?x \<in> closure ?W\<close> \<open>?x \<notin> ?W\<close> show ?thesis
    by (rule continuous_agree_at_closure)
qed

theorem near_top_face_pull_compatible_from_pullback:
  fixes A :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> real \<times> 'e"
  assumes pull: "\<And>i j x. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow>
      x \<in> body_overlap i j \<Longrightarrow> A i x = product_pull_near_top
        (coordinate_transition i j) (coordinate_transition j i) (A j) x"
    and dA: "\<And>j z. j \<in> I \<Longrightarrow> z \<in> C j \<Longrightarrow> A j differentiable (at z)"
  shows "near_top_face_pull_compatible A"
proof (unfold near_top_face_pull_compatible_def, intro ballI allI impI)
  fix i j y U V F G
  assume i: "i \<in> I" and j: "j \<in> I"
    and y: "y \<in> boundary_overlap i j"
    and geometric: "Ck_on 2 F U \<and> (0,y) \<in> U \<and>
      Ck_on 2 G V \<and> (\<forall>x\<in>U \<inter> closed_halfspace. F x \<in> V \<and> G (F x) = x \<and>
        F x \<in> closed_halfspace \<and> F x = coordinate_transition i j x) \<and>
      (\<forall>x\<in>U. fst x = 0 \<longrightarrow> fst (F x) = 0) \<and> (\<forall>x\<in>V. fst x = 0 \<longrightarrow> fst (G x) = 0)"
  have C2F: "Ck_on 2 F U"
    and xU: "(0,y) \<in> U"
    and C2G: "Ck_on 2 G V"
    and local: "\<forall>x\<in>U \<inter> closed_halfspace. F x \<in> V \<and> G (F x) =
        x \<and> F x \<in> closed_halfspace \<and> F x = coordinate_transition i j x"
    using geometric by blast+
  have xij: "(0,y) \<in> coordinate_overlap i j"
    by (rule boundary_in_coordinate_overlap[OF y])
  then have xCi: "(0,y) \<in> C i"
    by (auto simp: coordinate_overlap_def)
  have Fz: "F (0,y) = coordinate_transition i j (0,y)"
    using local xU
    by (auto simp: closed_halfspace_def)
  have "F (0,y) \<in> coordinate_overlap j i"
    using coordinate_transition_inverse(1)
      [OF i j xij]
    by (simp only: Fz)
  then have FzC: "F (0,y) \<in> C j"
    by (auto simp: coordinate_overlap_def)
  have agree: "A i q = product_pull_near_top F G (A j) q"
    if "q \<in> U \<inter> body_overlap i j" for q
    using geometric_interior_pull_eq_transition[OF i j C2F local] pull[OF i j] that by auto
  show "A i (0,y) = product_pull_near_top F G (A j) (0,y)"
    by (rule geometric_face_pull_from_interior_agreement
      [OF i j y C2F xU C2G local dA[OF i xCi] dA[OF j FzC] agree])
qed

theorem exterior_top_coeff_compatible_from_pullback:
  fixes A :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> real \<times> 'e"
  assumes pull: "\<And>i j x. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow>
      x \<in> body_overlap i j \<Longrightarrow> A i x = product_pull_near_top
        (coordinate_transition i j) (coordinate_transition j i) (A j) x"
    and dA: "\<And>j z. j \<in> I \<Longrightarrow> z \<in> C j \<inter> open_halfspace \<Longrightarrow> A j differentiable (at z)"
  shows "body_top_coeff_compatible (\<lambda>i x. product_exterior_top (A i) x)"
proof (unfold body_top_coeff_compatible_def, intro ballI)
  fix i j x
  assume i: "i \<in> I" and j: "j \<in> I"
    and x: "x \<in> body_overlap i j"
  let ?f = "coordinate_transition i j"
  let ?g = "coordinate_transition j i"
  let ?W = "body_overlap i j"
  let ?Z = "body_overlap j i"
  have C2f: "Ck_on 2 ?f ?W"
    by (rule body_transition_C2[OF i j])
  have C2g: "Ck_on 2 ?g ?Z"
    by (rule body_transition_C2[OF j i])
  have "open ?W"
    by (rule body_overlap_open[OF i j])
  have "0 \<le> fst x"
    using x by (auto simp: body_overlap_def
      open_halfspace_def)
  have "?f x \<in> ?Z"
    by (rule coordinate_transition_body_overlap[OF i j x])
  have image: "\<And>q. q \<in> ?W \<Longrightarrow> 0 \<le> fst q \<Longrightarrow> ?f q \<in> ?Z"
    by (rule coordinate_transition_body_overlap[OF i j])
  have inverse: "\<And>q. q \<in> ?W \<Longrightarrow> 0 \<le> fst q \<Longrightarrow> ?g (?f q) = q"
    by (rule coordinate_transition_inverse(2) [OF i j])
       (auto simp: body_overlap_def)
  have "A j differentiable (at (?f x))"
    by (rule dA[OF j])
       (use \<open>?f x \<in> ?Z\<close> in
         \<open>auto simp: body_overlap_def
           coordinate_overlap_def\<close>)
  with C2f x \<open>0 \<le> fst x\<close> C2g image inverse
  have nat: "product_exterior_top (product_pull_near_top ?f ?g (A j)) x =
      product_pull_top ?f (product_exterior_top (A j)) x"
    by (rule product_exterior_top_pull_near_top_C2_halfspace)
  have deriv_eq: "frechet_derivative (A i) (at x) =
      frechet_derivative (product_pull_near_top ?f ?g (A j)) (at x)"
    by (rule frechet_derivative_transform_within_open[OF \<open>open ?W\<close> x pull[OF i j]])
  have "product_exterior_top (A i) x =
      product_exterior_top (product_pull_near_top ?f ?g (A j)) x"
    by (simp add: product_exterior_top_def deriv_eq)
  with nat show "product_exterior_top (A i) x = eucl.det (frechet_derivative ?f (at x)) *
        product_exterior_top (A j) (?f x)"
    by (simp add: pull_top_def)
qed

corollary body_coeff_compatible_from_pullback:
  fixes A :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> real \<times> 'e"
  assumes pull: "\<And>i j x. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow>
      x \<in> body_overlap i j \<Longrightarrow> A i x = product_pull_near_top
        (coordinate_transition i j) (coordinate_transition j i) (A j) x"
    and dA: "\<And>j z. j \<in> I \<Longrightarrow> z \<in> C j \<inter> open_halfspace \<Longrightarrow> A j differentiable (at z)"
    and coeff: "\<And>j z. j \<in> I \<Longrightarrow> z \<in> C j \<inter> open_halfspace \<Longrightarrow> body j z =
        product_exterior_top (A j) z"
  shows "body_top_coeff_compatible body"
proof -
  have raw: "body_top_coeff_compatible (\<lambda>j z. product_exterior_top (A j) z)"
    by (rule exterior_top_coeff_compatible_from_pullback[OF pull dA])
  show ?thesis
  proof (unfold body_top_coeff_compatible_def, intro ballI)
    fix i j x
    assume i: "i \<in> I" and j: "j \<in> I"
      and x: "x \<in> body_overlap i j"
    have xC: "x \<in> C i \<inter> open_halfspace"
      using x by (auto simp: body_overlap_def
        coordinate_overlap_def)
    have fC: "coordinate_transition i j x \<in> C j \<inter> open_halfspace"
      using coordinate_transition_body_overlap
        [OF i j x]
      by (auto simp: body_overlap_def coordinate_overlap_def)
    have "product_exterior_top (A i) x = eucl.det (frechet_derivative
          (coordinate_transition i j) (at x)) * product_exterior_top (A j)
          (coordinate_transition i j x)"
      using raw i j x
      by (auto simp: body_top_coeff_compatible_def)
    then show "body i x =
        eucl.det (frechet_derivative (coordinate_transition i j) (at x)) *
        body j (coordinate_transition i j x)"
      using coeff[OF i xC] coeff[OF j fC] by simp
  qed
qed

theorem integral_body_single_top_chart_rule:
  assumes "admissible_body_single_chart \<alpha> i K"
    and "body_top_coeff_compatible \<alpha>"
  shows "integral_body_single_top \<alpha> = integral (C i) (\<alpha> i)"
  by (rule integral_body_single_top_local_chart
    [OF assms positive_body_transition body_transition_C2])

definition weight_body_coeff ::
    "('a \<Rightarrow> real) \<Rightarrow> ('i \<Rightarrow> real \<times> 'e \<Rightarrow> real) \<Rightarrow> 'i \<Rightarrow> real \<times> 'e \<Rightarrow> real"
  where "weight_body_coeff \<rho> \<alpha> i x = \<rho> (from_chart i x) * \<alpha> i x"

lemma weight_body_coeff_compatible:
  assumes "body_top_coeff_compatible \<alpha>"
  shows "body_top_coeff_compatible (weight_body_coeff \<rho> \<alpha>)"
proof (unfold body_top_coeff_compatible_def, intro ballI)
  fix i j x
  assume "i \<in> I" and "j \<in> I"
    and x: "x \<in> body_overlap i j"
  have "x \<in> coordinate_overlap i j"
    using x by (simp add: body_overlap_def)
  then have pj: "from_chart i x \<in> D j"
    by (simp add: coordinate_overlap_def)
  have "from_chart j (coordinate_transition i j x) = from_chart i x"
    using halfspace_chart.to_from[OF chart[OF \<open>j \<in> I\<close>] pj]
    by (simp add: coordinate_transition_def)
  moreover have "\<alpha> i x = eucl.det (frechet_derivative
        (coordinate_transition i j) (at x)) * \<alpha> j (coordinate_transition i j x)"
    using assms \<open>i \<in> I\<close> \<open>j \<in> I\<close> x
    by (auto simp: body_top_coeff_compatible_def)
  ultimately show "weight_body_coeff \<rho> \<alpha> i x = eucl.det (frechet_derivative
        (coordinate_transition i j) (at x)) * weight_body_coeff \<rho> \<alpha> j
        (coordinate_transition i j x)"
    by (simp add: weight_body_coeff_def algebra_simps)
qed

lemma body_form_support_weight:
  "body_form_support (weight_body_coeff \<rho> \<alpha>)
    \<subseteq> body_form_support \<alpha> \<inter> {p\<in>interior_carrier. \<rho> p \<noteq> 0}"
proof
  fix p
  assume p: "p \<in> body_form_support (weight_body_coeff \<rho> \<alpha>)"
  then obtain i where "i \<in> I" "p \<in> D i"
    and coeff_nonzero: "weight_body_coeff \<rho> \<alpha> i (to_chart i p) \<noteq> 0"
    by (auto simp: body_form_support_def)
  have pint: "p \<in> interior_carrier"
    using p by (simp add: body_form_support_def)
  have "from_chart i (to_chart i p) = p"
    by (rule halfspace_chart.to_from[OF chart[OF \<open>i \<in> I\<close>] \<open>p \<in> D i\<close>])
  with coeff_nonzero have "\<rho> p * \<alpha> i (to_chart i p) \<noteq> 0"
    by (simp add: weight_body_coeff_def)
  with pint \<open>i \<in> I\<close> \<open>p \<in> D i\<close> coeff_nonzero
  show "p \<in> body_form_support \<alpha> \<inter> {p\<in>interior_carrier. \<rho> p \<noteq> 0}"
    by (auto simp: body_form_support_def)
qed

lemma weight_body_coeff_continuous:
  assumes i: "i \<in> I"
    and \<rho>_cont: "continuous_on M \<rho>"
    and \<alpha>_cont: "continuous_on (C i) (\<alpha> i)"
  shows "continuous_on (C i) (weight_body_coeff \<rho> \<alpha> i)"
proof -
  have "homeomorphism (D i) (C i) (to_chart i) (from_chart i)"
    by (rule halfspace_chart.homeo[OF chart[OF i]])
  then have inverse_cont: "continuous_on (C i) (from_chart i)"
    by (rule homeomorphism_cont2)
  have image: "from_chart i ` C i \<subseteq> M"
    using halfspace_chart.inverse_image[OF chart[OF i]]
      domain_subset_carrier[OF i] by auto
  have "continuous_on (C i) (\<lambda>x. \<rho> (from_chart i x))"
    by (rule continuous_on_compose2[OF \<rho>_cont inverse_cont image])
  with \<alpha>_cont show ?thesis
    by (auto simp: weight_body_coeff_def intro!: continuous_intros)
qed

lemma body_weight_absolutely_integrable:
  assumes "i \<in> I"
    and "compact K"
    and supportK: "body_form_support \<alpha> \<subseteq> K"
    and "closed L"
    and supportL: "{p\<in>M. \<rho> p \<noteq> 0} \<subseteq> L"
    and local: "K \<inter> L \<subseteq> D i"
    and \<rho>_cont: "continuous_on M \<rho>"
    and \<alpha>_cont: "continuous_on (C i) (\<alpha> i)"
  shows "weight_body_coeff \<rho> \<alpha> i absolutely_integrable_on C i"
proof -
  have compactKL: "compact (K \<inter> L)"
    by (rule compact_Int_closed[OF \<open>compact K\<close> \<open>closed L\<close>])
  have support: "body_form_support (weight_body_coeff \<rho> \<alpha>) \<subseteq> K \<inter> L"
    using body_form_support_weight[of \<rho> \<alpha>]
      supportK supportL
    by (auto simp: interior_carrier_def)
  have "continuous_on (C i) (weight_body_coeff \<rho> \<alpha> i)"
    by (rule weight_body_coeff_continuous[where i=i and \<rho>=\<rho> and \<alpha>=\<alpha>,
        OF \<open>i \<in> I\<close> \<rho>_cont \<alpha>_cont])
  with \<open>i \<in> I\<close> compactKL local support show ?thesis
    by (rule body_chart_coeff_absolutely_integrable)
qed

lemma weight_body_coeff_partition_interior:
  assumes i: "i \<in> I"
    and x: "x \<in> C i \<inter> open_halfspace"
    and compatible: "body_top_coeff_compatible \<alpha>"
    and unity: "\<And>p. p \<in> body_form_support \<alpha> \<Longrightarrow> (\<Sum>j\<in>J. \<psi> j p) = 1"
  shows "weight_body_coeff \<rho> \<alpha> i x =
    (\<Sum>j\<in>J. weight_body_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> i x)"
proof -
  let ?p = "from_chart i x"
  have "?p \<in> D i"
    using x halfspace_chart.inverse_image
      [OF chart[OF i]] by auto
  have xeq: "to_chart i ?p = x"
    by (rule halfspace_chart.from_to[OF chart[OF i]]) (use x in auto)
  then have pint: "?p \<in> interior_carrier"
    using body_interior_chart_classify[OF i \<open>?p \<in> D i\<close>]
      x
    by (auto simp: open_halfspace_def)
  show ?thesis
  proof (cases "\<alpha> i x = 0")
    case True
    then show ?thesis
      by (simp add: weight_body_coeff_def)
  next
    case False
    have "?p \<in> body_form_support \<alpha>"
      using body_form_support_chart
        [OF compatible positive_body_transition i]
        pint \<open>?p \<in> D i\<close> xeq False by auto
    then have "(\<Sum>j\<in>J. \<psi> j ?p) = 1"
      by (rule unity)
    then show ?thesis
      by (simp add: weight_body_coeff_def sum_distrib_left[symmetric]
        sum_distrib_right[symmetric] algebra_simps)
  qed
qed

lemma body_chart_integral_partition:
  assumes i: "i \<in> I" and "finite J"
    and compatible: "body_top_coeff_compatible \<alpha>"
    and unity: "\<And>p. p \<in> body_form_support \<alpha> \<Longrightarrow> (\<Sum>j\<in>J. \<psi> j p) = 1"
    and integrable: "\<And>j. j \<in> J \<Longrightarrow>
        weight_body_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> i absolutely_integrable_on C i"
  shows "integral (C i) (weight_body_coeff \<rho> \<alpha> i) =
    (\<Sum>j\<in>J. integral (C i) (weight_body_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> i))"
proof -
  let ?S = "C i \<inter> open_halfspace"
  have "open ?S"
    by (rule open_Int_open_halfspace[OF halfspace_chart.open_C[OF chart[OF i]]])
  then have measurable: "?S \<in> sets lebesgue"
    by (metis borel_open sets_lborel sets_completionI_sets)
  have "?S \<subseteq> C i" by auto
  have intS: "weight_body_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> i integrable_on ?S"
    if "j \<in> J" for j
  proof -
    have "weight_body_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> i absolutely_integrable_on ?S"
      by (rule set_integrable_subset[OF integrable[OF that] measurable \<open>?S \<subseteq> C i\<close>])
    then show ?thesis
      by (simp add: absolutely_integrable_on_def)
  qed
  have "integral ?S (weight_body_coeff \<rho> \<alpha> i) =
      (\<Sum>j\<in>J. integral ?S (weight_body_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> i))"
  proof -
    have "integral ?S (weight_body_coeff \<rho> \<alpha> i) =
        integral ?S (\<lambda>x. \<Sum>j\<in>J. weight_body_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> i x)"
      by (rule integral_cong)
         (use weight_body_coeff_partition_interior
           [OF i _ compatible unity] in auto)
    also have "\<dots> =
        (\<Sum>j\<in>J. integral ?S (weight_body_coeff (\<lambda>p. \<rho> p * \<psi> j p) \<alpha> i))"
      by (rule integral_sum[OF \<open>finite J\<close> intS])
    finally show ?thesis .
  qed
  then show ?thesis
    using body_chart_integral_eq_interior[OF i] by simp
qed

lemma body_weight_chart_integral_eq:
  assumes "i \<in> I" and j: "j \<in> I"
    and compatible: "body_top_coeff_compatible \<alpha>"
    and "compact K"
    and supportK: "body_form_support \<alpha> \<subseteq> K"
    and "closed L"
    and supportL: "{p\<in>M. \<rho> p \<noteq> 0} \<subseteq> L"
    and local: "K \<inter> L \<subseteq> D i \<inter> D j"
    and \<rho>_cont: "continuous_on M \<rho>"
    and \<alpha>_cont_j: "continuous_on (C j) (\<alpha> j)"
  shows "integral (C i) (weight_body_coeff \<rho> \<alpha> i) =
    integral (C j) (weight_body_coeff \<rho> \<alpha> j)"
proof -
  let ?\<beta> = "weight_body_coeff \<rho> \<alpha>"
  have compat: "body_top_coeff_compatible ?\<beta>"
    by (rule weight_body_coeff_compatible[OF compatible])
  have support: "body_form_support ?\<beta> \<subseteq> K \<inter> L"
    using body_form_support_weight[of \<rho> \<alpha>]
      supportK supportL
    by (auto simp: interior_carrier_def)
  have sub_i: "K \<inter> L \<subseteq> D i" and sub_j: "K \<inter> L \<subseteq> D j"
    using local by auto
  have int_j: "?\<beta> j absolutely_integrable_on C j"
    by (rule body_weight_absolutely_integrable
      [OF j \<open>compact K\<close> supportK \<open>closed L\<close>
        supportL sub_j \<rho>_cont \<alpha>_cont_j])
  show ?thesis
    by (rule body_single_chart_integral_independent
        [OF \<open>i \<in> I\<close> j compat positive_body_transition
          body_transition_C2[OF \<open>i \<in> I\<close> j] support sub_i support sub_j int_j])
qed

definition body_chart_partition_integral ::
    "('i \<Rightarrow> real \<times> 'e \<Rightarrow> real) \<Rightarrow> ('i \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> 'i set \<Rightarrow> real"
  where "body_chart_partition_integral \<alpha> \<phi> F =
    (\<Sum>i\<in>F. integral (C i) (weight_body_coeff (\<phi> i) \<alpha> i))"

definition admissible_body_partition ::
    "('i \<Rightarrow> real \<times> 'e \<Rightarrow> real) \<Rightarrow> ('i \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> 'i set \<Rightarrow> bool"
  where "admissible_body_partition \<alpha> \<phi> F \<longleftrightarrow> finite F \<and> F \<subseteq> I \<and>
    (\<forall>p\<in>body_form_support \<alpha>. (\<Sum>i\<in>F. \<phi> i p) = 1) \<and> (\<forall>i\<in>F. continuous_on M (\<phi> i) \<and>
      (\<exists>L. closed L \<and> {p\<in>M. \<phi> i p \<noteq> 0} \<subseteq> L \<and> L \<subseteq> D i))"

theorem body_partition_exists:
  assumes "compact K"
    and "K \<subseteq> M"
    and support: "body_form_support \<alpha> \<subseteq> K"
  shows "\<exists>\<phi> F. admissible_body_partition \<alpha> \<phi> F \<and> (\<forall>p\<in>K. (\<Sum>i\<in>F. \<phi> i p) = 1)"
proof -
  have coverK: "K \<subseteq> (\<Union>i\<in>I. D i)"
    using \<open>K \<subseteq> M\<close> cover by auto
  have openD: "openin (top_of_set M) (D i)" if "i \<in> I" for i
    by (rule halfspace_chart.open_D[OF chart[OF that]])
  have cutoff: "\<exists>r L. continuous_on M r \<and> closed L \<and>
      {p\<in>M. r p \<noteq> (0::real)} \<subseteq> L \<and> L \<subseteq> D i \<and> (\<forall>p\<in>Q. r p = 1)"
    if "i \<in> I" and "compact Q" and "Q \<subseteq> D i" for i Q
    by (rule carrier_single_chart_cutoff[OF that]) blast
  show ?thesis
  proof (rule compact_support_chart_partition
      [OF carrier_locally_compact Hausdorff_space_top_of_set
        \<open>compact K\<close> \<open>K \<subseteq> M\<close> coverK openD cutoff])
    fix \<phi> :: "'i \<Rightarrow> 'a \<Rightarrow> real" and F
    assume F: "finite F" "F \<subseteq> I"
      and unity: "\<And>p. p \<in> K \<Longrightarrow> (\<Sum>i\<in>F. \<phi> i p) = 1"
      and cont: "\<And>i. i \<in> F \<Longrightarrow> continuous_on M (\<phi> i)"
      and local: "\<And>i. i \<in> F \<Longrightarrow> \<exists>L. closed L \<and> {p\<in>M. \<phi> i p \<noteq> 0} \<subseteq> L \<and> L \<subseteq> D i"
    have part: "admissible_body_partition \<alpha> \<phi> F"
      using F unity cont local support
      by (auto simp: admissible_body_partition_def)
    show ?thesis
      by (rule exI[where x=\<phi>], rule exI[where x=F], intro conjI)
         (use part unity in auto)
  qed
qed

theorem body_partition_integral_independent_admissible:
  assumes compatible: "body_top_coeff_compatible \<alpha>"
    and compact: "compact K"
    and support: "body_form_support \<alpha> \<subseteq> K"
    and coeff_cont: "\<And>i. i \<in> I \<Longrightarrow> continuous_on (C i) (\<alpha> i)"
    and \<phi>: "admissible_body_partition \<alpha> \<phi> F"
    and \<psi>: "admissible_body_partition \<alpha> \<psi> G"
  shows "body_chart_partition_integral \<alpha> \<phi> F =
    body_chart_partition_integral \<alpha> \<psi> G"
proof -
  have "finite F" and "finite G"
    and "F \<subseteq> I" and "G \<subseteq> I"
    and unityF: "\<And>p. p \<in> body_form_support \<alpha> \<Longrightarrow> (\<Sum>i\<in>F. \<phi> i p) = 1"
    and unityG: "\<And>p. p \<in> body_form_support \<alpha> \<Longrightarrow> (\<Sum>j\<in>G. \<psi> j p) = 1"
    using \<phi> \<psi> by (auto simp: admissible_body_partition_def)
  have local: "integral (C i) (weight_body_coeff (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> i) =
      integral (C j) (weight_body_coeff (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j)"
    and int_i: "weight_body_coeff
        (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> i absolutely_integrable_on C i"
    and int_j: "weight_body_coeff
        (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j absolutely_integrable_on C j"
    if "i \<in> F" and "j \<in> G" for i j
  proof -
    obtain L where "closed L"
      and weight_support: "{p\<in>M. \<phi> i p \<noteq> 0} \<subseteq> L"
      and chart_support: "L \<subseteq> D i"
      and cont_\<phi>: "continuous_on M (\<phi> i)"
      using \<phi> \<open>i \<in> F\<close>
      by (auto simp: admissible_body_partition_def)
    obtain N where "closed N"
      and second_support: "{p\<in>M. \<psi> j p \<noteq> 0} \<subseteq> N"
      and second_chart: "N \<subseteq> D j"
      and cont_\<psi>: "continuous_on M (\<psi> j)"
      using \<psi> \<open>j \<in> G\<close>
      by (auto simp: admissible_body_partition_def)
    have iI: "i \<in> I" and jI: "j \<in> I"
      using \<open>F \<subseteq> I\<close> \<open>G \<subseteq> I\<close> \<open>i \<in> F\<close> \<open>j \<in> G\<close> by auto
    have closedLN: "closed (L \<inter> N)"
      by (rule closed_Int[OF \<open>closed L\<close> \<open>closed N\<close>])
    have supportLN: "{p\<in>M. \<phi> i p * \<psi> j p \<noteq> 0} \<subseteq> L \<inter> N"
      using weight_support second_support by auto
    have localLN: "K \<inter> (L \<inter> N) \<subseteq> D i \<inter> D j"
      using chart_support second_chart by auto
    have cont: "continuous_on M (\<lambda>p. \<phi> i p * \<psi> j p)"
      using cont_\<phi> cont_\<psi>
      by (auto intro!: continuous_intros)
    show "integral (C i) (weight_body_coeff (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> i) =
        integral (C j) (weight_body_coeff (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j)"
      by (rule body_weight_chart_integral_eq[OF iI jI compatible compact support
          closedLN supportLN localLN cont coeff_cont[OF jI]])
    show "weight_body_coeff
        (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> i absolutely_integrable_on C i"
      by (rule body_weight_absolutely_integrable
        [OF iI compact support closedLN
          supportLN _ cont coeff_cont[OF iI]])
         (use localLN in auto)
    show "weight_body_coeff
        (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j absolutely_integrable_on C j"
      by (rule body_weight_absolutely_integrable
        [OF jI compact support closedLN
          supportLN _ cont coeff_cont[OF jI]])
         (use localLN in auto)
  qed
  have intF: "weight_body_coeff
      (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> i absolutely_integrable_on C i"
    if "i \<in> F" "j \<in> G" for i j
    by (rule int_i[OF that])
  have intG: "weight_body_coeff
      (\<lambda>p. \<psi> j p * \<phi> i p) \<alpha> j absolutely_integrable_on C j"
    if "i \<in> F" "j \<in> G" for i j
    using int_j[OF that]
    by (simp add: weight_body_coeff_def mult.commute)
  have left: "body_chart_partition_integral \<alpha> \<phi> F =
      (\<Sum>i\<in>F. \<Sum>j\<in>G. integral (C i) (weight_body_coeff (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> i))"
    unfolding body_chart_partition_integral_def
    by (rule sum.cong[OF refl])
       (use \<open>F \<subseteq> I\<close> \<open>finite G\<close> compatible unityG intF in
        \<open>auto intro: body_chart_integral_partition\<close>)
  have right: "body_chart_partition_integral \<alpha> \<psi> G =
      (\<Sum>j\<in>G. \<Sum>i\<in>F. integral (C j) (weight_body_coeff (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j))"
  proof -
    have "body_chart_partition_integral \<alpha> \<psi> G =
      (\<Sum>j\<in>G. \<Sum>i\<in>F. integral (C j) (weight_body_coeff (\<lambda>p. \<psi> j p * \<phi> i p) \<alpha> j))"
      unfolding body_chart_partition_integral_def
      by (rule sum.cong[OF refl])
         (use \<open>G \<subseteq> I\<close> \<open>finite F\<close> compatible unityF intG in
          \<open>auto intro: body_chart_integral_partition\<close>)
    also have "\<dots> =
      (\<Sum>j\<in>G. \<Sum>i\<in>F. integral (C j) (weight_body_coeff (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j))"
      by (simp add: weight_body_coeff_def mult.commute)
    finally show ?thesis .
  qed
  have "(\<Sum>i\<in>F. \<Sum>j\<in>G. integral (C i) (weight_body_coeff
          (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> i)) =
    (\<Sum>i\<in>F. \<Sum>j\<in>G. integral (C j) (weight_body_coeff (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j))"
    by (rule sum.cong[OF refl], rule sum.cong[OF refl])
       (use local in auto)
  also have "\<dots> =
      (\<Sum>j\<in>G. \<Sum>i\<in>F. integral (C j) (weight_body_coeff (\<lambda>p. \<phi> i p * \<psi> j p) \<alpha> j))"
    by (rule sum.swap)
  finally show ?thesis using left right by simp
qed

definition integral_body_top :: "('i \<Rightarrow> real \<times> 'e \<Rightarrow> real) \<Rightarrow> real"
  where "integral_body_top \<alpha> = (SOME z. \<exists>\<phi> F. admissible_body_partition \<alpha> \<phi> F \<and>
    z = body_chart_partition_integral \<alpha> \<phi> F)"

theorem integral_body_top_eq_partition:
  assumes compatible: "body_top_coeff_compatible \<alpha>"
    and "compact K"
    and support: "body_form_support \<alpha> \<subseteq> K"
    and coeff_cont: "\<And>i. i \<in> I \<Longrightarrow> continuous_on (C i) (\<alpha> i)"
    and partition: "admissible_body_partition \<alpha> \<phi> F"
  shows "integral_body_top \<alpha> = body_chart_partition_integral \<alpha> \<phi> F"
proof -
  let ?P = "\<lambda>z. \<exists>\<psi> G. admissible_body_partition \<alpha> \<psi> G \<and> z =
      body_chart_partition_integral \<alpha> \<psi> G"
  have "\<exists>z. ?P z" using partition by blast
  then have "?P (SOME z. ?P z)"
    by (rule someI_ex)
  then obtain \<psi> G where \<psi>: "admissible_body_partition \<alpha> \<psi> G"
    and eq: "(SOME z. ?P z) = body_chart_partition_integral \<alpha> \<psi> G"
    by blast
  show ?thesis
    unfolding integral_body_top_def
    using eq body_partition_integral_independent_admissible
      [OF compatible \<open>compact K\<close> support coeff_cont \<psi> partition]
    by simp
qed

lemma body_top_coeff_compatible_add:
  assumes "body_top_coeff_compatible \<alpha>"
    and "body_top_coeff_compatible \<beta>"
  shows "body_top_coeff_compatible (\<lambda>i x. \<alpha> i x + \<beta> i x)"
  using assms
  by (auto simp: body_top_coeff_compatible_def algebra_simps)

lemma body_form_support_add:
  "body_form_support (\<lambda>i x. \<alpha> i x + \<beta> i x)
    \<subseteq> body_form_support \<alpha> \<union> body_form_support \<beta>"
  by (auto simp: body_form_support_def)

theorem integral_body_top_add:
  assumes compatible_\<alpha>: "body_top_coeff_compatible \<alpha>"
    and compatible_\<beta>: "body_top_coeff_compatible \<beta>"
    and compact_\<alpha>: "compact K_\<alpha>"
    and compact_\<beta>: "compact K_\<beta>"
    and "K_\<alpha> \<subseteq> M"
    and "K_\<beta> \<subseteq> M"
    and support_\<alpha>: "body_form_support \<alpha> \<subseteq> K_\<alpha>"
    and support_\<beta>: "body_form_support \<beta> \<subseteq> K_\<beta>"
    and cont_\<alpha>: "\<And>i. i \<in> I \<Longrightarrow> continuous_on (C i) (\<alpha> i)"
    and cont_\<beta>: "\<And>i. i \<in> I \<Longrightarrow> continuous_on (C i) (\<beta> i)"
  shows "integral_body_top (\<lambda>i x. \<alpha> i x + \<beta> i x) =
    integral_body_top \<alpha> + integral_body_top \<beta>"
proof -
  let ?\<gamma> = "\<lambda>i x. \<alpha> i x + \<beta> i x"
  let ?K = "K_\<alpha> \<union> K_\<beta>"
  have "compact ?K"
    by (rule compact_Un[OF compact_\<alpha> compact_\<beta>])
  have "?K \<subseteq> M"
    using \<open>K_\<alpha> \<subseteq> M\<close> \<open>K_\<beta> \<subseteq> M\<close> by auto
  have compat: "body_top_coeff_compatible ?\<gamma>"
    by (rule body_top_coeff_compatible_add[OF compatible_\<alpha> compatible_\<beta>])
  have support: "body_form_support ?\<gamma> \<subseteq> ?K"
    using body_form_support_add[of \<alpha> \<beta>]
      support_\<alpha> support_\<beta> by auto
  have cont: "continuous_on (C i) (?\<gamma> i)" if "i \<in> I" for i
    using cont_\<alpha>[OF that] cont_\<beta>[OF that]
    by (auto intro!: continuous_intros)
  obtain \<phi> F where partition: "admissible_body_partition ?\<gamma> \<phi> F"
    and unity: "\<forall>p\<in>?K. (\<Sum>i\<in>F. \<phi> i p) = 1"
    using body_partition_exists[OF \<open>compact ?K\<close> \<open>?K \<subseteq> M\<close> support] by blast
  have partition_\<alpha>: "admissible_body_partition \<alpha> \<phi> F"
    using partition unity support_\<alpha>
    by (auto simp: admissible_body_partition_def)
  have partition_\<beta>: "admissible_body_partition \<beta> \<phi> F"
    using partition unity support_\<beta>
    by (auto simp: admissible_body_partition_def)
  have int_\<alpha>: "weight_body_coeff (\<phi> i) \<alpha> i absolutely_integrable_on C i"
    if "i \<in> F" for i
  proof -
    obtain L where "closed L"
      and weight_support: "{p\<in>M. \<phi> i p \<noteq> 0} \<subseteq> L"
      and chart_support: "L \<subseteq> D i"
      and cont_\<phi>: "continuous_on M (\<phi> i)"
      using partition \<open>i \<in> F\<close>
      by (auto simp: admissible_body_partition_def)
    have "i \<in> I"
      using partition \<open>i \<in> F\<close>
      by (auto simp: admissible_body_partition_def)
    show ?thesis
      by (rule body_weight_absolutely_integrable[OF \<open>i \<in> I\<close> compact_\<alpha>
          support_\<alpha> \<open>closed L\<close>
          weight_support _ cont_\<phi> cont_\<alpha>[OF \<open>i \<in> I\<close>]])
         (use chart_support in auto)
  qed
  have int_\<beta>: "weight_body_coeff (\<phi> i) \<beta> i absolutely_integrable_on C i"
    if "i \<in> F" for i
  proof -
    obtain L where "closed L"
      and weight_support: "{p\<in>M. \<phi> i p \<noteq> 0} \<subseteq> L"
      and chart_support: "L \<subseteq> D i"
      and cont_\<phi>: "continuous_on M (\<phi> i)"
      using partition \<open>i \<in> F\<close>
      by (auto simp: admissible_body_partition_def)
    have "i \<in> I"
      using partition \<open>i \<in> F\<close>
      by (auto simp: admissible_body_partition_def)
    show ?thesis
      by (rule body_weight_absolutely_integrable[OF \<open>i \<in> I\<close> compact_\<beta>
          support_\<beta> \<open>closed L\<close>
          weight_support _ cont_\<phi> cont_\<beta>[OF \<open>i \<in> I\<close>]])
         (use chart_support in auto)
  qed
  have "integral (C i) (weight_body_coeff (\<phi> i) ?\<gamma> i) =
    integral (C i) (weight_body_coeff (\<phi> i) \<alpha> i) +
    integral (C i) (weight_body_coeff (\<phi> i) \<beta> i)"
    if "i \<in> F" for i
  proof -
    have int_a: "weight_body_coeff (\<phi> i) \<alpha> i integrable_on C i"
      using int_\<alpha>[OF that]
      by (simp add: absolutely_integrable_on_def)
    have int_b: "weight_body_coeff (\<phi> i) \<beta> i integrable_on C i"
      using int_\<beta>[OF that]
      by (simp add: absolutely_integrable_on_def)
    show ?thesis
      using integral_add[OF int_a int_b]
      by (simp add: weight_body_coeff_def[abs_def] algebra_simps)
  qed
  then have "body_chart_partition_integral ?\<gamma> \<phi> F =
      body_chart_partition_integral \<alpha> \<phi> F + body_chart_partition_integral \<beta> \<phi> F"
    by (simp add: body_chart_partition_integral_def sum.distrib)
  then show ?thesis
    using integral_body_top_eq_partition
      [OF compat \<open>compact ?K\<close> support cont partition]
      integral_body_top_eq_partition
      [OF compatible_\<alpha> compact_\<alpha> support_\<alpha>
        cont_\<alpha> partition_\<alpha>]
      integral_body_top_eq_partition
      [OF compatible_\<beta> compact_\<beta> support_\<beta>
        cont_\<beta> partition_\<beta>]
    by simp
qed

lemma body_top_coeff_compatible_scale:
  assumes "body_top_coeff_compatible \<alpha>"
  shows "body_top_coeff_compatible (\<lambda>i x. c * \<alpha> i x)"
  using assms
  by (auto simp: body_top_coeff_compatible_def algebra_simps)

lemma body_form_support_scale:
  "body_form_support (\<lambda>i x. c * \<alpha> i x) \<subseteq> body_form_support \<alpha>"
  by (auto simp: body_form_support_def)

theorem integral_body_top_scale:
  assumes compatible: "body_top_coeff_compatible \<alpha>"
    and compact: "compact K"
    and "K \<subseteq> M"
    and support: "body_form_support \<alpha> \<subseteq> K"
    and cont: "\<And>i. i \<in> I \<Longrightarrow> continuous_on (C i) (\<alpha> i)"
  shows "integral_body_top (\<lambda>i x. c * \<alpha> i x) = c * integral_body_top \<alpha>"
proof -
  let ?\<gamma> = "\<lambda>i x. c * \<alpha> i x"
  have compat_\<gamma>: "body_top_coeff_compatible ?\<gamma>"
    by (rule body_top_coeff_compatible_scale[OF compatible])
  have support_\<gamma>: "body_form_support ?\<gamma> \<subseteq> K"
    using body_form_support_scale[of c \<alpha>] support by auto
  have cont_\<gamma>: "continuous_on (C i) (?\<gamma> i)" if "i \<in> I" for i
    using cont[OF that] by (auto intro!: continuous_intros)
  obtain \<phi> F where partition: "admissible_body_partition \<alpha> \<phi> F"
    using body_partition_exists[OF compact \<open>K \<subseteq> M\<close> support] by blast
  then have partition_\<gamma>: "admissible_body_partition ?\<gamma> \<phi> F"
    using body_form_support_scale[of c \<alpha>]
    by (auto simp: admissible_body_partition_def)
  have "integral (C i) (weight_body_coeff (\<phi> i) ?\<gamma> i) =
      c * integral (C i) (weight_body_coeff (\<phi> i) \<alpha> i)" for i
    using integral_cmul[of "C i" c "weight_body_coeff (\<phi> i) \<alpha> i"]
    by (simp add: weight_body_coeff_def[abs_def] algebra_simps scaleR_conv_of_real)
  then have "body_chart_partition_integral ?\<gamma> \<phi> F =
      c * body_chart_partition_integral \<alpha> \<phi> F"
    by (simp add: body_chart_partition_integral_def sum_distrib_left)
  then show ?thesis
    using integral_body_top_eq_partition
      [OF compat_\<gamma> compact support_\<gamma>
        cont_\<gamma> partition_\<gamma>]
      integral_body_top_eq_partition
      [OF compatible compact support cont partition]
    by simp
qed

lemma integral_body_top_zero_coeff:
  "integral_body_top (\<lambda>i x. 0) = 0"
proof -
  have compatible: "body_top_coeff_compatible (\<lambda>i x. 0)"
    by (simp add: body_top_coeff_compatible_def)
  have support: "body_form_support (\<lambda>i x. 0) \<subseteq> {}"
    by (simp add: body_form_support_def)
  have cont: "\<And>i. i \<in> I \<Longrightarrow> continuous_on (C i) ((\<lambda>i x. 0) i)"
    by (intro continuous_intros)
  have "admissible_body_partition (\<lambda>i x. 0) (\<lambda>i p. 0) {}"
    by (simp add: admissible_body_partition_def body_form_support_def)
  with compatible compact_empty support cont have "integral_body_top (\<lambda>i x. 0) =
      body_chart_partition_integral (\<lambda>i x. 0) (\<lambda>i p. 0) {}"
    by (rule integral_body_top_eq_partition)
  then show ?thesis
    by (simp add: body_chart_partition_integral_def)
qed

lemma body_single_chart_partition_exists:
  assumes "admissible_body_single_chart \<alpha> i K"
  shows "\<exists>\<phi> F. admissible_body_partition \<alpha> \<phi> F"
  using assms body_partition_exists[of K \<alpha>] domain_subset_carrier
  by (fastforce simp: admissible_body_single_chart_def)

theorem body_partition_integral_local_chart:
  assumes i: "i \<in> I"
    and compatible: "body_top_coeff_compatible \<alpha>"
    and "compact K"
    and "K \<subseteq> D i"
    and support: "body_form_support \<alpha> \<subseteq> K"
    and coeff_cont: "\<And>j. j \<in> I \<Longrightarrow> continuous_on (C j) (\<alpha> j)"
    and partition: "admissible_body_partition \<alpha> \<phi> F"
  shows "body_chart_partition_integral \<alpha> \<phi> F = integral (C i) (\<alpha> i)"
proof -
  have "finite F"
    and "F \<subseteq> I"
    and unity: "\<And>p. p \<in> body_form_support \<alpha> \<Longrightarrow> (\<Sum>j\<in>F. \<phi> j p) = 1"
    using partition
    by (auto simp: admissible_body_partition_def)
  have int_i: "weight_body_coeff (\<phi> j) \<alpha> i absolutely_integrable_on C i"
    if "j \<in> F" for j
  proof -
    obtain L where "closed L"
      and weight_support: "{p\<in>M. \<phi> j p \<noteq> 0} \<subseteq> L"
      and cont: "continuous_on M (\<phi> j)"
      using partition \<open>j \<in> F\<close>
      by (auto simp: admissible_body_partition_def)
    have local: "K \<inter> L \<subseteq> D i"
      using \<open>K \<subseteq> D i\<close> by auto
    show ?thesis
      by (rule body_weight_absolutely_integrable
        [OF i \<open>compact K\<close> support \<open>closed L\<close>
          weight_support local cont coeff_cont[OF i]])
  qed
  have local: "integral (C j) (weight_body_coeff (\<phi> j) \<alpha> j) =
      integral (C i) (weight_body_coeff (\<phi> j) \<alpha> i)"
    if "j \<in> F" for j
  proof -
    obtain L where "closed L"
      and weight_support: "{p\<in>M. \<phi> j p \<noteq> 0} \<subseteq> L"
      and chart_support: "L \<subseteq> D j"
      and cont: "continuous_on M (\<phi> j)"
      using partition \<open>j \<in> F\<close>
      by (auto simp: admissible_body_partition_def)
    have "j \<in> I"
      using \<open>F \<subseteq> I\<close> \<open>j \<in> F\<close> by auto
    have local: "K \<inter> L \<subseteq> D i \<inter> D j"
      using \<open>K \<subseteq> D i\<close> chart_support by auto
    have "integral (C i) (weight_body_coeff (\<phi> j) \<alpha> i) =
        integral (C j) (weight_body_coeff (\<phi> j) \<alpha> j)"
      by (rule body_weight_chart_integral_eq
        [OF i \<open>j \<in> I\<close> compatible \<open>compact K\<close> support \<open>closed L\<close>
          weight_support local cont coeff_cont[OF \<open>j \<in> I\<close>]])
    then show ?thesis by simp
  qed
  have integrable: "weight_body_coeff
      (\<lambda>p. (1::real) * \<phi> j p) \<alpha> i absolutely_integrable_on C i"
    if "j \<in> F" for j
    using int_i[OF that] by simp
  have "integral (C i) (\<alpha> i) =
      (\<Sum>j\<in>F. integral (C i) (weight_body_coeff (\<phi> j) \<alpha> i))"
    using body_chart_integral_partition
      [where \<rho>="\<lambda>_. 1",
        OF i \<open>finite F\<close> compatible unity integrable]
    by (simp add: weight_body_coeff_def[abs_def])
  moreover have "body_chart_partition_integral \<alpha> \<phi> F =
      (\<Sum>j\<in>F. integral (C i) (weight_body_coeff (\<phi> j) \<alpha> i))"
    unfolding body_chart_partition_integral_def
    by (rule sum.cong[OF refl])
       (use local in simp)
  ultimately show ?thesis by simp
qed

theorem integral_body_top_local_chart:
  assumes chart_i: "admissible_body_single_chart \<alpha> i K"
    and compatible: "body_top_coeff_compatible \<alpha>"
    and coeff_cont: "\<And>j. j \<in> I \<Longrightarrow> continuous_on (C j) (\<alpha> j)"
  shows "integral_body_top \<alpha> = integral (C i) (\<alpha> i)"
proof -
  obtain \<phi> F where part: "admissible_body_partition \<alpha> \<phi> F"
    using body_single_chart_partition_exists[OF chart_i] by blast
  have "integral_body_top \<alpha> = body_chart_partition_integral \<alpha> \<phi> F"
    by (rule integral_body_top_eq_partition[OF compatible _ _ coeff_cont part])
       (use chart_i in \<open>auto simp: admissible_body_single_chart_def\<close>)
  also have "\<dots> = integral (C i) (\<alpha> i)"
    by (rule body_partition_integral_local_chart[OF _ compatible _ _ _ coeff_cont part])
       (use chart_i in \<open>auto simp: admissible_body_single_chart_def\<close>)
  finally show ?thesis .
qed

theorem integral_body_single_top_eq_top_chart:
  assumes chart_i: "admissible_body_single_chart \<alpha> i K"
    and compatible: "body_top_coeff_compatible \<alpha>"
    and "\<And>j. j \<in> I \<Longrightarrow> continuous_on (C j) (\<alpha> j)"
  shows "integral_body_single_top \<alpha> = integral_body_top \<alpha>"
proof -
  have "integral_body_single_top \<alpha> = integral (C i) (\<alpha> i)"
    by (rule integral_body_single_top_chart_rule[OF chart_i compatible])
  moreover have "integral_body_top \<alpha> = integral (C i) (\<alpha> i)"
    by (rule integral_body_top_local_chart[OF assms])
  ultimately show ?thesis by simp
qed

end

end
