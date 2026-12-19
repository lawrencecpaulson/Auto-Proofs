theory Boundary_Charts
  imports Block_Determinant Smooth_Cutoff
begin

definition closed_halfspace :: "(real \<times> 'e::euclidean_space) set"
  where "closed_halfspace = {p. 0 \<le> fst p}"

definition open_halfspace :: "(real \<times> 'e::euclidean_space) set"
  where "open_halfspace = {p. 0 < fst p}"

definition halfspace_face :: "(real \<times> 'e::euclidean_space) set \<Rightarrow> 'e set"
  where "halfspace_face C = {y. (0,y) \<in> C}"

lemma closed_halfspace_product:
  "(closed_halfspace :: (real \<times> 'e::euclidean_space) set) = {0..} \<times> UNIV"
  by (auto simp: closed_halfspace_def)

lemma closed_closed_halfspace:
  "closed (closed_halfspace :: (real \<times> 'e::euclidean_space) set)"
  unfolding closed_halfspace_def
  by (intro closed_Collect_le continuous_intros)

lemma open_open_halfspace:
  "open (open_halfspace :: (real \<times> 'e::euclidean_space) set)"
  unfolding open_halfspace_def
  by (intro open_Collect_less continuous_intros)

lemma openin_open_halfspace:
  "openin (top_of_set (closed_halfspace ::
      (real \<times> 'e::euclidean_space) set)) open_halfspace"
  using open_open_halfspace
  by (auto simp: openin_open open_halfspace_def closed_halfspace_def)

lemma open_Int_open_halfspace:
  assumes "openin (top_of_set closed_halfspace) C"
  shows "open (C \<inter> open_halfspace)"
proof -
  obtain U where "open U" and chart_domain: "C = closed_halfspace \<inter> U"
    using assms by (auto simp: openin_open)
  have "C \<inter> open_halfspace = U \<inter> open_halfspace"
    using chart_domain openin_imp_subset[OF openin_open_halfspace] by blast
  then show ?thesis using open_Int[OF \<open>open U\<close> open_open_halfspace] by simp
qed

lemma halfspace_face_open:
  fixes C :: "(real \<times> 'e::euclidean_space) set"
  assumes "openin (top_of_set closed_halfspace) C"
  shows "open (halfspace_face C)"
proof -
  obtain U where U: "open U" "C = closed_halfspace \<inter> U"
    using assms by (auto simp: openin_open)
  have cont: "continuous_on UNIV (\<lambda>y::'e. (0::real,y))"
    by (intro continuous_intros)
  have "halfspace_face C = (\<lambda>y::'e. (0::real,y)) -` U"
    using U by (auto simp: halfspace_face_def
      closed_halfspace_def)
  then show ?thesis
    using \<open>open U\<close> cont
    by (auto intro: open_vimage)
qed

lemma Ck_on_face_restriction:
  fixes F :: "(real \<times> 'e::euclidean_space) \<Rightarrow> (real \<times> 'e)"
  assumes "Ck_on 2 F U"
  shows "Ck_on 2 (\<lambda>y. snd (F (0,y))) (halfspace_face U)"
proof -
  have "open U"
    by (rule Ck_on_open[OF assms])
  have cont: "continuous_on UNIV (\<lambda>y::'e. (0::real,y))"
    by (intro continuous_intros)
  have "halfspace_face U = (\<lambda>y::'e. (0::real,y)) -` U"
    by (auto simp: halfspace_face_def)
  then  have open_face: "open (halfspace_face U)"
    using \<open>open U\<close> cont by (auto intro: open_vimage)
  have pair_linear: "bounded_linear (\<lambda>y::'e. (0::real,y))"
    by (simp add: linear_conv_bounded_linear[symmetric])
      (rule linearI, auto)
  have pair_C2: "Ck_on 2 (\<lambda>y::'e. (0::real,y)) (halfspace_face U)"
    by (rule Ck_on_bounded_linear[OF pair_linear open_face])
  have "Ck_on 2 (\<lambda>y. F (0,y)) (halfspace_face U)"
    by (rule Ck_on_compose[OF assms pair_C2])
      (auto simp: halfspace_face_def)
  with bounded_linear_snd show ?thesis
    by (rule Ck_on_bounded_linear_compose)
qed

lemma positive_face_jacobian_from_cart_extension:
  fixes F :: "real ^ (unit + 'n::finite) \<Rightarrow> real ^ (unit + 'n)"
  assumes "open U"
    and yU: "cart_tangent_inclusion y \<in> U"
    and face_value: "F (cart_tangent_inclusion y) $ Inl () = 0"
    and differentiable: "F differentiable (at (cart_tangent_inclusion y))"
    and halfspace: "\<And>x. x \<in> U \<Longrightarrow> x \<in> cart_halfspace \<Longrightarrow> F x \<in> cart_halfspace"
    and face: "\<And>x. x \<in> U \<Longrightarrow> x $ Inl () = 0 \<Longrightarrow> F x $ Inl () = 0"
    and inverse: "jacobian F (at (cart_tangent_inclusion y)) ** G = mat 1"
    and positive: "0 < Determinants.det
      (jacobian F (at (cart_tangent_inclusion y)))"
  shows "0 < Determinants.det (jacobian
      (\<lambda>u. cart_tangent_projection (F (cart_tangent_inclusion u))) (at y))"
proof -
  let ?x = "cart_tangent_inclusion y"
  let ?J = "jacobian F (at ?x)"
  have xface: "?x $ Inl () = 0"
    by (simp add: cart_tangent_inclusion_def)
  note orientation = cart_halfspace_boundary_orientation
    [OF \<open>open U\<close> yU xface face_value differentiable
      halfspace face inverse]
  have block_pos: "0 < Determinants.det (tangential_block ?J)"
  proof -
    have "0 < ?J $ Inl () $ Inl () * Determinants.det (tangential_block ?J)"
      using orientation positive by linarith
    moreover have "0 < ?J $ Inl () $ Inl ()"
      by (rule orientation)
    ultimately show ?thesis by (simp add: zero_less_mult_iff)
  qed
  have face_jac: "jacobian (\<lambda>u. cart_tangent_projection
        (F (cart_tangent_inclusion u))) (at y) = tangential_block ?J"
    using jacobian_restricted_to_face[OF differentiable]
    by (simp add: o_def)
  show ?thesis
    using block_pos by (simp add: face_jac)
qed

lemma positive_face_jacobian_from_inverse_extensions:
  fixes F G :: "real ^ (unit + 'n::finite) \<Rightarrow> real ^ (unit + 'n)"
  assumes C2F: "Ck_on 2 F U"
    and xU: "cart_tangent_inclusion y \<in> U"
    and C2G: "Ck_on 2 G V"
    and image: "\<And>x. x \<in> U \<Longrightarrow> x \<in> cart_halfspace \<Longrightarrow> F x \<in> V"
    and inverse: "\<And>x. x \<in> U \<Longrightarrow> x \<in> cart_halfspace \<Longrightarrow> G (F x) = x"
    and halfspace: "\<And>x. x \<in> U \<Longrightarrow> x \<in> cart_halfspace \<Longrightarrow> F x \<in> cart_halfspace"
    and face: "\<And>x. x \<in> U \<Longrightarrow> x $ Inl () = 0 \<Longrightarrow> F x $ Inl () = 0"
    and positive: "0 < Determinants.det
      (jacobian F (at (cart_tangent_inclusion y)))"
  shows "0 < Determinants.det (jacobian
      (\<lambda>u. cart_tangent_projection (F (cart_tangent_inclusion u))) (at y))"
proof -
  let ?x = "cart_tangent_inclusion y"
  have "open U"
    by (rule Ck_on_open[OF C2F])
  have xH: "?x \<in> cart_halfspace"
    by (simp add: cart_tangent_inclusion_def cart_halfspace_def)
  have xface: "?x $ Inl () = 0"
    by (simp add: cart_tangent_inclusion_def)
  have "F ?x \<in> V"
    by (rule image[OF xU xH])
  have C2F': "Ck_on (Suc 1) F U"
    using C2F by (metis Suc_1)
  have C2G': "Ck_on (Suc 1) G V"
    using C2G by (metis Suc_1)
  have dF: "F differentiable (at ?x)"
    using Ck_on_Suc_iff[of 1 F U, THEN iffD1, OF C2F']
      xU by blast
  have dG: "G differentiable (at (F ?x))"
    using Ck_on_Suc_iff[of 1 G V, THEN iffD1, OF C2G']
      \<open>F ?x \<in> V\<close> by blast
  have inverse_J: "jacobian F (at ?x) ** jacobian G (at (F ?x)) = mat 1"
    by (rule jacobian_local_inverse_halfspace[OF \<open>open U\<close> xU xH dF dG inverse])
  have Fface: "F ?x $ Inl () = 0"
    by (rule face[OF xU xface])
  show ?thesis
    by (rule positive_face_jacobian_from_cart_extension
      [OF \<open>open U\<close> xU Fface dF halfspace face inverse_J positive])
qed

lemma positive_face_jacobian_from_product_extensions:
  fixes F G :: "(real \<times> 'e::euclidean_space) \<Rightarrow> (real \<times> 'e)"
  assumes C2F: "Ck_on 2 F U"
    and xU: "(0,y) \<in> U"
    and C2G: "Ck_on 2 G V"
    and image: "\<And>x. x \<in> U \<Longrightarrow> x \<in> closed_halfspace \<Longrightarrow> F x \<in> V"
    and inverse: "\<And>x. x \<in> U \<Longrightarrow> x \<in> closed_halfspace \<Longrightarrow> G (F x) = x"
    and halfspace: "\<And>x. x \<in> U \<Longrightarrow> x \<in> closed_halfspace \<Longrightarrow> F x \<in> closed_halfspace"
    and face: "\<And>x. x \<in> U \<Longrightarrow> fst x = 0 \<Longrightarrow> fst (F x) = 0"
    and positive: "0 < eucl.det (frechet_derivative F (at (0,y)))"
  shows "0 < eucl.det (frechet_derivative (\<lambda>z. snd (F (0,z))) (at y))"
proof -
  let ?Fc = "cart_map_of_product F"
  let ?Gc = "cart_map_of_product G"
  let ?Uc = "cart_to_product -` U"
  let ?Vc = "cart_to_product -` V"
  have C2Fc: "Ck_on 2 ?Fc ?Uc"
    by (rule Ck_on_cart_map_of_product[OF C2F])
  have C2Gc: "Ck_on 2 ?Gc ?Vc"
    by (rule Ck_on_cart_map_of_product[OF C2G])
  have yUc: "cart_tangent_inclusion (eucl_to_vec y) \<in> ?Uc"
    using xU by simp
  have imc: "?Fc x \<in> ?Vc" if "x \<in> ?Uc" and "x \<in> cart_halfspace" for x
    using image[of "cart_to_product x"] that
    by (simp add: cart_map_of_product_def
      cart_halfspace_def closed_halfspace_def)
  have invc: "?Gc (?Fc x) = x"
    if "x \<in> ?Uc" and "x \<in> cart_halfspace" for x
    using inverse[of "cart_to_product x"] that
    by (simp add: cart_map_of_product_def
      cart_halfspace_def closed_halfspace_def)
  have halfc: "?Fc x \<in> cart_halfspace"
    if "x \<in> ?Uc" and "x \<in> cart_halfspace" for x
    using halfspace[of "cart_to_product x"] that
    by (simp add: cart_map_of_product_def
      cart_halfspace_def closed_halfspace_def)
  have facec: "?Fc x $ Inl () = 0"
    if "x \<in> ?Uc" and "x $ Inl () = 0" for x
    using face[of "cart_to_product x"] that
    by (simp add: cart_map_of_product_def)
  have dF: "F differentiable (at (0,y))"
    by (rule C2_on_imp_differentiable[OF C2F xU])
  have positive_c: "0 < Determinants.det
      (jacobian ?Fc (at (cart_tangent_inclusion (eucl_to_vec y))))"
    using positive by (simp add: product_cart_jacobian_det[OF dF])
  have "0 < Determinants.det (jacobian
      (cart_tangent_projection \<circ> (?Fc \<circ> cart_tangent_inclusion)) (at (eucl_to_vec y)))"
    using positive_face_jacobian_from_inverse_extensions
      [OF C2Fc yUc C2Gc imc invc halfc facec positive_c] by (simp only: comp_def)
  then show ?thesis unfolding cart_face_coordinates
    by (simp only: tangent_coordinates.coordinate_jacobian_det[OF differentiable_tangential_restriction[OF dF]])
qed

lemma product_halfspace_extension_jacobian_unique:
  fixes F G :: "(real \<times> 'e::euclidean_space) \<Rightarrow> (real \<times> 'e)"
  assumes C2F: "Ck_on 2 F U" and xU: "(0,y) \<in> U"
    and C2G: "Ck_on 2 G V" and xV: "(0,y) \<in> V"
    and agree: "\<And>p. p \<in> U \<Longrightarrow> p \<in> V \<Longrightarrow> p \<in> closed_halfspace \<Longrightarrow> F p = G p"
  shows "frechet_derivative F (at (0,y)) = frechet_derivative G (at (0,y))"
  by (rule halfspace_ambient_derivative_unique_local[where U="U \<inter> V"])
     (use xU xV agree Ck_on_open[OF C2F] Ck_on_open[OF C2G]
        C2_on_imp_differentiable[OF C2F xU] C2_on_imp_differentiable[OF C2G xV] in
      \<open>auto simp: closed_halfspace_def\<close>)

locale halfspace_chart =
  fixes M :: "'a::topological_space set"
    and D :: "'a set"
    and C :: "(real \<times> 'e::euclidean_space) set"
    and to_chart :: "'a \<Rightarrow> real \<times> 'e"
    and from_chart :: "real \<times> 'e \<Rightarrow> 'a"
  assumes open_D: "openin (top_of_set M) D"
    and open_C: "openin (top_of_set closed_halfspace) C"
    and homeo: "homeomorphism D C to_chart from_chart"
begin

lemmas domain_subset_carrier = openin_imp_subset[OF open_D]
lemmas codomain_subset_halfspace = openin_imp_subset[OF open_C]
lemmas to_from = homeomorphism_apply1[OF homeo]
lemmas from_to = homeomorphism_apply2[OF homeo]
lemmas chart_image = homeomorphism_image1[OF homeo]
lemmas inverse_image = homeomorphism_image2[OF homeo]
lemmas face_open = halfspace_face_open[OF open_C]

lemma restrict:
  assumes V: "openin (top_of_set M) V"
    and "V \<subseteq> D"
  shows "halfspace_chart M V (to_chart ` V) to_chart from_chart"
proof -
  obtain W where W: "open W" "V = M \<inter> W"
    using V by (auto simp: openin_open)
  have V_open_D: "openin (top_of_set D) V"
    using W \<open>V \<subseteq> D\<close> domain_subset_carrier
    by (auto simp: openin_open)
  show ?thesis
    proof
      show "homeomorphism V (to_chart ` V) to_chart from_chart"
        by (rule homeomorphism_of_subsets[OF homeo \<open>V \<subseteq> D\<close> _ refl]) (use chart_image in auto)
      show "openin (top_of_set M) V" by fact
      show "openin (top_of_set closed_halfspace) (to_chart ` V)"
        using V_open_D homeo homeomorphism_imp_open_map open_C openin_trans by blast
    qed
qed

end

lemma zero_face_chart_homeomorphism:
  fixes C :: "(real \<times> 'e::euclidean_space) set"
  assumes homeo: "homeomorphism D C to_chart from_chart"
  shows "homeomorphism {p\<in>D. fst (to_chart p) =
    0} (halfspace_face C) (\<lambda>p. snd (to_chart p)) (\<lambda>y. from_chart (0,y))"
proof (rule homeomorphismI)
  have cont_to: "continuous_on D to_chart"
    by (rule homeomorphism_cont1[OF homeo])
  have cont_to_restricted: "continuous_on {p\<in>D. fst (to_chart p) = 0} to_chart"
    by (rule continuous_on_subset[OF cont_to]) auto
  have cont_snd: "continuous_on UNIV snd"
    by (intro continuous_intros)
  show "continuous_on {p\<in>D. fst (to_chart p) = 0} (\<lambda>p. snd (to_chart p))"
    by (rule continuous_on_compose2[OF cont_snd cont_to_restricted]) auto
  have cont_from: "continuous_on C from_chart"
    by (rule homeomorphism_cont2[OF homeo])
  have cont_pair: "continuous_on (halfspace_face C) (\<lambda>y::'e. (0::real,y))"
    by (intro continuous_intros)
  have pair_image: "(\<lambda>y::'e. (0::real,y)) ` halfspace_face C \<subseteq> C"
    by (auto simp: halfspace_face_def)
  with cont_from cont_pair show "continuous_on (halfspace_face C) (\<lambda>y. from_chart (0,y))"
    by (rule continuous_on_compose2)
  show "(\<lambda>p. snd (to_chart p)) ` {p\<in>D. fst (to_chart p) = 0} \<subseteq> halfspace_face C"
    using homeomorphism_image1[OF homeo]
    by (auto simp: split_pairs halfspace_face_def)
  show "(\<lambda>y. from_chart (0,y)) ` halfspace_face C \<subseteq> {p\<in>D. fst (to_chart p) = 0}"
    using pair_image homeomorphism_image2[OF homeo] homeomorphism_apply2[OF homeo]
    by fastforce
  show "p \<in> {p\<in>D. fst (to_chart p) = 0} \<Longrightarrow> from_chart (0, snd (to_chart p)) = p"
    for p
    using homeomorphism_apply1[OF homeo]
    by (cases "to_chart p") force+
  show "\<And>y. y \<in> halfspace_face C \<Longrightarrow> snd (to_chart (from_chart (0,y))) = y"
  using halfspace_face_def homeo homeomorphism_apply2 by fastforce
qed

lemma identity_closed_halfspace_chart:
  "halfspace_chart (closed_halfspace :: (real \<times> 'e::euclidean_space) set)
    closed_halfspace closed_halfspace id id"
  by (unfold_locales)
     (auto simp: openin_open id_def
       intro: homeomorphism_ident)

lemma identity_open_halfspace_chart:
  "halfspace_chart (open_halfspace :: (real \<times> 'e::euclidean_space) set)
    open_halfspace open_halfspace id id"
proof 
  show "openin (top_of_set open_halfspace) open_halfspace"
    by (simp add: openin_open)
  show "openin (top_of_set closed_halfspace) open_halfspace"
    by (rule openin_open_halfspace)
  show "homeomorphism open_halfspace open_halfspace id id"
    by (simp add: id_def homeomorphism_ident)
qed

locale halfspace_atlas =
  fixes M :: "'a::topological_space set"
    and I :: "'i set"
    and D :: "'i \<Rightarrow> 'a set"
    and C :: "'i \<Rightarrow> (real \<times> 'e::euclidean_space) set"
    and to_chart :: "'i \<Rightarrow> 'a \<Rightarrow> real \<times> 'e"
    and from_chart :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> 'a"
  assumes chart: "\<And>i. i \<in> I \<Longrightarrow>
      halfspace_chart M (D i) (C i) (to_chart i) (from_chart i)"
    and cover: "M \<subseteq> (\<Union>i\<in>I. D i)"
    and face_compatible: "\<And>i j p. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow> p \<in> D i \<Longrightarrow>
        p \<in> D j \<Longrightarrow> (fst (to_chart i p) = 0 \<longleftrightarrow> fst (to_chart j p) = 0)"
begin

definition boundary_carrier where
  "boundary_carrier \<equiv> {p\<in>M. \<exists>i\<in>I. p \<in> D i \<and> fst (to_chart i p) = 0}"

definition interior_carrier where
  "interior_carrier \<equiv> M - boundary_carrier"

lemmas domain_subset_carrier = halfspace_chart.domain_subset_carrier[OF chart]

lemma boundary_subset_carrier:
  "boundary_carrier \<subseteq> M"
  by (auto simp: boundary_carrier_def)

lemma boundary_chart_classify:
  assumes "i \<in> I"
    and "p \<in> D i"
  shows "p \<in> boundary_carrier \<longleftrightarrow> fst (to_chart i p) = 0"
proof
  assume "p \<in> boundary_carrier"
  then obtain j where j: "j \<in> I" "p \<in> D j"
    "fst (to_chart j p) = 0"
    by (auto simp: boundary_carrier_def)
  show "fst (to_chart i p) = 0"
    using face_compatible[OF \<open>i \<in> I\<close>] j \<open>p \<in> D i\<close> by simp
next
  assume "fst (to_chart i p) = 0"
  moreover have "p \<in> M"
    using domain_subset_carrier[OF \<open>i \<in> I\<close>] \<open>p \<in> D i\<close> by auto
  ultimately show "p \<in> boundary_carrier"
    using assms by (auto simp: boundary_carrier_def)
qed

lemma chart_interior_open:
  assumes "i \<in> I"
  shows "openin (top_of_set M) {p\<in>D i. 0 < fst (to_chart i p)}"
proof -
  have d_open: "openin (top_of_set M) (D i)"
    by (rule halfspace_chart.open_D[OF chart[OF assms]])
  have cont: "continuous_on (D i) (to_chart i)"
    by (rule homeomorphism_cont1[OF halfspace_chart.homeo[OF chart[OF assms]]])
  have "open {x::real \<times> 'e. 0 < fst x}"
    by (intro open_Collect_less continuous_intros)
  moreover have "\<forall>T. open T \<longrightarrow> openin (top_of_set (D i)) (D i \<inter> (to_chart i) -` T)"
    using cont by (simp only: continuous_openin_preimage_eq)
  ultimately have rel: "openin (top_of_set (D i))
      (D i \<inter> (to_chart i) -` {x::real \<times> 'e. 0 < fst x})"
    by blast
  have "openin (top_of_set M) (D i \<inter> (to_chart i) -` {x. 0 < fst x})"
    by (rule openin_trans[OF rel d_open])
  moreover have "D i \<inter> (to_chart i) -` {x. 0 < fst x} =
      {p\<in>D i. 0 < fst (to_chart i p)}"
    by auto
  ultimately show ?thesis by simp
qed

lemma interior_carrier_union:
  "interior_carrier = (\<Union>i\<in>I. {p\<in>D i. 0 < fst (to_chart i p)})"
proof
  show "interior_carrier \<subseteq> (\<Union>i\<in>I. {p\<in>D i. 0 < fst (to_chart i p)})"
  proof
    fix p
    assume p: "p \<in> interior_carrier"
    then have "p \<in> M"
      by (simp add: interior_carrier_def)
    obtain i where i: "i \<in> I" "p \<in> D i"
      using cover \<open>p \<in> M\<close> by blast
    have "to_chart i p \<in> closed_halfspace"
      using halfspace_chart.codomain_subset_halfspace
        [OF chart[OF \<open>i \<in> I\<close>]]
        halfspace_chart.chart_image[OF chart[OF \<open>i \<in> I\<close>]]
        \<open>p \<in> D i\<close>
      by blast
    then have "0 \<le> fst (to_chart i p)"
      by (simp add: closed_halfspace_def)
    with i show "p \<in> (\<Union>i\<in>I. {p\<in>D i. 0 < fst (to_chart i p)})"
      using boundary_chart_classify interior_carrier_def p by auto
  qed
  show "(\<Union>i\<in>I. {p\<in>D i. 0 < fst (to_chart i p)}) \<subseteq> interior_carrier"
      using boundary_chart_classify domain_subset_carrier interior_carrier_def by auto
qed

lemma interior_carrier_open:
  "openin (top_of_set M) interior_carrier"
  unfolding interior_carrier_union
  by (intro openin_Union) (auto intro: chart_interior_open)

lemma boundary_carrier_closed:
  "closedin (top_of_set M) boundary_carrier"
  using boundary_subset_carrier interior_carrier_open
  by (auto simp: closedin_def interior_carrier_def)

lemma carrier_locally_compact:
  "locally_compact_space (top_of_set M)"
  by (rule locally_compact_chart_cover[OF cover
        halfspace_chart.open_D[OF chart] halfspace_chart.homeo[OF chart]])
     (auto intro: locally_open_subset[OF closed_imp_locally_compact[OF closed_closed_halfspace]
        halfspace_chart.open_C[OF chart]])

lemma boundary_chart_domain_open:
  assumes "i \<in> I"
  shows "openin (top_of_set boundary_carrier) (boundary_carrier \<inter> D i)"
proof -
  have "openin (top_of_set M) (D i)"
    by (rule halfspace_chart.open_D[OF chart[OF assms]])
  then obtain U where U: "open U" "D i = M \<inter> U"
    by (auto simp: openin_open)
  have "boundary_carrier \<inter> D i = boundary_carrier \<inter> U"
    using U boundary_subset_carrier by auto
  with U show ?thesis
    by (auto simp: openin_open)
qed

lemma boundary_chart_codomain_open:
  assumes "i \<in> I"
  shows "open (halfspace_face (C i))"
  by (rule halfspace_chart.face_open[OF chart[OF assms]])

lemma boundary_restricted_homeomorphism:
  assumes "i \<in> I"
  shows "homeomorphism (boundary_carrier \<inter> D i) (halfspace_face (C i))
    (\<lambda>p. snd (to_chart i p)) (\<lambda>y. from_chart i (0,y))"
proof -
  have eq: "boundary_carrier \<inter> D i = {p\<in>D i. fst (to_chart i p) = 0}"
    using boundary_chart_classify[OF assms] by auto
  show ?thesis
    unfolding eq
    by (rule zero_face_chart_homeomorphism
      [OF halfspace_chart.homeo[OF chart[OF assms]]])
qed

definition coordinate_overlap :: "'i \<Rightarrow> 'i \<Rightarrow> (real \<times> 'e) set"
  where "coordinate_overlap i j \<equiv> {x\<in>C i. from_chart i x \<in> D j}"

definition coordinate_transition :: "'i \<Rightarrow> 'i \<Rightarrow> real \<times> 'e \<Rightarrow> real \<times> 'e"
  where "coordinate_transition i j x \<equiv> to_chart j (from_chart i x)"

lemma coordinate_overlap_image:
  assumes "i \<in> I"
  shows "coordinate_overlap i j = to_chart i ` (D i \<inter> D j)"
proof
  show "coordinate_overlap i j \<subseteq> to_chart i ` (D i \<inter> D j)"
  proof
    fix x
    assume "x \<in> coordinate_overlap i j"
    then have "x \<in> C i"
      and pj: "from_chart i x \<in> D j"
      by (auto simp: coordinate_overlap_def)
    have pi: "from_chart i x \<in> D i"
      using halfspace_chart.inverse_image[OF chart[OF assms]] \<open>x \<in> C i\<close> by auto
    have "to_chart i (from_chart i x) = x"
      by (rule halfspace_chart.from_to[OF chart[OF assms] \<open>x \<in> C i\<close>])
    with pi pj show "x \<in> to_chart i ` (D i \<inter> D j)"
      by (metis IntI imageI)
  qed
  show "to_chart i ` (D i \<inter> D j) \<subseteq> coordinate_overlap i j"
  proof
    fix x
    assume "x \<in> to_chart i ` (D i \<inter> D j)"
    then obtain p where "p \<in> D i" "p \<in> D j"
      and chart_x: "x = to_chart i p" by auto
    have "x \<in> C i"
      using halfspace_chart.chart_image[OF chart[OF assms]]
        \<open>p \<in> D i\<close> chart_x by auto
    moreover have "from_chart i x \<in> D j"
      using halfspace_chart.to_from[OF chart[OF assms] \<open>p \<in> D i\<close>]
        \<open>p \<in> D j\<close> chart_x by simp
    ultimately show "x \<in> coordinate_overlap i j"
      by (simp add: coordinate_overlap_def)
  qed
qed

lemma coordinate_overlap_open:
  assumes i: "i \<in> I" and "j \<in> I"
  shows "openin (top_of_set closed_halfspace) (coordinate_overlap i j)"
proof -
  have "openin (top_of_set M) (D j)"
    by (rule halfspace_chart.open_D[OF chart[OF \<open>j \<in> I\<close>]])
  moreover have "D i \<subseteq> M"
    by (rule domain_subset_carrier[OF i])
  ultimately have open_inter: "openin (top_of_set (D i)) (D i \<inter> D j)"
    by (auto simp: openin_open)
  have open_image: "openin (top_of_set (C i)) (to_chart i ` (D i \<inter> D j))"
    by (rule homeomorphism_imp_open_map[OF halfspace_chart.homeo[OF chart[OF i]]
        open_inter])
  have open_C: "openin (top_of_set closed_halfspace) (C i)"
    by (rule halfspace_chart.open_C[OF chart[OF i]])
  show ?thesis
    using openin_trans[OF open_image open_C]
    by (simp add: coordinate_overlap_image[OF i])
qed

lemma coordinate_transition_inverse:
  assumes "i \<in> I" and "j \<in> I"
    and x: "x \<in> coordinate_overlap i j"
  shows "coordinate_transition i j x \<in> coordinate_overlap j i"
    and "coordinate_transition j i (coordinate_transition i j x) = x"
proof -
  have "x \<in> C i" and pj: "from_chart i x \<in> D j"
    using x by (auto simp: coordinate_overlap_def)
  have pi: "from_chart i x \<in> D i"
    using halfspace_chart.inverse_image[OF chart[OF \<open>i \<in> I\<close>]] \<open>x \<in> C i\<close> by auto
  have zC: "coordinate_transition i j x \<in> C j"
    using halfspace_chart.chart_image[OF chart[OF \<open>j \<in> I\<close>]] pj
    by (auto simp: coordinate_transition_def)
  have zfrom: "from_chart j (coordinate_transition i j x) = from_chart i x"
    using halfspace_chart.to_from[OF chart[OF \<open>j \<in> I\<close>] pj]
    by (simp add: coordinate_transition_def)
  with zC pi show "coordinate_transition i j x \<in> coordinate_overlap j i"
    by (simp add: coordinate_overlap_def)
  show "coordinate_transition j i (coordinate_transition i j x) = x"
    using zfrom halfspace_chart.from_to[OF chart[OF \<open>i \<in> I\<close>] \<open>x \<in> C i\<close>]
    by (simp add: coordinate_transition_def)
qed

definition boundary_overlap :: "'i \<Rightarrow> 'i \<Rightarrow> 'e set"
  where "boundary_overlap i j \<equiv>
    {y\<in>halfspace_face (C i). from_chart i (0,y) \<in> D j}"

definition boundary_transition :: "'i \<Rightarrow> 'i \<Rightarrow> 'e \<Rightarrow> 'e"
  where "boundary_transition i j y \<equiv> snd (to_chart j (from_chart i (0,y)))"

lemma boundary_in_coordinate_overlap:
  assumes "y \<in> boundary_overlap i j"
  shows "(0,y) \<in> coordinate_overlap i j"
  using assms by (auto simp: boundary_overlap_def
    coordinate_overlap_def halfspace_face_def)

lemma coordinate_transition_preserves_face:
  assumes i: "i \<in> I" and "j \<in> I"
    and x: "x \<in> coordinate_overlap i j"
    and "fst x = 0"
  shows "fst (coordinate_transition i j x) = 0"
proof -
  have "x \<in> C i" and pj: "from_chart i x \<in> D j"
    using x by (auto simp: coordinate_overlap_def)
  have pi: "from_chart i x \<in> D i"
    using halfspace_chart.inverse_image[OF chart[OF i]]
      \<open>x \<in> C i\<close> by auto
  have "to_chart i (from_chart i x) = x"
    by (rule halfspace_chart.from_to[OF chart[OF i] \<open>x \<in> C i\<close>])
  with \<open>fst x = 0\<close> face_compatible[OF i \<open>j \<in> I\<close> pi pj]
  show ?thesis
    by (simp add: coordinate_transition_def)
qed

lemma coordinate_transition_in_halfspace:
  assumes "i \<in> I" and "j \<in> I"
    and "x \<in> coordinate_overlap i j"
  shows "coordinate_transition i j x \<in> closed_halfspace"
  using coordinate_transition_inverse(1)[OF assms]
    halfspace_chart.codomain_subset_halfspace[OF chart[OF \<open>j \<in> I\<close>]]
  by (auto simp: coordinate_overlap_def)

lemma boundary_overlap_image:
  assumes "i \<in> I"
  shows "boundary_overlap i j =
    (\<lambda>p. snd (to_chart i p)) ` (boundary_carrier \<inter> D i \<inter> D j)"
proof
  show "boundary_overlap i j \<subseteq> (\<lambda>p. snd (to_chart i p)) `
      (boundary_carrier \<inter> D i \<inter> D j)"
  proof
    fix y
    assume y: "y \<in> boundary_overlap i j"
    let ?p = "from_chart i (0,y)"
    have xy: "(0,y) \<in> C i"
      using y by (simp add: boundary_overlap_def
        halfspace_face_def)
    then have "?p \<in> D i"
      using halfspace_chart.inverse_image[OF chart[OF assms]] by auto
    then have pb: "?p \<in> boundary_carrier"
      using boundary_chart_classify chart halfspace_chart.from_to assms xy by fastforce
    have "?p \<in> D j"
      using y by (simp add: boundary_overlap_def)
    have "snd (to_chart i ?p) = y"
      using halfspace_chart.from_to[OF chart[OF assms] xy] by simp
    moreover have "?p \<in> boundary_carrier \<inter> D i \<inter> D j"
      using pb \<open>?p \<in> D i\<close> \<open>?p \<in> D j\<close> by auto
    ultimately show "y \<in> (\<lambda>p. snd (to_chart i p)) `
        (boundary_carrier \<inter> D i \<inter> D j)"
      by (metis imageI)
  qed
  show "(\<lambda>p. snd (to_chart i p)) ` (boundary_carrier \<inter> D i \<inter> D j)
    \<subseteq> boundary_overlap i j"
  proof
    fix y
    assume "y \<in> (\<lambda>p. snd (to_chart i p)) ` (boundary_carrier \<inter> D i \<inter> D j)"
    then obtain p where "p \<in> boundary_carrier"
      "p \<in> D i" "p \<in> D j"
      and chart_y: "y = snd (to_chart i p)" by auto
    have "fst (to_chart i p) = 0"
      using boundary_chart_classify[OF assms \<open>p \<in> D i\<close>] \<open>p \<in> boundary_carrier\<close> by simp
    with chart_y have xy: "(0,y) = to_chart i p"
      by (cases "to_chart i p") auto
    then have "y \<in> halfspace_face (C i)"
      using halfspace_chart.chart_image[OF chart[OF assms]]
        \<open>p \<in> D i\<close>
      by (auto simp: halfspace_face_def)
    moreover have "from_chart i (0,y) \<in> D j"
      using halfspace_chart.to_from[OF chart[OF assms] \<open>p \<in> D i\<close>]
        \<open>p \<in> D j\<close> xy by simp
    ultimately show "y \<in> boundary_overlap i j"
      by (simp add: boundary_overlap_def)
  qed
qed

lemma boundary_overlap_open:
  assumes i: "i \<in> I" and "j \<in> I"
  shows "open (boundary_overlap i j)"
proof -
  have dom_open_restricted:
    "openin (top_of_set (boundary_carrier \<inter> D i))
      (boundary_carrier \<inter> D i \<inter> D j)"
    using boundary_chart_domain_open \<open>j \<in> I\<close> by (meson inf_le1 openin_subtopology_Int_subset)
  have "openin (top_of_set (halfspace_face (C i)))
      ((\<lambda>p. snd (to_chart i p)) ` (boundary_carrier \<inter> D i \<inter> D j))"
    by (rule homeomorphism_imp_open_map
      [OF boundary_restricted_homeomorphism[OF i]])
       (rule dom_open_restricted)
  then have "openin (top_of_set (halfspace_face (C i))) (boundary_overlap i j)"
    by (simp add: boundary_overlap_image[OF i])
  then show ?thesis
    by (rule openin_open_trans[OF _ boundary_chart_codomain_open[OF i]])
qed

lemma boundary_overlap_homeomorphism:
  assumes "i \<in> I"
  shows "homeomorphism (boundary_carrier \<inter> D i \<inter> D j) (boundary_overlap i j)
    (\<lambda>p. snd (to_chart i p)) (\<lambda>y. from_chart i (0,y))"
proof (rule homeomorphism_of_subsets [OF boundary_restricted_homeomorphism[OF assms]])
  show "(\<lambda>p. snd (to_chart i p)) ` (boundary_carrier \<inter> D i \<inter> D j) =
      boundary_overlap i j"
    by (simp add: boundary_overlap_image[OF assms])
qed auto

lemma boundary_transition_homeomorphism:
  assumes "i \<in> I" and "j \<in> I"
  shows "homeomorphism (boundary_overlap i j)
    (boundary_overlap j i) (boundary_transition i j) (boundary_transition j i)"
proof -
  have h_i: "homeomorphism (boundary_overlap i j) (boundary_carrier \<inter> D i \<inter> D j)
      (\<lambda>y. from_chart i (0,y)) (\<lambda>p. snd (to_chart i p))"
    by (rule homeomorphism_symD[OF boundary_overlap_homeomorphism[OF \<open>i \<in> I\<close>]])
  have h_j: "homeomorphism (boundary_carrier \<inter> D i \<inter> D j) (boundary_overlap j i)
      (\<lambda>p. snd (to_chart j p)) (\<lambda>y. from_chart j (0,y))"
    using boundary_overlap_homeomorphism[OF \<open>j \<in> I\<close>, of i]
    by (simp add: Int_assoc Int_left_commute Int_commute)
  show ?thesis
    using homeomorphism_compose[OF h_i h_j]
    unfolding boundary_transition_def
    by (simp only: o_def)
qed

lemma boundary_transition_chart_point:
  assumes i: "i \<in> I" and "j \<in> I"
    and y: "y \<in> boundary_overlap i j"
  shows "from_chart j (0,boundary_transition i j y) = from_chart i (0,y)"
proof -
  let ?p = "from_chart i (0,y)"
  have xi: "(0,y) \<in> C i"
    using y by (simp add: boundary_overlap_def
      halfspace_face_def)
  have "?p \<in> D j"
    using y by (simp add: boundary_overlap_def)
  have "?p \<in> D i"
    using halfspace_chart.inverse_image[OF chart[OF i]]
      xi by auto
  have "fst (to_chart i ?p) = 0"
    using halfspace_chart.from_to[OF chart[OF i] xi] by simp
  then have "fst (to_chart j ?p) = 0"
    using face_compatible[OF i \<open>j \<in> I\<close> \<open>?p \<in> D i\<close> \<open>?p \<in> D j\<close>] by simp
  then have "to_chart j ?p = (0,boundary_transition i j y)"
    by (cases "to_chart j ?p")
      (simp add: boundary_transition_def)
  then show ?thesis
    using halfspace_chart.to_from[OF chart[OF \<open>j \<in> I\<close>] \<open>?p \<in> D j\<close>] by simp
qed

end

lemma identity_closed_halfspace_atlas:
  "halfspace_atlas (closed_halfspace :: (real \<times> 'e::euclidean_space) set)
    (UNIV::unit set) (\<lambda>_. closed_halfspace)
    (\<lambda>_. closed_halfspace) (\<lambda>_. id) (\<lambda>_. id)"
  by (auto intro: halfspace_atlas.intro identity_closed_halfspace_chart)

lemma identity_open_halfspace_atlas:
  "halfspace_atlas (open_halfspace :: (real \<times> 'e::euclidean_space) set)
    (UNIV::unit set) (\<lambda>_. open_halfspace)
    (\<lambda>_. open_halfspace) (\<lambda>_. id) (\<lambda>_. id)"
  by (auto intro: halfspace_atlas.intro identity_open_halfspace_chart)

lemma identity_closed_halfspace_boundary:
  "halfspace_atlas.boundary_carrier
    (closed_halfspace :: (real \<times> 'e::euclidean_space) set) (UNIV::unit set)
    (\<lambda>_. closed_halfspace) (\<lambda>_. id) = {p. fst p = 0}"
proof -
  interpret A: halfspace_atlas
    "closed_halfspace :: (real \<times> 'e) set"
    "UNIV::unit set"
    "\<lambda>_. closed_halfspace"
    "\<lambda>_. closed_halfspace"
    "\<lambda>_. id" "\<lambda>_. id"
    by (rule identity_closed_halfspace_atlas)
  show ?thesis
    using A.boundary_chart_classify closed_halfspace_def 
    by (force simp: A.boundary_carrier_def)
qed

lemma identity_open_halfspace_boundary:
  "halfspace_atlas.boundary_carrier
    (open_halfspace :: (real \<times> 'e::euclidean_space) set) (UNIV::unit set)
    (\<lambda>_. open_halfspace) (\<lambda>_. id) = {}"
proof -
  interpret A: halfspace_atlas
    "open_halfspace :: (real \<times> 'e) set"
    "UNIV::unit set"
    "\<lambda>_. open_halfspace"
    "\<lambda>_. open_halfspace"
    "\<lambda>_. id" "\<lambda>_. id"
    by (rule identity_open_halfspace_atlas)
  show ?thesis
    using A.boundary_carrier_def open_halfspace_def by force
qed

locale C2_halfspace_atlas =
  halfspace_atlas M I D C to_chart from_chart
  for M :: "'a::topological_space set"
    and I :: "'i set"
    and D :: "'i \<Rightarrow> 'a set"
    and C :: "'i \<Rightarrow> (real \<times> 'e::euclidean_space) set"
    and to_chart :: "'i \<Rightarrow> 'a \<Rightarrow> real \<times> 'e"
    and from_chart :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> 'a" +
  assumes transition_extension: "\<And>i j y. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow>
    y \<in> boundary_overlap i j \<Longrightarrow> \<exists>U F. open U \<and> (0,y) \<in> U \<and> Ck_on 2 F U \<and>
      (\<forall>x\<in>U \<inter> C i. from_chart i x \<in> D j \<longrightarrow> F x = to_chart j (from_chart i x))"
begin

definition boundary_transition_extension where
  "boundary_transition_extension i j y U V F G \<longleftrightarrow>
    Ck_on 2 F U \<and> (0,y) \<in> U \<and> Ck_on 2 G V \<and>
    (\<forall>x\<in>U \<inter> closed_halfspace. F x \<in> V \<and> G (F x) = x \<and>
      F x \<in> closed_halfspace \<and> F x = coordinate_transition i j x) \<and>
    (\<forall>x\<in>U. fst x = 0 \<longrightarrow> fst (F x) = 0) \<and> (\<forall>x\<in>V. fst x = 0 \<longrightarrow> fst (G x) = 0)"

lemma boundary_transition_extensionD:
  assumes "boundary_transition_extension i j y U V F G"
  shows "Ck_on 2 F U"
    and "(0,y) \<in> U"
    and "Ck_on 2 G V"
    and "\<forall>x\<in>U \<inter> closed_halfspace. F x \<in> V \<and> G (F x) =
        x \<and> F x \<in> closed_halfspace \<and> F x = coordinate_transition i j x"
    and "\<forall>x\<in>U. fst x = 0 \<longrightarrow> fst (F x) = 0"
    and "\<forall>x\<in>V. fst x = 0 \<longrightarrow> fst (G x) = 0"
  using assms unfolding boundary_transition_extension_def by blast+

lemma local_transition_extensions_inverse:
  assumes i: "i \<in> I" and j: "j \<in> I"
    and y: "y \<in> boundary_overlap i j"
  shows "\<exists>U V F G. boundary_transition_extension i j y U V F G"
proof -
  let ?x = "(0,y)"
  have xij: "?x \<in> coordinate_overlap i j"
    by (rule boundary_in_coordinate_overlap[OF y])
  let ?z = "coordinate_transition i j ?x"
  have zji: "?z \<in> coordinate_overlap j i"
    by (rule coordinate_transition_inverse(1)[OF i j xij])
  have "fst ?z = 0"
    by (rule coordinate_transition_preserves_face[OF i j xij]) simp
  with zji have zboundary: "snd ?z \<in> boundary_overlap j i"
    by (cases ?z) (auto simp: boundary_overlap_def
      coordinate_overlap_def halfspace_face_def)
  obtain U0 F where "open U0" "?x \<in> U0"
    and C2F: "Ck_on 2 F U0"
    and agreeF: "\<forall>q\<in>U0 \<inter> C i. from_chart i q \<in> D j \<longrightarrow> F q =
        coordinate_transition i j q"
    using transition_extension[OF assms]
    by (auto simp: coordinate_transition_def)
  obtain V G where "open V" "(0,snd ?z) \<in> V"
    and C2G: "Ck_on 2 G V"
    and agreeG: "\<forall>q\<in>V \<inter> C j. from_chart j q \<in> D i \<longrightarrow> G q =
        coordinate_transition j i q"
    using transition_extension[OF j i zboundary]
    by (auto simp: coordinate_transition_def)
  obtain Oi where "open Oi"
    and overlap_domain: "coordinate_overlap i j = closed_halfspace \<inter> Oi"
    using coordinate_overlap_open[OF i j]
    by (auto simp: openin_open)
  obtain Oj where "open Oj"
    and inverse_overlap_domain: "coordinate_overlap j i = closed_halfspace \<inter> Oj"
    using coordinate_overlap_open[OF j i]
    by (auto simp: openin_open)
  have "?x \<in> Oi" using xij \<open>open Oi\<close> overlap_domain by auto
  have "?z \<in> Oj" using zji \<open>open Oj\<close> inverse_overlap_domain by auto
  have "F ?x = ?z"
    using agreeF \<open>?x \<in> U0\<close> xij
    by (auto simp: coordinate_overlap_def)
  have "?z \<in> V" using \<open>(0,snd ?z) \<in> V\<close> \<open>fst ?z = 0\<close>
    by (cases ?z) auto
  let ?U = "U0 \<inter> Oi \<inter> F -` (V \<inter> Oj)"
  have "open (U0 \<inter> F -` (V \<inter> Oj))"
    using continuous_open_preimage [OF Ck_on_imp_continuous_on]
    using C2F \<open>open Oj\<close> \<open>open U0\<close> \<open>open V\<close> by blast
  with \<open>open Oi\<close> have "open ?U"
    by (metis Int_assoc Int_commute open_Int)
  have "?x \<in> ?U"
    using \<open>?x \<in> U0\<close> \<open>?x \<in> Oi\<close> \<open>F ?x = ?z\<close> \<open>?z \<in> V\<close> \<open>?z \<in> Oj\<close> by auto
  have "?U \<subseteq> U0" by auto
  with C2F \<open>open ?U\<close> have C2U: "Ck_on 2 F ?U"
    by (rule Ck_on_subset)
  let ?V = "V \<inter> Oj"
  have "open ?V"
    by (rule open_Int[OF \<open>open V\<close> \<open>open Oj\<close>])
  have C2V: "Ck_on 2 G ?V"
    by (rule Ck_on_subset[OF C2G \<open>open ?V\<close>]) auto
  have local: "F q \<in> V \<and> G (F q) =
      q \<and> F q \<in> closed_halfspace \<and> F q = coordinate_transition i j q"
    if "q \<in> ?U \<inter> closed_halfspace" for q
  proof -
    have qij: "q \<in> coordinate_overlap i j"
      using that overlap_domain by auto
    with agreeF that have Fq: "F q = coordinate_transition i j q"
      by (auto simp: coordinate_overlap_def)
    then have Fqji: "F q \<in> coordinate_overlap j i"
      using coordinate_transition_inverse(1)[OF i j qij] by simp
    have "F q \<in> V" using that by auto
    with agreeG Fqji have GFq: "G (F q) = coordinate_transition j i (F q)"
      by (auto simp: coordinate_overlap_def)
    have "coordinate_transition j i (F q) = q"
      using coordinate_transition_inverse(2)[OF i j qij]
        Fq by simp
    moreover have "F q \<in> closed_halfspace"
      using coordinate_transition_in_halfspace[OF i j qij]
        Fq by simp
    ultimately show ?thesis
      using \<open>F q \<in> V\<close> GFq Fq by simp
  qed
  have "F q \<in> ?V \<and> G (F q) =
      q \<and> F q \<in> closed_halfspace \<and> F q = coordinate_transition i j q"
    if "q \<in> ?U \<inter> closed_halfspace" for q
    using local[OF that] that by auto
  moreover have "fst (F q) = 0" if "q \<in> ?U" and "fst q = 0" for q
  proof -
    have "q \<in> closed_halfspace"
      using \<open>fst q = 0\<close> by (simp add: closed_halfspace_def)
    then have qij: "q \<in> coordinate_overlap i j" and Fq: "F q = coordinate_transition i j q"
      using local \<open>q \<in> ?U\<close> overlap_domain by auto
    show ?thesis
      using coordinate_transition_preserves_face[OF i j qij \<open>fst q = 0\<close>]
        Fq by simp
  qed
  moreover have "fst (G q) = 0" if "q \<in> ?V" and "fst q = 0" for q
  proof -
    have "q \<in> closed_halfspace"
      using \<open>fst q = 0\<close> by (simp add: closed_halfspace_def)
    with \<open>q \<in> ?V\<close> inverse_overlap_domain have qji: "q \<in> coordinate_overlap j i"
      by auto
    with agreeG \<open>q \<in> ?V\<close> have "G q = coordinate_transition j i q"
      by (auto simp: coordinate_overlap_def)
    then show ?thesis
      using coordinate_transition_preserves_face
        [OF j i qji \<open>fst q = 0\<close>] by simp
  qed
  ultimately show ?thesis
    using C2U \<open>?x \<in> ?U\<close> C2V unfolding boundary_transition_extension_def by blast
qed

lemma boundary_transition_C2:
  assumes "i \<in> I" and "j \<in> I"
  shows "Ck_on 2 (boundary_transition i j) (boundary_overlap i j)"
proof (rule Ck_onI[OF boundary_overlap_open[OF assms]])
  fix y
  assume y: "y \<in> boundary_overlap i j"
  obtain U F where U: "open U" "(0,y) \<in> U"
    and F: "Ck_on 2 F U"
    and agree: "\<forall>x\<in>U \<inter> C i. from_chart i x \<in> D j \<longrightarrow> F x =
        to_chart j (from_chart i x)"
    using transition_extension[OF assms y] by blast
  let ?V = "boundary_overlap i j \<inter> halfspace_face U"
  have face_C2: "Ck_on 2 (\<lambda>z. snd (F (0,z))) (halfspace_face U)"
    by (rule Ck_on_face_restriction[OF F])
  have "open ?V"
    using boundary_overlap_open[OF assms]
      Ck_on_open[OF face_C2] by auto
  with Ck_on_subset face_C2 have face_V: "Ck_on 2 (\<lambda>z. snd (F (0,z))) ?V"
    by blast
  have "boundary_transition i j z = snd (F (0,z))" if "z \<in> ?V" for z
  proof -
    have "(0,z) \<in> C i" "(0,z) \<in> U" "from_chart i (0,z) \<in> D j"
      using that by (simp_all add: boundary_overlap_def halfspace_face_def)
    then show ?thesis
      using agree by (simp add: boundary_transition_def)
  qed
  with face_V have C2V: "Ck_on 2 (boundary_transition i j) ?V"
    by (rule Ck_on_congI)
  have "y \<in> ?V"
    using y U by (simp add: halfspace_face_def)
  then show "Ck_at 2 (boundary_transition i j) y"
    by (rule Ck_onD[OF C2V])
qed

end

locale oriented_C2_halfspace_atlas =
  C2_halfspace_atlas M I D C to_chart from_chart
  for M :: "'a::topological_space set"
    and I :: "'i set"
    and D :: "'i \<Rightarrow> 'a set"
    and C :: "'i \<Rightarrow> (real \<times> 'e::euclidean_space) set"
    and to_chart :: "'i \<Rightarrow> 'a \<Rightarrow> real \<times> 'e"
    and from_chart :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> 'a" +
  assumes oriented_transition_extension: "\<And>i j y. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow>
    y \<in> boundary_overlap i j \<Longrightarrow> \<exists>U V W F G. Ck_on 2 F U \<and> (0,y) \<in> U \<and>
      Ck_on 2 G V \<and> (\<forall>x\<in>U \<inter> closed_halfspace. F x \<in> V \<and> G (F x) = x \<and>
        F x \<in> closed_halfspace) \<and> (\<forall>x\<in>U. fst x = 0 \<longrightarrow>
          fst (F x) = 0) \<and> 0 < eucl.det (frechet_derivative F (at (0,y))) \<and>
      open W \<and> y \<in> W \<and> (\<forall>z\<in>W. boundary_transition i j z = snd (F (0,z)))"
begin

lemma positive_boundary_transition:
  assumes "i \<in> I"
    and "j \<in> I"
    and "y \<in> boundary_overlap i j"
  shows "0 < eucl.det (frechet_derivative (boundary_transition i j) (at y))"
proof -
  obtain U V W F G where smooth_F: "Ck_on 2 F U" and "(0,y) \<in> U"
    and smooth_G: "Ck_on 2 G V"
    and inverse: "\<forall>x\<in>U \<inter> closed_halfspace. F x \<in> V \<and> G (F x) = x \<and> F x \<in> closed_halfspace"
    and preserves_face: "\<forall>x\<in>U. fst x = 0 \<longrightarrow> fst (F x) = 0"
    and positive: "0 < eucl.det (frechet_derivative F (at (0,y)))"
    and "open W" "y \<in> W"
    and boundary_eq: "\<forall>z\<in>W. boundary_transition i j z = snd (F (0,z))"
    using oriented_transition_extension[OF assms] by blast
  have "0 < eucl.det (frechet_derivative (\<lambda>z. snd (F (0,z))) (at y))"
    by (rule positive_face_jacobian_from_product_extensions
        [OF smooth_F \<open>(0,y) \<in> U\<close> smooth_G _ _ _ _ positive])
       (use inverse preserves_face in auto)
  moreover have "frechet_derivative (boundary_transition i j) (at y) =
      frechet_derivative (\<lambda>z. snd (F (0,z))) (at y)"
    by (rule frechet_derivative_transform_within_open[OF \<open>open W\<close> \<open>y \<in> W\<close>])
       (use boundary_eq in auto)
  ultimately show ?thesis by simp
qed

end

locale positively_oriented_C2_halfspace_atlas =
  C2_halfspace_atlas M I D C to_chart from_chart
  for M :: "'a::topological_space set"
    and I :: "'i set"
    and D :: "'i \<Rightarrow> 'a set"
    and C :: "'i \<Rightarrow> (real \<times> 'e::euclidean_space) set"
    and to_chart :: "'i \<Rightarrow> 'a \<Rightarrow> real \<times> 'e"
    and from_chart :: "'i \<Rightarrow> real \<times> 'e \<Rightarrow> 'a" +
  assumes positive_coordinate_extension_exists: "\<And>i j y. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow>
    y \<in> boundary_overlap i j \<Longrightarrow> \<exists>U F. Ck_on 2 F U \<and> (0,y) \<in> U \<and>
      (\<forall>x\<in>U \<inter> closed_halfspace. F x = coordinate_transition i j x) \<and>
      0 < eucl.det (frechet_derivative F (at (0,y)))"
begin

lemma positive_coordinate_extension:
  assumes "i \<in> I" and "j \<in> I"
    and y: "y \<in> boundary_overlap i j"
    and C2F: "Ck_on 2 F U" and xU: "(0,y) \<in> U"
    and agreeF: "\<And>x. x \<in> U \<Longrightarrow> x \<in> closed_halfspace \<Longrightarrow> F x = coordinate_transition i j x"
  shows "0 < eucl.det (frechet_derivative F (at (0,y)))"
proof -
  obtain V G where C2G: "Ck_on 2 G V"
    and xV: "(0,y) \<in> V"
    and agreeG: "\<forall>x\<in>V \<inter> closed_halfspace. G x = coordinate_transition i j x"
    and positive: "0 < eucl.det (frechet_derivative G (at (0,y)))"
    using positive_coordinate_extension_exists[OF \<open>i \<in> I\<close> \<open>j \<in> I\<close> y] by blast
  have agree: "F x = G x" if "x \<in> U" "x \<in> V" "x \<in> closed_halfspace" for x
    using that agreeF agreeG by auto
  show ?thesis
    using product_halfspace_extension_jacobian_unique[OF C2F xU C2G xV agree] positive by simp
qed

lemma boundary_coefficient_transition_for_extensions:
  assumes "i \<in> I" and "j \<in> I"
    and y: "y \<in> boundary_overlap i j"
    and ext: "boundary_transition_extension i j y U V F G"
  shows "product_boundary_coeff (product_pull_near_top F G A) y =
    pull_top (boundary_transition i j) (product_boundary_coeff A) y"
proof -
  note C2F = boundary_transition_extensionD(1)[OF ext]
    and xU = boundary_transition_extensionD(2)[OF ext]
    and C2G = boundary_transition_extensionD(3)[OF ext]
    and local = boundary_transition_extensionD(4)[OF ext]
    and faceF = boundary_transition_extensionD(5)[OF ext]
    and faceG = boundary_transition_extensionD(6)[OF ext]
  have "open U" by (rule Ck_on_open[OF C2F])
  have "open V" by (rule Ck_on_open[OF C2G])
  have "(0,y) \<in> closed_halfspace"
    by (simp add: closed_halfspace_def)
  with local xU have FxV: "F (0,y) \<in> V"
    by blast
  have Fface: "fst (F (0,y)) = 0"
    using faceF xU by auto
  have C1F: "Ck_on (Suc 0) F U"
    by (rule Ck_on_mono[OF C2F]) simp
  have C1G: "Ck_on (Suc 0) G V"
    by (rule Ck_on_mono[OF C2G]) simp
  have dF: "F differentiable (at (0,y))"
    using C1F Ck_on_Suc_iff xU by blast
  have dG: "G differentiable (at (F (0,y)))"
    using C1G Ck_on_Suc_iff FxV by blast
  let ?W = "boundary_overlap i j \<inter> halfspace_face U"
  have "open ?W"
    using C2F Ck_on_face_restriction Ck_on_open boundary_overlap_open \<open>i \<in> I\<close> \<open>j \<in> I\<close>
    by blast
  have "y \<in> ?W"
    using y xU by (simp add: halfspace_face_def)
  have agree: "boundary_transition i j z = snd (F (0,z))" if "z \<in> ?W" for z
  proof -
    have "(0,z) \<in> U"
      using that by (simp add: halfspace_face_def)
    moreover have "(0,z) \<in> closed_halfspace"
      by (simp add: closed_halfspace_def)
    ultimately have "F (0,z) = coordinate_transition i j (0,z)"
      using local by auto
    then show ?thesis
      by (simp add: boundary_transition_def coordinate_transition_def)
  qed
  have face_jac: "frechet_derivative (\<lambda>z. snd (F (0,z))) (at y) =
      frechet_derivative (boundary_transition i j) (at y)"
    by (rule frechet_derivative_transform_within_open[OF \<open>open ?W\<close> \<open>y \<in> ?W\<close> agree, symmetric])
  have Fvalue: "snd (F (0,y)) = boundary_transition i j y"
    using agree \<open>y \<in> ?W\<close> by simp
  have inversew: "G (F q) = q" if "q \<in> U" and "0 \<le> fst q" for q
    using local closed_halfspace_def that by auto
  show ?thesis
    using product_boundary_coeff_pull_face_local_inverse
        [OF \<open>open U\<close> \<open>open V\<close> xU FxV Fface dF dG _ _ inversew] faceF faceG
    using Fvalue face_jac
    unfolding pull_top_def
    by presburger
qed

lemma positive_boundary_transition:
  assumes "i \<in> I" and "j \<in> I"
    and y: "y \<in> boundary_overlap i j"
  shows "0 < eucl.det (frechet_derivative (boundary_transition i j) (at y))"
proof -
  obtain U V F G where ext: "boundary_transition_extension i j y U V F G"
    using local_transition_extensions_inverse[OF assms] by blast
  note C2F = boundary_transition_extensionD(1)[OF ext]
    and xU = boundary_transition_extensionD(2)[OF ext]
    and C2G = boundary_transition_extensionD(3)[OF ext]
    and local = boundary_transition_extensionD(4)[OF ext]
    and face = boundary_transition_extensionD(5)[OF ext]
  have positive: "0 < eucl.det (frechet_derivative F (at (0,y)))"
    by (rule positive_coordinate_extension [OF assms C2F xU]) (use local in auto)
  have face_pos: "0 < eucl.det (frechet_derivative (\<lambda>z. snd (F (0,z))) (at y))"
    by (rule positive_face_jacobian_from_product_extensions[OF C2F xU C2G _ _ _ _ positive])
       (use local face in blast)+
  let ?W = "boundary_overlap i j \<inter> halfspace_face U"
  have "open ?W"
    using boundary_overlap_open[OF \<open>i \<in> I\<close> \<open>j \<in> I\<close>]
      Ck_on_open[OF Ck_on_face_restriction[OF C2F]]
    by (rule open_Int)
  have "y \<in> ?W"
    using y xU by (simp add: halfspace_face_def)
  have agree: "boundary_transition i j z = snd (F (0,z))" if "z \<in> ?W" for z
  proof -
    have "(0,z) \<in> closed_halfspace"
      by (simp add: closed_halfspace_def)
    with local that have "F (0,z) = coordinate_transition i j (0,z)"
      by (simp add: halfspace_face_def)
    then show ?thesis
      by (simp add: boundary_transition_def coordinate_transition_def)
  qed
  show ?thesis
    using face_pos by (simp only: frechet_derivative_transform_within_open[OF \<open>open ?W\<close> \<open>y \<in> ?W\<close> agree])
qed

end

end
