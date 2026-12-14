theory Cart_Product
  imports Forms Product_Forms
begin

definition product_to_cart ::
    "(real \<times> 'e::euclidean_space) \<Rightarrow> real ^ (unit + 'e basis)"
  where "product_to_cart p =
    (\<chi> i. case_sum (\<lambda>u. fst p) (\<lambda>j. snd p \<bullet> Rep_basis j) i)"

definition cart_to_product ::
    "real ^ (unit + 'e::euclidean_space basis) \<Rightarrow> (real \<times> 'e)"
  where "cart_to_product v =
    (v $ Inl (), eucl_of_vec (\<chi> j. v $ Inr j))"

lemma cart_to_product_to_cart [simp]:
  "cart_to_product (product_to_cart p) = p"
proof -
  have "(\<chi> j. product_to_cart p $ Inr j) = eucl_to_vec (snd p)"
    by (simp add: vec_eq_iff product_to_cart_def)
  then show ?thesis unfolding cart_to_product_def
    by (simp add: product_to_cart_def)
qed

lemma fst_cart_to_product [simp]: "fst (cart_to_product v) = v $ Inl ()"
  by (simp add: cart_to_product_def)

lemma product_to_cart_to_product [simp]:
  "product_to_cart (cart_to_product v) = v"
  by (simp add: cart_to_product_def product_to_cart_def vec_eq_iff
      Rep_basis Rep_basis_inverse split: sum.splits)

lemma product_to_cart_linear: "linear product_to_cart"
  by (rule linearI)
     (auto simp: product_to_cart_def vec_eq_iff inner_add_left split: sum.splits)

lemma cart_to_product_linear: "linear cart_to_product"
proof (rule linearI)
  show "cart_to_product (x + y) = cart_to_product x + cart_to_product y" for x y
    by (metis product_to_cart_to_product cart_to_product_to_cart linear_add[OF product_to_cart_linear])
  show "cart_to_product (r *\<^sub>R x) = r *\<^sub>R cart_to_product x" for r x
    by (metis product_to_cart_to_product cart_to_product_to_cart linear_scale[OF product_to_cart_linear])
qed

lemma C2_on_imp_differentiable:
  assumes "Ck_on 2 f U" "x \<in> U"
  shows "f differentiable (at x)"
  using assms unfolding numeral_2_eq_2 Ck_on_Suc_iff by blast

lemma product_to_cart_bounded_linear:
  "bounded_linear (product_to_cart ::
      (real \<times> 'e::euclidean_space) \<Rightarrow> real ^ (unit + 'e basis))"
  by (simp add: linear_conv_bounded_linear[symmetric]
    product_to_cart_linear)

lemma cart_to_product_bounded_linear:
  "bounded_linear (cart_to_product ::
      real ^ (unit + 'e::euclidean_space basis) \<Rightarrow> (real \<times> 'e))"
  by (simp add: linear_conv_bounded_linear[symmetric]
    cart_to_product_linear)

lemma product_to_cart_frechet_derivative [simp]:
  "frechet_derivative (product_to_cart ::
      (real \<times> 'e::euclidean_space) \<Rightarrow> real ^ (unit + 'e basis))
      (at p) = product_to_cart"
  by (rule frechet_derivative_at[symmetric])
     (rule bounded_linear.has_derivative[OF product_to_cart_bounded_linear],
      simp)

lemma cart_to_product_frechet_derivative [simp]:
  "frechet_derivative (cart_to_product ::
      real ^ (unit + 'e::euclidean_space basis) \<Rightarrow> (real \<times> 'e))
      (at v) = cart_to_product"
  by (rule frechet_derivative_at[symmetric])
     (rule bounded_linear.has_derivative[OF cart_to_product_bounded_linear],
      simp)

definition cart_form_of_product ::
    "((real \<times> 'e::euclidean_space) \<Rightarrow>
      (real \<times> 'e)) \<Rightarrow>
      real ^ (unit + 'e basis) \<Rightarrow> real ^ (unit + 'e basis)"
  where "cart_form_of_product A v =
    product_to_cart (A (cart_to_product v))"

lemma cart_to_product_axis_normal [simp]:
  "cart_to_product (axis (Inl ()) 1) =
    (1, 0::'e::euclidean_space)"
  by (simp add: cart_to_product_def axis_def eucl_of_vec_def)

lemma cart_to_product_axis_tangential [simp]:
  "cart_to_product (axis (Inr j) 1) = (0, Rep_basis j)"
proof -
  have tail: "(\<chi> k. (axis (Inr j) (1::real)) $ Inr k) = axis j 1"
    by (simp add: vec_eq_iff axis_def)
  have normal: "(axis (Inr j) (1::real)) $ Inl () = 0" by (simp add: axis_def)
  show ?thesis by (simp only: cart_to_product_def normal tail eucl_of_vec_axis scaleR_one)
qed

lemma product_to_cart_normal [simp]:
  "product_to_cart p $ Inl () = fst p"
  by (simp add: product_to_cart_def)

lemma product_to_cart_tangential [simp]:
  "product_to_cart p $ Inr j = snd p \<bullet> Rep_basis j"
  by (simp add: product_to_cart_def)

text \<open>Changing from a Euclidean basis to Cartesian coordinates conjugates
  the derivative and preserves its determinant. We use this both on the
  full chart and on its boundary face.\<close>

locale euclidean_coordinates =
  fixes h :: "'a::euclidean_space \<Rightarrow> real ^ 'i::finite"
    and k :: "real ^ 'i \<Rightarrow> 'a"
  assumes linear_h: "linear h" and linear_k: "linear k"
    and kh [simp]: "\<And>x. k (h x) = x" and hk [simp]: "\<And>v. h (k v) = v"
    and basis_image: "h ` Basis = Basis"
begin

lemma coordinate_derivative:
  assumes "f differentiable (at x)"
  shows "frechet_derivative (h \<circ> f \<circ> k) (at (h x)) =
    h \<circ> frechet_derivative f (at x) \<circ> k"
proof -
  have dk: "(k has_derivative k) (at (h x))"
    by (rule linear_imp_has_derivative[OF linear_k])
  have df: "(f has_derivative frechet_derivative f (at x)) (at (k (h x)))"
    using assms by (simp add: frechet_derivative_works)
  have dh: "(h has_derivative h) (at (f (k (h x))))"
    by (rule linear_imp_has_derivative[OF linear_h])
  show ?thesis
    by (rule frechet_derivative_at[symmetric])
       (use has_derivative_compose[OF dk has_derivative_compose[OF df dh]] in
         \<open>simp add: comp_def\<close>)
qed

lemma coordinate_det:
  assumes "linear L"
  shows "eucl.det L = Determinants.det (matrix (h \<circ> L \<circ> k))"
proof -
  have pair: "finite_dimensional_vector_space_pair
    ((*\<^sub>R) :: real \<Rightarrow> 'a \<Rightarrow> 'a) Basis
    ((*\<^sub>R) :: real \<Rightarrow> real ^ 'i \<Rightarrow> real ^ 'i) Basis"
    by unfold_locales
  have inj_h: "inj h" by (metis kh injI)
  have "bij_betw h Basis Basis" using basis_image inj_h by (auto simp: bij_betw_def inj_on_def)
  then have "eucl.det L = eucl.det (h \<circ> L \<circ> inv h)"
    using linear_h by (intro finite_dimensional_vector_space_pair.det_basis_change[OF pair]) (auto simp: linear_def)
  moreover have "inv h = k" by (metis ext hk inv_f_f inj_h)
  moreover have "linear (h \<circ> L \<circ> k)"
    by (intro linear_compose linear_h linear_k assms)
  ultimately show ?thesis using eucl_det_conv_matrix_det by metis
qed

lemma coordinate_jacobian_det:
  assumes "f differentiable (at x)"
  shows "Determinants.det (jacobian (h \<circ> f \<circ> k) (at (h x))) =
    eucl.det (frechet_derivative f (at x))"
  using coordinate_det[OF linear_frechet_derivative[OF assms]]
  by (simp add: jacobian_def coordinate_derivative[OF assms])

end

lemma linear_eucl_to_vec: "linear eucl_to_vec"
  by (rule linearI) (simp_all add: vec_eq_iff inner_add_left)

lemma linear_eucl_of_vec: "linear eucl_of_vec"
  by (rule linearI) (simp_all add: eucl_of_vec_def scaleR_add_left sum.distrib scale_sum_right)

interpretation tangent_coordinates: euclidean_coordinates eucl_to_vec eucl_of_vec
  by (rule euclidean_coordinates.intro)
     (use linear_eucl_to_vec linear_eucl_of_vec transfer_eucl_vec_Basis in
       \<open>auto simp: rel_set_def eucl_vec_rel_altdef\<close>)

lemma product_to_cart_Basis:
  "product_to_cart ` (Basis :: (real \<times> 'e::euclidean_space) set) = Basis"
proof -
  have "cart_to_product ` (Basis :: (real ^ (unit + 'e basis)) set) =
      (Basis :: (real \<times> 'e) set)"
  proof (rule set_eqI)
    fix p :: "real \<times> 'e"
    have "p \<in> cart_to_product ` Basis \<longleftrightarrow>
        (\<exists>i::unit + 'e basis. p = cart_to_product (axis i 1))"
      by (auto simp: Basis_vec_def)
    also have "\<dots> \<longleftrightarrow> p = (1,0) \<or> (\<exists>b\<in>Basis. p = (0,b))"
    proof
      assume "\<exists>i::unit + 'e basis. p = cart_to_product (axis i 1)"
      then obtain i :: "unit + 'e basis" where "p = cart_to_product (axis i 1)" by blast
      then show "p = (1,0) \<or> (\<exists>b\<in>Basis. p = (0,b))"
        by (cases i) (auto intro: Rep_basis)
    next
      assume "p = (1,0) \<or> (\<exists>b\<in>Basis. p = (0,b))"
      then show "\<exists>i::unit + 'e basis. p = cart_to_product (axis i 1)"
        by (metis cart_to_product_axis_normal cart_to_product_axis_tangential Abs_basis_inverse)
    qed
    also have "\<dots> \<longleftrightarrow> p \<in> Basis" by (auto simp: Basis_prod_def Basis_real_def)
    finally show "p \<in> cart_to_product ` Basis \<longleftrightarrow> p \<in> Basis" .
  qed
  from arg_cong[OF this, of "image product_to_cart"] show ?thesis by (simp add: image_image)
qed

interpretation product_coordinates: euclidean_coordinates product_to_cart cart_to_product
  by (rule euclidean_coordinates.intro) (simp_all add: product_to_cart_linear cart_to_product_linear product_to_cart_Basis)

lemmas product_cart_det_linear = product_coordinates.coordinate_det

lemma product_to_cart_normal_axis:
  "product_to_cart (1,0) = axis (Inl ()) 1"
  by (metis cart_to_product_axis_normal product_to_cart_to_product)

lemma product_to_cart_tangent_axis:
  "product_to_cart (0,Rep_basis j) = axis (Inr j) 1"
  by (metis cart_to_product_axis_tangential product_to_cart_to_product)

lemma cart_form_of_product_frechet_derivative:
  assumes "A differentiable (at p)"
  shows "frechet_derivative (cart_form_of_product A) (at (product_to_cart p)) =
    product_to_cart \<circ> frechet_derivative A (at p) \<circ> cart_to_product"
  using product_coordinates.coordinate_derivative[OF assms]
  by (simp add: cart_form_of_product_def[abs_def] comp_def)

lemma sum_UNIV_unit_plus:
  fixes h :: "(unit + 'n::finite) \<Rightarrow> real"
  shows "(\<Sum>i\<in>UNIV. h i) =
    h (Inl ()) + (\<Sum>j\<in>UNIV. h (Inr j))"
proof -
  have decomp: "(UNIV::(unit + 'n) set) =
      {Inl ()} \<union> Inr ` (UNIV::'n set)"
  proof (rule set_eqI)
    fix x :: "unit + 'n"
    show "x \<in> UNIV \<longleftrightarrow>
        x \<in> {Inl ()} \<union> Inr ` (UNIV::'n set)"
      by (cases x) auto
  qed
  have inj: "inj_on Inr (UNIV::'n set)"
    by (rule inj_onI) simp
  have fin: "finite (Inr ` (UNIV::'n set))"
    by simp
  have nin: "Inl () \<notin> Inr ` (UNIV::'n set)"
    by auto
  have "(\<Sum>i\<in>UNIV. h i) =
      h (Inl ()) + (\<Sum>i\<in>Inr ` (UNIV::'n set). h i)"
    by (simp add: decomp sum.insert[OF fin nin])
  also have "\<dots> =
      h (Inl ()) + (\<Sum>j\<in>UNIV. h (Inr j))"
    by (simp add: sum.reindex[OF inj])
  finally show ?thesis .
qed

lemma product_exterior_top_cartesian:
  fixes A :: "(real \<times> 'e::euclidean_space) \<Rightarrow>
      (real \<times> 'e)"
  shows "product_exterior_top A p =
    fst (frechet_derivative A (at p) (1,0)) +
      (\<Sum>j\<in>UNIV. snd (frechet_derivative A (at p) (0,Rep_basis j)) \<bullet> Rep_basis j)"
  unfolding product_exterior_top_def UNIV_basis_eq
  by (subst sum.reindex[OF inj_Abs_basis]) (simp add: Abs_basis_inverse)

theorem exterior_top_cart_form_of_product:
  fixes A :: "(real \<times> 'e::euclidean_space) \<Rightarrow>
      (real \<times> 'e)"
  assumes dA: "A differentiable (at p)"
  shows "exterior_top (cart_form_of_product A) (product_to_cart p) =
    product_exterior_top A p"
proof -
  let ?D = "frechet_derivative A (at p)"
  have D: "frechet_derivative (cart_form_of_product A)
      (at (product_to_cart p)) =
    product_to_cart \<circ> ?D \<circ> cart_to_product"
    by (rule cart_form_of_product_frechet_derivative[OF dA])
  have "exterior_top (cart_form_of_product A) (product_to_cart p) =
      (\<Sum>i\<in>UNIV.
        (product_to_cart \<circ> ?D \<circ> cart_to_product)
          (axis i 1) $ i)"
    by (simp add: exterior_top_coordinate D)
  also have "\<dots> =
      fst (?D (1,0)) +
        (\<Sum>j\<in>UNIV. snd (?D (0,Rep_basis j)) \<bullet> Rep_basis j)"
    by (simp add: sum_UNIV_unit_plus)
  also have "\<dots> = product_exterior_top A p"
    by (simp add: product_exterior_top_cartesian)
  finally show ?thesis .
qed

definition product_form_of_cart ::
    "(real ^ (unit + 'e::euclidean_space basis) \<Rightarrow>
      real ^ (unit + 'e basis)) \<Rightarrow>
      (real \<times> 'e) \<Rightarrow> (real \<times> 'e)"
  where "product_form_of_cart B p =
    cart_to_product (B (product_to_cart p))"

lemma cart_form_of_product_form_of_cart [simp]:
  "cart_form_of_product (product_form_of_cart B) = B"
  by (rule ext)
     (simp add: cart_form_of_product_def product_form_of_cart_def)

lemma product_form_of_cart_form_of_product [simp]:
  "product_form_of_cart (cart_form_of_product A) = A"
  by (rule ext)
     (simp add: cart_form_of_product_def product_form_of_cart_def)

lemma product_form_of_cart_differentiable:
  fixes B :: "real ^ (unit + 'e::euclidean_space basis) \<Rightarrow>
    real ^ (unit + 'e basis)"
  assumes dB: "B differentiable (at (product_to_cart p))"
  shows "product_form_of_cart B differentiable (at p)"
proof -
  have dP: "product_to_cart differentiable (at p)"
    by (rule bounded_linear_imp_differentiable
        [OF product_to_cart_bounded_linear])
  have dPB: "(B \<circ> product_to_cart) differentiable (at p)"
    by (rule differentiable_chain_at[OF dP dB])
  have dC: "cart_to_product differentiable
      (at (B (product_to_cart p)))"
    by (rule bounded_linear_imp_differentiable
        [OF cart_to_product_bounded_linear])
  have dC': "cart_to_product differentiable
      (at ((B \<circ> product_to_cart) p))"
    using dC by simp
  have d: "(cart_to_product \<circ> (B \<circ> product_to_cart))
      differentiable (at p)"
    by (rule differentiable_chain_at[OF dPB dC'])
  show ?thesis
    unfolding product_form_of_cart_def
    using d by (simp add: comp_def)
qed

lemma cart_form_of_product_differentiable:
  fixes A :: "(real \<times> 'e::euclidean_space) \<Rightarrow>
      (real \<times> 'e)"
  assumes dA: "A differentiable (at p)"
  shows "cart_form_of_product A differentiable
    (at (product_to_cart p))"
proof -
  have dC: "cart_to_product differentiable
      (at (product_to_cart p))"
    by (rule bounded_linear_imp_differentiable
        [OF cart_to_product_bounded_linear])
  have dCA: "(A \<circ> cart_to_product) differentiable
      (at (product_to_cart p))"
    by (rule differentiable_chain_at[OF dC])
       (use dA in simp)
  have dP: "product_to_cart differentiable (at (A p))"
    by (rule bounded_linear_imp_differentiable
        [OF product_to_cart_bounded_linear])
  have dP': "product_to_cart differentiable
      (at ((A \<circ> cart_to_product) (product_to_cart p)))"
    using dP by simp
  have d: "(product_to_cart \<circ> (A \<circ> cart_to_product))
      differentiable (at (product_to_cart p))"
    by (rule differentiable_chain_at[OF dCA dP'])
  show ?thesis
    unfolding cart_form_of_product_def
    using d by (simp add: comp_def)
qed

lemma exterior_top_product_form_of_cart:
  fixes B :: "real ^ (unit + 'e::euclidean_space basis) \<Rightarrow>
    real ^ (unit + 'e basis)"
  assumes dB: "B differentiable (at (product_to_cart p))"
  shows "product_exterior_top (product_form_of_cart B) p =
    exterior_top B (product_to_cart p)"
proof -
  have d: "product_form_of_cart B differentiable (at p)"
    by (rule product_form_of_cart_differentiable[OF dB])
  have "exterior_top
      (cart_form_of_product (product_form_of_cart B))
      (product_to_cart p) =
      product_exterior_top (product_form_of_cart B) p"
    by (rule exterior_top_cart_form_of_product[OF d])
  then show ?thesis by simp
qed

definition cart_map_of_product ::
    "((real \<times> 'e::euclidean_space) \<Rightarrow>
      (real \<times> 'e)) \<Rightarrow>
      real ^ (unit + 'e basis) \<Rightarrow> real ^ (unit + 'e basis)"
  where "cart_map_of_product \<equiv> \<lambda>f v. product_to_cart (f (cart_to_product v))"

lemma cart_map_of_product_at [simp]:
  "cart_map_of_product f (product_to_cart p) =
    product_to_cart (f p)"
  by (simp add: cart_map_of_product_def)

lemma cart_map_of_product_differentiable_iff:
  "cart_map_of_product f differentiable (at (product_to_cart p)) \<longleftrightarrow>
    f differentiable (at p)"
proof -
  have eq: "cart_map_of_product f = cart_form_of_product f"
    by (simp add: cart_map_of_product_def cart_form_of_product_def[abs_def])
  show ?thesis unfolding eq
    using cart_form_of_product_differentiable[of f p]
      product_form_of_cart_differentiable[of "cart_form_of_product f" p] by auto
qed

lemma product_cart_jacobian_det:
  assumes "f differentiable (at x)"
  shows "Determinants.det (jacobian (cart_map_of_product f) (at (product_to_cart x))) =
    eucl.det (frechet_derivative f (at x))"
  using product_coordinates.coordinate_jacobian_det[OF assms]
  by (simp add: cart_map_of_product_def comp_def)

lemma Ck_on_cart_map_of_product:
  fixes f :: "(real \<times> 'e::euclidean_space) \<Rightarrow>
      (real \<times> 'e)"
  assumes C2: "Ck_on 2 f W"
  shows "Ck_on 2 (cart_map_of_product f)
    (cart_to_product -` W)"
proof -
  let ?U = "cart_to_product -` W"
  have "open W"
    by (rule Ck_on_open[OF C2])
  have contC: "\<And>v. continuous (at v) cart_to_product"
    by (rule bounded_linear.continuous[OF
        cart_to_product_bounded_linear continuous_ident])
  have openU: "open ?U"
    by (rule continuous_open_vimage[OF \<open>open W\<close> contC])
  have CkC: "Ck_on 2 cart_to_product ?U"
    by (rule Ck_on_bounded_linear
        [OF cart_to_product_bounded_linear openU])
  have CkF: "Ck_on 2 (\<lambda>v. f (cart_to_product v)) ?U"
    by (rule Ck_on_compose[OF C2 CkC]) auto
  have "Ck_on 2
      (\<lambda>v. product_to_cart (f (cart_to_product v))) ?U"
    by (rule Ck_on_bounded_linear_compose
        [OF product_to_cart_bounded_linear CkF])
  then show ?thesis
    unfolding cart_map_of_product_def .
qed

definition product_pull_near_top ::
    "((real \<times> 'e::euclidean_space) \<Rightarrow>
      (real \<times> 'e)) \<Rightarrow>
      ((real \<times> 'e) \<Rightarrow>
      (real \<times> 'e)) \<Rightarrow>
      ((real \<times> 'e) \<Rightarrow>
      (real \<times> 'e)) \<Rightarrow>
      (real \<times> 'e) \<Rightarrow>
      (real \<times> 'e)"
  where "product_pull_near_top f g A =
    product_form_of_cart
      (pull_near_top (cart_map_of_product f)
        (cart_map_of_product g) (cart_form_of_product A))"

lemma product_pull_near_top_derivative:
  assumes df: "f differentiable (at x)" and dg: "g differentiable (at (f x))"
  shows "product_pull_near_top f g A x = eucl.det (frechet_derivative f (at x)) *\<^sub>R
    frechet_derivative g (at (f x)) (A (f x))"
proof -
  have dg': "cart_map_of_product g differentiable (at (product_to_cart (f x)))"
    using dg by (simp only: cart_map_of_product_differentiable_iff)
  have D: "frechet_derivative (cart_map_of_product g) (at (product_to_cart (f x))) =
      product_to_cart \<circ> frechet_derivative g (at (f x)) \<circ> cart_to_product"
    using product_coordinates.coordinate_derivative[OF dg] by (simp add: comp_def cart_map_of_product_def)
  show ?thesis
    by (simp add: product_pull_near_top_def product_form_of_cart_def pull_near_top_def
        cart_form_of_product_def product_cart_jacobian_det[OF df]
        frechet_derivative_jacobian[OF dg', symmetric] D linear_scale[OF cart_to_product_linear])
qed

lemma product_pull_near_top_cong_open:
  fixes f g f' g' A :: "real \<times> 'e::euclidean_space
    \<Rightarrow> real \<times> 'e"
  assumes openU: "open U" and pU: "p \<in> U"
    and eqF: "\<And>q. q \<in> U \<Longrightarrow> f q = f' q"
    and openV: "open V" and fpV: "f p \<in> V"
    and eqG: "\<And>z. z \<in> V \<Longrightarrow> g z = g' z"
  shows "product_pull_near_top f g A p =
    product_pull_near_top f' g' A p"
proof -
  let ?u = "product_to_cart p"
  let ?U = "cart_to_product -` U"
  let ?V = "cart_to_product -` V"
  have contC: "\<And>v. continuous (at v) cart_to_product"
    by (rule bounded_linear.continuous[OF
        cart_to_product_bounded_linear continuous_ident])
  have openUc: "open ?U"
    by (rule continuous_open_vimage[OF openU contC])
  have openVc: "open ?V"
    by (rule continuous_open_vimage[OF openV contC])
  have uU: "?u \<in> ?U" using pU by simp
  have fuV: "cart_map_of_product f ?u \<in> ?V"
    using fpV by simp
  have fval: "cart_map_of_product f ?u =
      cart_map_of_product f' ?u"
    using eqF pU by simp
  have Df: "frechet_derivative (cart_map_of_product f)
      (at ?u) =
      frechet_derivative (cart_map_of_product f') (at ?u)"
    by (rule frechet_derivative_transform_within_open
      [OF openUc uU])
       (use eqF in
         \<open>auto simp: cart_map_of_product_def\<close>)
  have Dg: "frechet_derivative (cart_map_of_product g)
      (at (cart_map_of_product f ?u)) =
      frechet_derivative (cart_map_of_product g')
        (at (cart_map_of_product f ?u))"
    by (rule frechet_derivative_transform_within_open
      [OF openVc fuV])
       (use eqG in
         \<open>auto simp: cart_map_of_product_def\<close>)
  have gval: "cart_map_of_product g
      (cart_map_of_product f ?u) =
      cart_map_of_product g'
        (cart_map_of_product f ?u)"
    using eqG fpV by (simp add: cart_map_of_product_def)
  show ?thesis
    using fval Df Dg gval
    by (simp add: product_pull_near_top_def
      pull_near_top_def jacobian_def
      product_form_of_cart_def)
qed

abbreviation product_pull_top ::
    "((real \<times> 'e::euclidean_space) \<Rightarrow> real \<times> 'e) \<Rightarrow>
      (real \<times> 'e \<Rightarrow> real) \<Rightarrow> real \<times> 'e \<Rightarrow> real"
  where "product_pull_top f T \<equiv> pull_top f T"

theorem product_exterior_top_pull_near_top_C2:
  fixes f g A :: "(real \<times> 'e::euclidean_space) \<Rightarrow>
      (real \<times> 'e)"
  assumes C2f: "Ck_on 2 (cart_map_of_product f) U"
    and pU: "product_to_cart p \<in> U"
    and C2g: "Ck_on 2 (cart_map_of_product g) V"
    and image: "\<And>v. v \<in> U \<Longrightarrow>
      cart_map_of_product f v \<in> V"
    and inverse: "\<And>v. v \<in> U \<Longrightarrow>
      cart_map_of_product g (cart_map_of_product f v) = v"
    and dA: "A differentiable (at (f p))"
  shows "product_exterior_top (product_pull_near_top f g A) p =
    product_pull_top f (product_exterior_top A) p"
proof -
  let ?F = "cart_map_of_product f"
  let ?G = "cart_map_of_product g"
  let ?B = "cart_form_of_product A"
  let ?v = "product_to_cart p"
  have dB: "?B differentiable (at (?F ?v))"
    using cart_form_of_product_differentiable[OF dA]
    by simp
  have dPB: "pull_near_top ?F ?G ?B differentiable (at ?v)"
    by (rule pull_near_top_differentiable_C2
        [OF C2f pU C2g image[OF pU] dB])
  have lhs: "product_exterior_top (product_pull_near_top f g A) p =
      exterior_top (pull_near_top ?F ?G ?B) ?v"
    unfolding product_pull_near_top_def
    by (rule exterior_top_product_form_of_cart[OF dPB])
  have nat: "exterior_top (pull_near_top ?F ?G ?B) ?v =
      pull_top ?F (exterior_top ?B) ?v"
    by (rule exterior_top_pull_near_top_C2
        [OF C2f pU C2g image inverse dB])
  have dF: "?F differentiable (at ?v)"
    by (rule C2_on_imp_differentiable[OF C2f pU])
  have df: "f differentiable (at p)"
    using dF by (simp only: cart_map_of_product_differentiable_iff)
  have rhs: "pull_top ?F (exterior_top ?B) ?v =
      product_pull_top f (product_exterior_top A) p"
    by (subst pull_top_cartesian[OF dF])
       (simp add: product_cart_jacobian_det[OF df] pull_top_def
      exterior_top_cart_form_of_product[OF dA])
  show ?thesis
    using lhs nat rhs by simp
qed

theorem product_exterior_top_pull_near_top_C2_on:
  fixes f g A :: "(real \<times> 'e::euclidean_space) \<Rightarrow>
      (real \<times> 'e)"
  assumes C2f: "Ck_on 2 f W" and pW: "p \<in> W"
    and C2g: "Ck_on 2 g Z"
    and image: "\<And>q. q \<in> W \<Longrightarrow> f q \<in> Z"
    and inverse: "\<And>q. q \<in> W \<Longrightarrow> g (f q) = q"
    and dA: "A differentiable (at (f p))"
  shows "product_exterior_top (product_pull_near_top f g A) p =
    product_pull_top f (product_exterior_top A) p"
proof -
  let ?U = "cart_to_product -` W"
  let ?V = "cart_to_product -` Z"
  have C2F: "Ck_on 2 (cart_map_of_product f) ?U"
    by (rule Ck_on_cart_map_of_product[OF C2f])
  have C2G: "Ck_on 2 (cart_map_of_product g) ?V"
    by (rule Ck_on_cart_map_of_product[OF C2g])
  have pU: "product_to_cart p \<in> ?U"
    using pW by simp
  have image': "\<And>v. v \<in> ?U \<Longrightarrow>
      cart_map_of_product f v \<in> ?V"
    using image by (simp add: cart_map_of_product_def)
  have inverse': "\<And>v. v \<in> ?U \<Longrightarrow>
      cart_map_of_product g (cart_map_of_product f v) = v"
    using inverse by (simp add: cart_map_of_product_def)
  show ?thesis
    by (rule product_exterior_top_pull_near_top_C2
        [OF C2F pU C2G image' inverse' dA])
qed

end
