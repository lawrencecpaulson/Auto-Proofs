theory Row_Independence
  imports Finite_Grid "Bivariate_Resultants.Resultant_Multiplicity"
begin

section \<open>Vanishing polynomials on the grid\<close>

text \<open>Green, Section 3, proof of Lemma 3.1: summing the orders of
  specialised irreducible factors over the point configuration.\<close>

lemma sum_order_inj_on_le_degree:
  fixes p :: "complex poly"
  assumes "finite I" and "inj_on f I" and "p \<noteq> 0"
  shows "(\<Sum>i\<in>I. Polynomial.order (f i) p) \<le> degree p"
proof -
  let ?roots = "{x. poly p x = 0}"
  have "finite ?roots" by (rule poly_roots_finite[OF \<open>p \<noteq> 0\<close>])
  have image_finite: "finite (f ` I)" using \<open>finite I\<close> by simp
  have "(\<Sum>i\<in>I. Polynomial.order (f i) p) = (\<Sum>x\<in>f ` I. Polynomial.order x p)"
    using sum.reindex[OF \<open>inj_on f I\<close>, of "\<lambda>x. Polynomial.order x p"] by simp
  also have "... = (\<Sum>x\<in>(f ` I) \<inter> ?roots. Polynomial.order x p)"
  proof -
    have "(\<Sum>x\<in>f ` I. Polynomial.order x p) =
      (\<Sum>x\<in>f ` I. if poly p x = 0 then Polynomial.order x p else 0)"
      by (rule sum.cong) (auto intro: order_0I)
    then show ?thesis by (simp add: sum.inter_restrict[OF image_finite])
  qed
  also have "... \<le> (\<Sum>x\<in>?roots. Polynomial.order x p)"
    by (rule sum_mono2[OF \<open>finite ?roots\<close>]) auto
  also have "... \<le> degree p" by (rule sum_order_le_degree[OF \<open>p \<noteq> 0\<close>])
  finally show ?thesis .
qed

lemma pair_eval_specialize_second:
  fixes F :: "complex mpoly"
  assumes "bivariate F"
  shows "poly (specialize_second (snd z) F) (fst z) = pair_eval F z"
proof -
  have "insertion (\<lambda>i. if i = 0 then fst z else snd z) F =
    insertion (\<lambda>i. if i = 0 then fst z else if i = 1 then snd z else 0) F"
    by (rule insertion_irrelevant_vars) (use assms in \<open>auto simp: bivariate_def\<close>)
  then show ?thesis by (simp add: poly_specialize_second pair_eval_def)
qed

lemma bivariate_total_degree_le:
  fixes F :: "complex mpoly"
  assumes "bivariate F"
  shows "total_degree F \<le> MPoly_Type.degree F 0 + MPoly_Type.degree F 1"
proof -
  have "total_degree F \<le> (\<Sum>v\<in>vars F. MPoly_Type.degree F v)"
    by (rule total_degree_bound)
  also have "... \<le> (\<Sum>v\<in>{0,1}. MPoly_Type.degree F v)"
    by (rule sum_mono2) (use assms in \<open>auto simp: bivariate_def\<close>)
  finally show ?thesis by simp
qed

lemma sum_list_pair_products_le:
  fixes f g :: "'a \<Rightarrow> nat"
  shows "sum_list (map (\<lambda>x. f x * g x) xs) \<le>
    sum_list (map f xs) * sum_list (map g xs)"
proof (induct xs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have "f x * g x + sum_list (map (\<lambda>y. f y * g y) xs) \<le>
    f x * g x + sum_list (map f xs) * sum_list (map g xs)"
    using Cons.hyps by simp
  also have "... \<le> (f x + sum_list (map f xs)) * (g x + sum_list (map g xs))"
    by (simp add: algebra_simps)
  finally show ?case by simp
qed

definition green_first_derivative ::
    "nat \<Rightarrow> complex mpoly \<Rightarrow> complex \<times> complex \<Rightarrow> complex" where
  "green_first_derivative j F z =
    poly (map_poly (insertion (\<lambda>_. snd z))
      ((pderiv ^^ j) (mpoly_to_mpoly_poly 0 F))) (fst z)"

definition green_factor_order_mass ::
    "complex mpoly list \<Rightarrow> complex \<times> complex \<Rightarrow> nat" where
  "green_factor_order_mass Fs z =
    sum_list (map (\<lambda>G. Polynomial.order (fst z)
      (specialize_second (snd z) G)) Fs)"

locale green_point_configuration =
  fixes I :: "'i set" and point :: "'i \<Rightarrow> complex \<times> complex" and J :: nat
  assumes finite_points: "finite I"
    and distinct_second: "inj_on (snd \<circ> point) I"
    and zero_count:
      "\<And>F::complex mpoly. F \<noteq> 0 \<Longrightarrow> bivariate F \<Longrightarrow>
        card {i \<in> I. pair_eval F (point i) = 0} \<le> J * total_degree F"
begin

lemma irreducible_factor_order_sum:
  fixes F :: "complex mpoly"
  assumes "bivariate F" and "irreducible F"
    and "0 < MPoly_Type.degree F 0"
  shows "(\<Sum>i\<in>I. Polynomial.order (fst (point i))
      (specialize_second (snd (point i)) F)) \<le>
    J * total_degree F +
      2 * MPoly_Type.degree F 0 * MPoly_Type.degree F 1"
proof -
  let ?r = "first_resultant_poly F"
  have "?r \<noteq> 0"
    by (rule first_resultant_nonzero_irreducible[OF assms])
  have point_bound: "Polynomial.order (fst (point i))
      (specialize_second (snd (point i)) F) \<le>
      (if pair_eval F (point i) = 0 then 1 else 0) +
        Polynomial.order (snd (point i)) ?r"
    if "i \<in> I" for i
  proof (cases "pair_eval F (point i) = 0")
    case True
    then show ?thesis
      using first_resultant_multiplicity_irreducible[OF assms,
        where x="fst (point i)" and a="snd (point i)"]
      by simp
  next
    case False
    have "poly (specialize_second (snd (point i)) F) (fst (point i)) \<noteq> 0"
      using False pair_eval_specialize_second[OF \<open>bivariate F\<close>] by simp
    then have "Polynomial.order (fst (point i))
        (specialize_second (snd (point i)) F) = 0"
      by (rule order_0I)
    with False show ?thesis by simp
  qed
  have count: "(\<Sum>i\<in>I. if pair_eval F (point i) = 0 then 1 else 0) =
    card {i \<in> I. pair_eval F (point i) = 0}"
  proof -
    have "{i \<in> I. pair_eval F (point i) = 0} =
      I \<inter> {i. pair_eval F (point i) = 0}" by auto
    then show ?thesis using finite_points by (simp add: sum.If_cases)
  qed
  have root_bound: "card {i \<in> I. pair_eval F (point i) = 0} \<le>
    J * total_degree F"
    using \<open>irreducible F\<close> zero_count[OF _ \<open>bivariate F\<close>] unfolding irreducible_def by blast
  have resultant_bound: "(\<Sum>i\<in>I. Polynomial.order (snd (point i)) ?r) \<le>
    2 * MPoly_Type.degree F 0 * MPoly_Type.degree F 1"
    using sum_order_inj_on_le_degree[OF finite_points distinct_second \<open>?r \<noteq> 0\<close>]
      first_resultant_poly_degree_le[of F]
    by (simp add: o_def; linarith)
  have "(\<Sum>i\<in>I. Polynomial.order (fst (point i))
      (specialize_second (snd (point i)) F)) \<le>
      (\<Sum>i\<in>I. (if pair_eval F (point i) = 0 then 1 else 0) +
        Polynomial.order (snd (point i)) ?r)"
    by (rule sum_mono) (use point_bound in auto)
  also have "... = card {i \<in> I. pair_eval F (point i) = 0} +
      (\<Sum>i\<in>I. Polynomial.order (snd (point i)) ?r)"
    by (simp add: sum.distrib count)
  also have "... \<le>
    J * total_degree F + 2 * MPoly_Type.degree F 0 * MPoly_Type.degree F 1"
    using root_bound resultant_bound by linarith
  finally show ?thesis .
qed

lemma factor_list_order_sum:
  fixes Fs :: "complex mpoly list"
  assumes "\<And>G. G \<in> set Fs \<Longrightarrow> bivariate G \<and> irreducible G \<and> 0 <
    MPoly_Type.degree G 0"
  shows "(\<Sum>i\<in>I. green_factor_order_mass Fs (point i)) \<le>
    sum_list (map (\<lambda>G. J * total_degree G +
      2 * MPoly_Type.degree G 0 * MPoly_Type.degree G 1) Fs)"
  using assms
proof (induct Fs)
  case Nil
  then show ?case by (simp add: green_factor_order_mass_def)
next
  case (Cons G Fs)
  have G: "bivariate G" "irreducible G" "0 < MPoly_Type.degree G 0"
    using Cons.prems by auto
  have rest: "\<And>H. H \<in> set Fs \<Longrightarrow> bivariate H \<and> irreducible H \<and> 0 <
    MPoly_Type.degree H 0"
    using Cons.prems by auto
  have "(\<Sum>i\<in>I. Polynomial.order (fst (point i))
      (specialize_second (snd (point i)) G)) \<le>
      J * total_degree G +
        2 * MPoly_Type.degree G 0 * MPoly_Type.degree G 1"
    by (rule irreducible_factor_order_sum[OF G])
  moreover have "(\<Sum>i\<in>I. green_factor_order_mass Fs (point i)) \<le>
    sum_list (map (\<lambda>H. J * total_degree H +
      2 * MPoly_Type.degree H 0 * MPoly_Type.degree H 1) Fs)"
    by (rule Cons.hyps[OF rest])
  ultimately show ?case
    by (simp add: green_factor_order_mass_def sum.distrib; linarith)
qed

lemma factor_list_order_sum_degree:
  fixes Fs :: "complex mpoly list"
  assumes "\<And>G. G \<in> set Fs \<Longrightarrow> bivariate G \<and> irreducible G \<and> 0 <
    MPoly_Type.degree G 0"
  shows "(\<Sum>i\<in>I. green_factor_order_mass Fs (point i)) \<le>
    J * (sum_list (map (\<lambda>G. MPoly_Type.degree G 0) Fs) +
      sum_list (map (\<lambda>G. MPoly_Type.degree G 1) Fs)) +
    2 * sum_list (map (\<lambda>G. MPoly_Type.degree G 0) Fs) *
      sum_list (map (\<lambda>G. MPoly_Type.degree G 1) Fs)"
proof -
  let ?d0 = "\<lambda>G. MPoly_Type.degree G 0"
  let ?d1 = "\<lambda>G. MPoly_Type.degree G 1"
  have term_bound: "J * total_degree G + 2 * ?d0 G * ?d1 G \<le>
    J * (?d0 G + ?d1 G) + 2 * ?d0 G * ?d1 G"
    if "G \<in> set Fs" for G
    using bivariate_total_degree_le assms that
    by (intro add_mono mult_le_mono1) auto
  have "sum_list (map (\<lambda>G. J * total_degree G +
      2 * ?d0 G * ?d1 G) Fs) \<le>
    sum_list (map (\<lambda>G. J * (?d0 G + ?d1 G) +
      2 * ?d0 G * ?d1 G) Fs)"
    by (rule sum_list_mono) (rule term_bound)
  moreover have "sum_list (map (\<lambda>G. J * (?d0 G + ?d1 G) +
      2 * ?d0 G * ?d1 G) Fs) =
    J * (sum_list (map ?d0 Fs) + sum_list (map ?d1 Fs)) +
    2 * sum_list (map (\<lambda>G. ?d0 G * ?d1 G) Fs)"
    by (induct Fs) (simp_all add: algebra_simps)
  moreover have "sum_list (map (\<lambda>G. ?d0 G * ?d1 G) Fs) \<le>
    sum_list (map ?d0 Fs) * sum_list (map ?d1 Fs)"
    by (rule sum_list_pair_products_le)
  moreover have "(\<Sum>i\<in>I. green_factor_order_mass Fs (point i)) \<le>
    sum_list (map (\<lambda>G. J * total_degree G + 2 * ?d0 G * ?d1 G) Fs)"
    by (rule factor_list_order_sum[where Fs=Fs]) (rule assms)
  ultimately show ?thesis
    by linarith
qed

lemma nonexceptional_specialization_order:
  fixes F F0 :: "complex mpoly" and Fs :: "complex mpoly list"
  assumes factorization: "F = F0 * prod_list Fs"
    and pure: "vars F0 \<subseteq> {1}"
    and factors: "\<And>G. G \<in> set Fs \<Longrightarrow> bivariate G \<and> irreducible G \<and> 0 <
      MPoly_Type.degree G 0 \<and> (\<forall>a. specialize_second a G \<noteq> 0)"
    and good: "specialize_second (snd z) F0 \<noteq> 0"
    and vanishing: "\<forall>j<J. green_first_derivative j F z = 0"
  shows "J \<le> green_factor_order_mass Fs z"
proof -
  let ?a = "snd z"
  let ?x = "fst z"
  have regular: "\<And>G. G \<in> set Fs \<Longrightarrow> specialize_second ?a G \<noteq> 0"
    using factors by blast
  have product_nonzero: "specialize_second ?a (prod_list Fs) \<noteq> 0"
    by (rule specialize_first_prod_list_nonzero) (rule regular)
  have specialized: "specialize_second ?a F =
    specialize_second ?a F0 * specialize_second ?a (prod_list Fs)"
    using factorization by (simp add: specialize_first_mult)
  with good product_nonzero have specialized_nonzero: "specialize_second ?a F \<noteq> 0"
    by simp
  have multiplicity: "J \<le> Polynomial.order ?x (specialize_second ?a F)"
    using vanishing specialized_nonzero specialized_derivatives_zero_imp_order
    by (simp add: green_first_derivative_def)
  have constant_order: "Polynomial.order ?x (specialize_second ?a F0) = 0"
  proof -
    have "poly (specialize_second ?a F0) ?x \<noteq> 0"
      using pure good specialize_pure_second by simp
    then show ?thesis by (rule order_0I)
  qed
  have product_order: "Polynomial.order ?x (specialize_second ?a (prod_list Fs)) =
      green_factor_order_mass Fs z"
    unfolding green_factor_order_mass_def
    by (rule order_specialize_first_prod_list) (rule regular)
  show ?thesis
    using specialized good product_nonzero multiplicity constant_order product_order
    by (simp add: order_mult)
qed

lemma vanishing_polynomial_degree_bound:
  fixes F :: "complex mpoly"
  assumes "bivariate F" and "F \<noteq> 0"
    and vanishing: "\<And>i j. i \<in> I \<Longrightarrow> j < J \<Longrightarrow>
      green_first_derivative j F (point i) = 0"
  shows "J * card I \<le>
    J * (MPoly_Type.degree F 0 + MPoly_Type.degree F 1) +
      2 * MPoly_Type.degree F 0 * MPoly_Type.degree F 1"
proof -
  obtain F0 Fs where fac: "F = F0 * prod_list Fs"
    and f0nz: "F0 \<noteq> 0" and f0pure: "vars F0 \<subseteq> {1}"
    and factors: "\<And>G. G \<in> set Fs \<Longrightarrow> bivariate G \<and> irreducible G \<and> 0 <
      MPoly_Type.degree G 0 \<and> (\<forall>a. specialize_second a G \<noteq> 0)"
    using bivariate_factorization_regular[OF \<open>bivariate F\<close> \<open>F \<noteq> 0\<close>] by blast
  let ?bad = "{i \<in> I. specialize_second (snd (point i)) F0 = 0}"
  let ?good = "I - ?bad"
  let ?A = "sum_list (map (\<lambda>G. MPoly_Type.degree G 0) Fs)"
  let ?B = "sum_list (map (\<lambda>G. MPoly_Type.degree G 1) Fs)"
  have bad_bound: "card ?bad \<le> MPoly_Type.degree F0 1"
  proof -
    have "card {i \<in> I. specialize_second ((snd \<circ> point) i) F0 = 0} \<le>
      MPoly_Type.degree F0 1"
      by (rule pure_second_bad_indices_bound[
        OF finite_points distinct_second f0pure f0nz])
    then show ?thesis by simp
  qed
  have "?bad \<subseteq> I" by auto
  have partition: "card ?good + card ?bad = card I"
  proof -
    have "card ?bad \<le> card I"
      by (rule card_mono[OF finite_points \<open>?bad \<subseteq> I\<close>])
    then show ?thesis
      using finite_points \<open>?bad \<subseteq> I\<close> by (simp add: card_Diff_subset)
  qed
  have good_order: "J \<le> green_factor_order_mass Fs (point i)"
    if "i \<in> ?good" for i
    by (rule nonexceptional_specialization_order[OF fac f0pure factors])
      (use that vanishing in auto)
  have good_sum: "J * card ?good \<le>
    (\<Sum>i\<in>?good. green_factor_order_mass Fs (point i))"
  proof -
    have "(\<Sum>i\<in>?good. J) \<le> (\<Sum>i\<in>?good. green_factor_order_mass Fs (point i))"
      by (rule sum_mono) (rule good_order, auto)
    then show ?thesis by (simp add: mult.commute)
  qed
  have all_sum: "(\<Sum>i\<in>I. green_factor_order_mass Fs (point i)) \<le>
    J * (?A + ?B) + 2 * ?A * ?B"
    using factor_list_order_sum_degree[where Fs=Fs] by (metis factors)
  have subset_sum: "(\<Sum>i\<in>?good. green_factor_order_mass Fs (point i)) \<le>
    (\<Sum>i\<in>I. green_factor_order_mass Fs (point i))"
    by (rule sum_mono2[OF finite_points]) auto
  have f0degree: "MPoly_Type.degree F0 0 = 0"
    using f0pure by (auto simp: degree_eq_0_iff)
  have factor_nz: "\<And>G. G \<in> set Fs \<Longrightarrow> G \<noteq> 0"
    using factors unfolding irreducible_def by blast
  have degrees0: "MPoly_Type.degree F 0 = ?A"
    using factor_product_degree[OF fac f0nz factor_nz, where i=0]
      f0degree by simp
  have degrees1: "MPoly_Type.degree F 1 = MPoly_Type.degree F0 1 + ?B"
    by (rule factor_product_degree[OF fac f0nz factor_nz])
  have card_budget: "card I \<le> card ?good + MPoly_Type.degree F0 1"
    using partition bad_bound by linarith
  have cross_budget: "?A * ?B \<le> MPoly_Type.degree F 0 * MPoly_Type.degree F 1"
    using degrees0 degrees1 by (simp add: mult_left_mono)
  have "J * card I \<le> J * (card ?good + MPoly_Type.degree F0 1)"
    by (rule mult_left_mono[OF card_budget]) simp
  also have "... \<le> J * (?A + ?B + MPoly_Type.degree F0 1) + 2 * ?A * ?B"
    using good_sum subset_sum all_sum by (simp add: algebra_simps; linarith)
  also have "... \<le>
      J * (MPoly_Type.degree F 0 + MPoly_Type.degree F 1) +
        2 * MPoly_Type.degree F 0 * MPoly_Type.degree F 1"
    using degrees0 degrees1 cross_budget by (simp add: algebra_simps)
  finally show ?thesis .
qed

lemma no_vanishing_polynomial:
  fixes F :: "complex mpoly"
  assumes dimension: "J * card I > 2 * R * S + J * (R + S)"
    and "bivariate F"
    and degree_first: "MPoly_Type.degree F 0 \<le> R"
    and degree_second: "MPoly_Type.degree F 1 \<le> S"
    and vanishing: "\<And>i j. i \<in> I \<Longrightarrow> j < J \<Longrightarrow>
      green_first_derivative j F (point i) = 0"
  shows "F = 0"
proof (rule ccontr)
  assume "F \<noteq> 0"
  then have bound: "J * card I \<le>
    J * (MPoly_Type.degree F 0 + MPoly_Type.degree F 1) +
      2 * MPoly_Type.degree F 0 * MPoly_Type.degree F 1"
    by (rule vanishing_polynomial_degree_bound[OF \<open>bivariate F\<close> _ vanishing])
  have product_bound: "MPoly_Type.degree F 0 * MPoly_Type.degree F 1 \<le> R * S"
    by (rule mult_le_mono[OF degree_first degree_second])
  have sum_bound: "MPoly_Type.degree F 0 + MPoly_Type.degree F 1 \<le> R + S"
    using degree_first degree_second by simp
  have "J * (MPoly_Type.degree F 0 + MPoly_Type.degree F 1) \<le>
    J * (R + S)"
    by (rule mult_left_mono[OF sum_bound]) simp
  moreover have "2 * MPoly_Type.degree F 0 * MPoly_Type.degree F 1 \<le>
    2 * R * S"
    using product_bound by (simp add: mult_left_mono mult.assoc)
  ultimately have "J * card I \<le> 2 * R * S + J * (R + S)"
    using bound by linarith
  with dimension show False by simp
qed

end

section \<open>Linear independence of the derivative rows\<close>

text \<open>Green, Section 3, Lemma 3.1: a linear relation between the
  derivative rows is encoded as a bivariate coefficient polynomial.\<close>

definition green_monom_index :: "nat \<times> nat \<Rightarrow> nat \<Rightarrow>\<^sub>0 nat" where
  "green_monom_index k =
    Poly_Mapping.single 0 (fst k) + Poly_Mapping.single 1 (snd k)"

lemma green_monom_index_first [simp]:
  "Poly_Mapping.lookup (green_monom_index k) 0 = fst k"
  by (simp add: green_monom_index_def Poly_Mapping.lookup_add
    Poly_Mapping.lookup_single)

lemma green_monom_index_second [simp]:
  "Poly_Mapping.lookup (green_monom_index k) 1 = snd k"
  by (simp add: green_monom_index_def Poly_Mapping.lookup_add
    Poly_Mapping.lookup_single)

lemma green_monom_index_inj: "inj green_monom_index"
  by (rule injI) (metis green_monom_index_first
    green_monom_index_second prod.expand)

definition green_row_polynomial ::
    "(nat \<times> nat) set \<Rightarrow> (nat \<times> nat \<Rightarrow> complex) \<Rightarrow> complex mpoly" where
  "green_row_polynomial K c =
    (\<Sum>k\<in>K. MPoly_Type.monom (green_monom_index k) (c k))"

lemma green_row_polynomial_coefficient:
  assumes "finite K"
  shows "MPoly_Type.coeff (green_row_polynomial K c) (green_monom_index k) =
    (if k \<in> K then c k else 0)" (is "?lhs = ?rhs")
proof -
  have "?lhs = (\<Sum>t\<in>K. if green_monom_index t = green_monom_index k then c t else 0)"
    by (simp add: green_row_polynomial_def coeff_sum[OF assms] coeff_monom)
  also have "... = (\<Sum>t\<in>K. if t = k then c t else 0)"
  proof -
    have "green_monom_index t = green_monom_index k \<longleftrightarrow> t = k" for t
      using green_monom_index_inj by (auto dest: injD)
    then show ?thesis by simp
  qed
  also have "... = ?rhs"
    using assms by simp
  finally show ?thesis .
qed

lemma green_monom_index_keys:
  "Poly_Mapping.keys (green_monom_index k) \<subseteq> {0,1}"
proof -
  have "Poly_Mapping.keys (green_monom_index k) \<subseteq>
      Poly_Mapping.keys (Poly_Mapping.single 0 (fst k)) \<union>
      Poly_Mapping.keys (Poly_Mapping.single 1 (snd k))"
    unfolding green_monom_index_def by (rule Poly_Mapping.keys_add)
  also have "... \<subseteq> {0,1}" by auto
  finally show ?thesis .
qed

lemma green_row_polynomial_bivariate:
  assumes "finite K"
  shows "bivariate (green_row_polynomial K c)"
proof -
  have mono: "vars (MPoly_Type.monom (green_monom_index k) (c k)) \<subseteq> {0,1}" for k
    using vars_monom_subset[of "green_monom_index k" "c k"]
      green_monom_index_keys[of k] by blast
  have "vars (green_row_polynomial K c) \<subseteq>
      (\<Union>k\<in>K. vars (MPoly_Type.monom (green_monom_index k) (c k)))"
    unfolding green_row_polynomial_def
    by (rule vars_setsum[OF assms])
  then have "vars (green_row_polynomial K c) \<subseteq> {0,1}"
    using mono by blast
  then show ?thesis by (simp add: bivariate_def)
qed

lemma green_monom_degree_le:
  "MPoly_Type.degree (MPoly_Type.monom m (c::complex)) v \<le>
    Poly_Mapping.lookup m v"
  by (simp add: MPoly_Type.degree.rep_eq)

lemma green_row_polynomial_degree_le:
  assumes "finite K"
    and bound: "\<And>k. k \<in> K \<Longrightarrow> Poly_Mapping.lookup (green_monom_index k) v \<le> D"
  shows "MPoly_Type.degree (green_row_polynomial K c) v \<le> D"
proof -
  have point: "MPoly_Type.degree
      (MPoly_Type.monom (green_monom_index k) (c k)) v \<le> D"
    if "k \<in> K" for k
    using green_monom_degree_le[of "green_monom_index k" "c k" v]
      bound[OF that] by linarith
  have "MPoly_Type.degree (green_row_polynomial K c) v \<le>
    Max (insert 0 ((\<lambda>k. MPoly_Type.degree
      (MPoly_Type.monom (green_monom_index k) (c k)) v) ` K))"
    unfolding green_row_polynomial_def by (rule degree_sum[OF \<open>finite K\<close>])
  also have "... \<le> D"
    by (rule Max.boundedI) (use \<open>finite K\<close> point in auto)
  finally show ?thesis .
qed

lemma green_first_derivative_specialize:
  "green_first_derivative j F z =
    poly ((pderiv ^^ j) (specialize_second (snd z) F)) (fst z)"
  by (simp add: green_first_derivative_def specialize_first_higher_pderiv)

lemma specialize_second_sum:
  "specialize_second a (\<Sum>k\<in>K. F k) = (\<Sum>k\<in>K. specialize_second a (F k))"
proof (rule poly_ext)
  fix x
  show "poly (specialize_second a (\<Sum>k\<in>K. F k)) x =
    poly (\<Sum>k\<in>K. specialize_second a (F k)) x"
    by (induction K rule: infinite_finite_induct)
      (simp_all add: poly_specialize_second insertion_add)
qed

lemma green_first_derivative_sum:
  "green_first_derivative j (\<Sum>k\<in>K. F k) z =
    (\<Sum>k\<in>K. green_first_derivative j (F k) z)"
  by (simp add: green_first_derivative_specialize specialize_second_sum
    higher_pderiv_sum poly_sum)

lemma green_first_derivative_const_mult:
  "green_first_derivative j (Const c * F) z = c * green_first_derivative j F z"
proof -
  have "specialize_second (snd z) (Const c * F) =
    Polynomial.smult c (specialize_second (snd z) F)"
    by (rule poly_ext) (simp add: poly_specialize_second insertion_mult)
  then show ?thesis
    by (simp add: green_first_derivative_specialize higher_pderiv_smult)
qed

lemma green_monom_scalar:
  "MPoly_Type.monom m (c::complex) = Const c * MPoly_Type.monom m 1"
proof -
  have "Const c = MPoly_Type.monom 0 c"
    by (simp add: Const.abs_eq Const\<^sub>0_def MPoly_Type.monom.abs_eq)
  then show ?thesis by (simp add: MPoly_Type.mult_monom)
qed

lemma green_row_polynomial_derivative:
  "green_first_derivative j (green_row_polynomial K c) z =
    (\<Sum>k\<in>K. c k *
      green_first_derivative j (MPoly_Type.monom (green_monom_index k) 1) z)"
    (is "?lhs = ?rhs")
proof -
  have "?lhs =
      (\<Sum>k\<in>K. green_first_derivative j
        (MPoly_Type.monom (green_monom_index k) (c k)) z)"
    unfolding green_row_polynomial_def by (rule green_first_derivative_sum)
  also have "... = ?rhs"
  proof (rule sum.cong)
    show "K = K" by simp
    fix k assume "k \<in> K"
    have eq: "MPoly_Type.monom (green_monom_index k) (c k) =
      Const (c k) * MPoly_Type.monom (green_monom_index k) 1"
      by (rule green_monom_scalar)
    show "green_first_derivative j
      (MPoly_Type.monom (green_monom_index k) (c k)) z =
      c k * green_first_derivative j
      (MPoly_Type.monom (green_monom_index k) 1) z"
      by (subst eq) (rule green_first_derivative_const_mult)
  qed
  finally show ?thesis .
qed

definition green_row_indices :: "nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) set" where
  "green_row_indices R S = {..<R} \<times> {..<S}"

definition green_row_relation ::
    "(complex \<times> complex) set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
      (nat \<times> nat \<Rightarrow> complex) \<Rightarrow> bool" where
  "green_row_relation P J R S c \<longleftrightarrow>
    (\<forall>z\<in>P. \<forall>j<J.
      (\<Sum>k\<in>green_row_indices R S. c k *
        green_first_derivative j
          (MPoly_Type.monom (green_monom_index k) 1) z) = 0)"

lemma green_row_indices_finite [simp]: "finite (green_row_indices R S)"
  by (simp add: green_row_indices_def)

lemma green_row_polynomial_rectangle_degree:
  "MPoly_Type.degree (green_row_polynomial (green_row_indices R S) c) 0 \<le> R"
  "MPoly_Type.degree (green_row_polynomial (green_row_indices R S) c) 1 \<le> S"
proof -
  have finite: "finite (green_row_indices R S)" by simp
  have first: "Poly_Mapping.lookup (green_monom_index k) 0 \<le> R"
    if "k \<in> green_row_indices R S" for k
    using that by (auto simp: green_row_indices_def)
  have second: "Poly_Mapping.lookup (green_monom_index k) 1 \<le> S"
    if "k \<in> green_row_indices R S" for k
  proof -
    have "Poly_Mapping.lookup (green_monom_index k) 1 = snd k"
      by (rule green_monom_index_second)
    moreover have "snd k < S"
      using that by (auto simp: green_row_indices_def)
    ultimately show ?thesis by simp
  qed
  show "MPoly_Type.degree (green_row_polynomial (green_row_indices R S) c) 0 \<le> R"
    by (rule green_row_polynomial_degree_le[OF finite first])
  show "MPoly_Type.degree (green_row_polynomial (green_row_indices R S) c) 1 \<le> S"
    by (rule green_row_polynomial_degree_le[OF finite second])
qed

lemma (in green_point_configuration) green_rows_independent:
  assumes dimension: "J * card I > 2 * R * S + J * (R + S)"
    and relation: "green_row_relation (point ` I) J R S c"
  shows "\<And>k. k \<in> green_row_indices R S \<Longrightarrow> c k = 0"
proof -
  let ?K = "green_row_indices R S"
  let ?F = "green_row_polynomial ?K c"
  have "bivariate ?F"
    by (rule green_row_polynomial_bivariate) simp
  have degree_first: "MPoly_Type.degree ?F 0 \<le> R"
    and degree_second: "MPoly_Type.degree ?F 1 \<le> S"
    by (rule green_row_polynomial_rectangle_degree)+
  have vanishing: "green_first_derivative j ?F (point i) = 0"
    if "i \<in> I" and "j < J" for i j
    using relation that
    by (simp add: green_row_relation_def green_row_polynomial_derivative)
  have "?F = 0"
    by (rule no_vanishing_polynomial[OF dimension \<open>bivariate ?F\<close> degree_first degree_second
      vanishing])
  fix k assume "k \<in> ?K"
  have "MPoly_Type.coeff ?F (green_monom_index k) = c k"
    using \<open>k \<in> ?K\<close> by (simp add: green_row_polynomial_coefficient)
  with \<open>?F = 0\<close> show "c k = 0" by simp
qed

end
