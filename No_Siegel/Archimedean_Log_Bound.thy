theory Archimedean_Log_Bound
  imports Archimedean_Conjugate Quantitative_Finish
begin

section \<open>The logarithmic determinant bound\<close>

text \<open>Green, Section 4: summing the two-embedding estimate across
  the evaluation grid gives the squared feature-row norm.\<close>

lemma green_gram_feature_sq_norm_as_sum:
  assumes "distinct idxs" "set idxs = I"
  shows "sq_norm (green_gram_feature d idxs f k) =
    (\<Sum>i\<in>I. real_of_int (green_quad_coeff_pair d (f k i) (f k i)))"
  using green_gram_feature_dot[OF assms, of d f k k]
  by (simp add: sq_norm_vec_as_cscalar_prod green_gram_entry_def)

lemma green_gram_feature_sq_norm_bound:
  assumes idxs: "distinct idxs" "set idxs = I"
    and "finite I"
    and bound: "\<And>i. i \<in> I \<Longrightarrow>
      real_of_int (green_quad_coeff_pair d (f k i) (f k i)) \<le> M"
  shows "sq_norm (green_gram_feature d idxs f k) \<le> real (card I) * M"
proof -
  have "sq_norm (green_gram_feature d idxs f k) =
    (\<Sum>i\<in>I. real_of_int (green_quad_coeff_pair d (f k i) (f k i)))"
    by (rule green_gram_feature_sq_norm_as_sum[OF idxs])
  also have "... \<le> (\<Sum>i\<in>I. M)"
    by (rule sum_mono) (rule bound)
  also have "... = real (card I) * M"
    using \<open>finite I\<close> by simp
  finally show ?thesis .
qed

lemma (in green_quadratic_character) green_paper_row_coeff_pair_bound:
  assumes "0 < N" and "r < R" and "j \<le> J"
    and p: "p \<in> green_lattice_grid d N"
  shows "real_of_int
    (green_quad_coeff_pair d
      (green_quad_coeff d (green_row_value (r,s) j p))
      (green_quad_coeff d (green_row_value (r,s) j p))) \<le>
    2 * (real R ^ J *
      (2 * real N * sqrt (real q)) ^ (r+s)) ^ 2"
proof -
  obtain x y :: nat where "x < N" and "y < N"
    and peq: "p = diagonal_point (cpx_sqrt d) (of_nat x, of_nat y)"
    using p by (auto simp: diagonal_grid_def natural_grid_def)
  let ?B = "2 * real N * sqrt (real q)"
  have "1 \<le> ?B" by (rule green_paper_box_ge_one[OF \<open>0 < N\<close>])
  have integral: "green_quadratic_integer d (fst p)" "green_quadratic_integer d (snd p)"
    by (simp_all add: peq green_lattice_coordinates_quadratic_integer)
  have swap: "green_quad_galois d (fst p) = snd p" "green_quad_galois d (snd p) = fst p"
    using green_quad_galois_diagonal_coordinates[OF lattice_slope_irrational, of x y]
    by (simp_all add: peq)
  have bounds: "norm (fst p) \<le> ?B" "norm (snd p) \<le> ?B"
    using green_paper_coordinate_norm_bound[OF \<open>x < N\<close> \<open>y < N\<close>] by (simp_all add: peq)
  show ?thesis
    by (rule green_row_coeff_pair_bound[OF lattice_slope_irrational integral swap
          \<open>r < R\<close> \<open>j \<le> J\<close> \<open>1 \<le> ?B\<close> bounds])
qed

lemma (in green_quadratic_character) green_paper_feature_sq_norm_bound:
  assumes "0 < N" and "r < R"
    and idxs: "distinct idxs"
      "set idxs = green_lattice_grid d N \<times> {..<J}"
  shows "sq_norm
    (green_gram_feature d idxs (green_row_gram_coeff d) (r,s)) \<le>
    real (N * N * J) *
      (2 * (real R ^ J *
        (2 * real N * sqrt (real q)) ^ (r+s)) ^ 2)"
proof -
  let ?P = "green_lattice_grid d N"
  let ?I = "?P \<times> {..<J}"
  have "finite ?P"
    by (simp add: diagonal_grid_def natural_grid_finite)
  have "finite ?I"
    by (simp add: \<open>finite ?P\<close>)
  have injective: "inj_on (diagonal_point (cpx_sqrt d))
      (natural_grid N \<times> natural_grid N)"
    using natural_diagonal_second_distinct[OF lattice_slope_irrational]
    by (auto simp: inj_on_def)
  have cardP: "card ?P = N * N"
    unfolding diagonal_grid_def
    by (simp add: card_image[OF injective] natural_grid_card
      natural_grid_finite)
  have cardI: "card ?I = N * N * J"
    by (simp add: cardP \<open>finite ?P\<close>)
  have entry: "real_of_int
      (green_quad_coeff_pair d
        (green_row_gram_coeff d (r,s) ij)
        (green_row_gram_coeff d (r,s) ij)) \<le>
      2 * (real R ^ J *
        (2 * real N * sqrt (real q)) ^ (r+s)) ^ 2"
    if "ij \<in> ?I" for ij
  proof -
    obtain p j where peq: "ij = (p,j)" by (cases ij) auto
    have "p \<in> ?P" and "j \<le> J"
      using \<open>ij \<in> ?I\<close> by (auto simp: peq)
    show ?thesis
      using green_paper_row_coeff_pair_bound[OF \<open>0 < N\<close> \<open>r < R\<close> \<open>j \<le> J\<close> \<open>p \<in> ?P\<close>]
      by (simp add: peq green_row_gram_coeff_def)
  qed
  have "sq_norm
      (green_gram_feature d idxs (green_row_gram_coeff d) (r,s))
      \<le> real (card ?I) *
        (2 * (real R ^ J *
          (2 * real N * sqrt (real q)) ^ (r+s)) ^ 2)"
    by (rule green_gram_feature_sq_norm_bound[OF idxs \<open>finite ?I\<close>], rule entry)
  then show ?thesis by (simp add: cardI)
qed

text \<open>Green, Section 4: an explicit archimedean product bound for
  the integer Gram determinant at the paper's parameters.\<close>

lemma (in green_quadratic_character) green_paper_gram_archimedean_product:
  assumes "even cparam" and "2 \<le> cparam"
    and "2 * cparam \<le> q ^ (cparam div 2)"
    and idxs: "distinct idxs"
      "set idxs = green_lattice_grid d (green_N q cparam) \<times> {..<green_J q cparam}"
  shows "real_of_int (green_row_gram_determinant d
      (green_lattice_grid d (green_N q cparam))
      (green_J q cparam) (green_X q cparam) (green_J q cparam))
    \<le> prod_list (map
      (\<lambda>(r,s). real (green_N q cparam * green_N q cparam *
        green_J q cparam) *
        (2 * (real (green_X q cparam) ^ (green_J q cparam) *
          (2 * real (green_N q cparam) * sqrt (real q)) ^ (r+s)) ^ 2))
      (green_row_order (green_X q cparam) (green_J q cparam)))"
proof -
  let ?N = "green_N q cparam"
  let ?J = "green_J q cparam"
  let ?R = "green_X q cparam"
  let ?P = "green_lattice_grid d ?N"
  let ?ks = "green_row_order ?R ?J"
  let ?f = "\<lambda>k. sq_norm (green_gram_feature d idxs (green_row_gram_coeff d) k)"
  let ?g = "\<lambda>(r,s). real (?N * ?N * ?J) *
    (2 * (real ?R ^ ?J *
      (2 * real ?N * sqrt (real q)) ^ (r+s)) ^ 2)"
  have "0 < ?N"
    by (rule green_N_positive[OF char.n])
  have bound: "?f k \<le> ?g k" if "k \<in> set ?ks" for k
  proof -
    obtain r s where keq: "k = (r,s)" by (cases k) auto
    have "r < ?R"
      using \<open>k \<in> set ?ks\<close> by (auto simp: keq green_row_indices_def)
    have "sq_norm
      (green_gram_feature d idxs (green_row_gram_coeff d) (r,s)) \<le>
      real (?N * ?N * ?J) *
        (2 * (real ?R ^ ?J *
          (2 * real ?N * sqrt (real q)) ^ (r+s)) ^ 2)"
      by (rule green_paper_feature_sq_norm_bound[OF \<open>0 < ?N\<close> \<open>r < ?R\<close> idxs])
    then show ?thesis by (simp add: keq)
  qed
  have "0 \<le> (map ?f ?ks) ! i \<and> (map ?f ?ks) ! i \<le> (map ?g ?ks) ! i"
    if "i < length ?ks" for i
  proof -
    show ?thesis using that bound[OF nth_mem[OF that]] by (simp add: sq_norm_vec_ge_0)
  qed
  then have prod_bound: "prod_list (map ?f ?ks) \<le> prod_list (map ?g ?ks)"
    using prod_list_le_mono[of "map ?f ?ks" "map ?g ?ks"] by simp
  have "real_of_int (green_row_gram_determinant d ?P ?J ?R ?J) \<le>
    prod_list (map ?f ?ks)"
    using green_paper_gram_hadamard[OF assms] by (simp add: o_def)
  with prod_bound show ?thesis by simp
qed

text \<open>Green, Section 4: summing the row exponents is the arithmetic
  step in the logarithmic determinant estimate.\<close>

lemma green_row_order_exponent_sum:
  "sum_list (map (\<lambda>k. real (fst k + snd k)) (green_row_order R S)) =
    real (R * S) * (real (R + S) - 2) / 2" (is "?lhs = ?rhs")
proof -
  have as_set: "?lhs = (\<Sum>k\<in>green_row_indices R S. real (fst k + snd k))"
    by (simp add: sum_list_distinct_conv_sum_set)
  have inner: "(\<Sum>s<S. real (r+s)) = real S * real r + (\<Sum>s<S. real s)" for r
    by (simp add: sum.distrib sum_distrib_left)
  have double: "(\<Sum>r<R. \<Sum>s<S. real (r+s)) =
    real S * (\<Sum>r<R. real r) + real R * (\<Sum>s<S. real s)"
    by (simp add: inner sum.distrib sum_distrib_left)
  have "(\<Sum>k\<in>green_row_indices R S. real (fst k + snd k)) =
    (\<Sum>r<R. \<Sum>s<S. real (r+s))"
    unfolding green_row_indices_def
    by (subst sum.cartesian_product)
      (simp add: case_prod_unfold)
  also have "... = ?rhs"
    unfolding double green_real_index_sum
    by (simp add: algebra_simps)
  finally show ?thesis using as_set by simp
qed

lemma green_row_order_product_log:
  fixes A B :: real
  assumes "0 < A" and "0 < B"
  shows "ln (prod_list (map
      (\<lambda>k. A * B ^ (2 * (fst k + snd k)))
      (green_row_order R S))) =
    real (R * S) * ln A +
      real (R * S) * (real (R + S) - 2) * ln B" (is "_ = ?rhs")
proof -
  let ?ks = "green_row_order R S"
  let ?f = "\<lambda>k. A * B ^ (2 * (fst k + snd k))"
  have point: "ln (?f k) = ln A + (2 * ln B) * real (fst k + snd k)" for k
    using assms by (simp add: ln_mult ln_realpow mult_ac)
  have "ln (prod_list (map ?f ?ks)) = sum_list (map (\<lambda>k. ln (?f k)) ?ks)"
    by (simp only: green_row_order_distinct
          flip: prod.distinct_set_conv_list sum.distinct_set_conv_list)
       (rule ln_prod, use assms in auto)
  also have "... =
      real (length ?ks) * ln A +
        2 * ln B *
          sum_list (map (\<lambda>k. real (fst k + snd k)) ?ks)"
    by (simp only: point sum_list_addf sum_list_const_mult sum_list_triv)
  also have "... = ?rhs"
    by (simp only: green_row_order_length green_row_order_exponent_sum; simp add: mult_ac)
  finally show ?thesis .
qed

lemma (in green_quadratic_character) green_paper_gram_archimedean_log:
  assumes "even cparam" and "2 \<le> cparam"
    and large: "2 * cparam \<le> q ^ (cparam div 2)"
    and "distinct idxs"
      "set idxs = green_lattice_grid d (green_N q cparam) \<times> {..<green_J q cparam}"
  shows "ln (real_of_int (green_row_gram_determinant d
      (green_lattice_grid d (green_N q cparam))
      (green_J q cparam) (green_X q cparam) (green_J q cparam)))
    \<le> real (green_X q cparam * green_J q cparam) *
        ln (2 * real (green_N q cparam * green_N q cparam *
          green_J q cparam)) +
      2 * real (green_J q cparam) *
        real (green_X q cparam * green_J q cparam) *
        ln (real (green_X q cparam)) +
      real (green_X q cparam * green_J q cparam) *
        real (green_X q cparam + green_J q cparam) *
        ln (2 * real (green_N q cparam) * sqrt (real q))"
proof -
  let ?N = "green_N q cparam"
  let ?J = "green_J q cparam"
  let ?R = "green_X q cparam"
  let ?B = "2 * real ?N * sqrt (real q)"
  let ?A = "2 * real (?N * ?N * ?J) * real ?R ^ (2 * ?J)"
  let ?P = "green_lattice_grid d ?N"
  let ?ks = "green_row_order ?R ?J"
  let ?g = "\<lambda>(r,s). real (?N * ?N * ?J) * (2 * (real ?R ^ ?J * ?B ^ (r+s)) ^ 2)"
  have "0 < ?N"
    by (rule green_N_positive[OF char.n])
  have "0 < ?J" by (rule green_paper_J_positive[OF \<open>even cparam\<close> \<open>2 \<le> cparam\<close> large])
  have "0 < ?R"
    by (rule green_X_positive[OF char.n])
  have "1 \<le> ?B" by (rule green_paper_box_ge_one[OF \<open>0 < ?N\<close>])
  then have "0 < ?B" by linarith
  have Cpos: "0 < 2 * real (?N * ?N * ?J)"
    using \<open>0 < ?N\<close> \<open>0 < ?J\<close> by simp
  with \<open>0 < ?R\<close> have "0 < ?A" by simp
  have cap: "?g k = ?A * ?B ^ (2 * (fst k + snd k))" for k
  proof (cases k)
    case (Pair r s)
    have powR: "(real ?R ^ ?J) ^ 2 = real ?R ^ (2 * ?J)"
      by (simp add: power_mult[symmetric] mult.commute)
    have powB: "(?B ^ (r+s)) ^ 2 = ?B ^ (2 * (r+s))"
      by (simp add: power_mult[symmetric] mult.commute)
    have pow: "(real ?R ^ ?J * ?B ^ (r+s)) ^ 2 =
      real ?R ^ (2 * ?J) * ?B ^ (2 * (r+s))"
      by (simp only:
        power_mult_distrib[of "real ?R ^ ?J" "?B ^ (r+s)" 2]
        powR powB)
    have "?g (r,s) = 2 * real (?N * ?N * ?J) * (real ?R ^ ?J * ?B ^ (r+s)) ^ 2"
      by (simp add: mult_ac)
    also have "... = ?A * ?B ^ (2 * (r+s))"
      by (subst pow) (simp add: mult_ac)
    finally show ?thesis using Pair by simp
  qed
  have Rpow: "0 < real ?R ^ (2 * ?J)"
    using \<open>0 < ?R\<close> by simp
  have lnA: "ln ?A = ln (2 * real (?N * ?N * ?J)) + 2 * real ?J * ln (real ?R)"
    using Cpos Rpow ln_mult_pos by (simp add: ln_realpow)
  have log_product: "ln (prod_list (map ?g ?ks)) =
      real (?R * ?J) * ln (2 * real (?N * ?N * ?J)) +
      2 * real ?J * real (?R * ?J) * ln (real ?R) +
      real (?R * ?J) * (real (?R + ?J) - 2) * ln ?B"
  proof -
    have map_eq: "map ?g ?ks = map (\<lambda>k. ?A * ?B ^ (2 * (fst k + snd k))) ?ks"
      using cap by simp
    have "ln (prod_list (map ?g ?ks)) =
      ln (prod_list (map (\<lambda>k. ?A * ?B ^ (2 * (fst k + snd k))) ?ks))"
      by (simp only: map_eq)
    also have "... =
      real (?R * ?J) * ln ?A + real (?R * ?J) * (real (?R + ?J) - 2) * ln ?B"
      by (rule green_row_order_product_log[OF \<open>0 < ?A\<close> \<open>0 < ?B\<close>])
    also have "... =
        real (?R * ?J) * ln (2 * real (?N * ?N * ?J)) +
        2 * real ?J * real (?R * ?J) * ln (real ?R) +
        real (?R * ?J) * (real (?R + ?J) - 2) * ln ?B"
      by (simp only: lnA; simp add: algebra_simps)
    finally show ?thesis .
  qed
  have detpos: "0 < real_of_int (green_row_gram_determinant d ?P ?J ?R ?J)"
    using green_paper_gram_determinant_positive
      [OF \<open>even cparam\<close> \<open>2 \<le> cparam\<close> large] by simp
  have detprod: "real_of_int (green_row_gram_determinant d ?P ?J ?R ?J) \<le>
    prod_list (map ?g ?ks)"
    using green_paper_gram_archimedean_product
      [OF assms]
    by simp
  have "0 \<le> ln ?B" using \<open>1 \<le> ?B\<close> by simp
  then have "0 \<le> 2 * real (?R * ?J) * ln ?B"
    by simp
  then show ?thesis using ln_mono[OF detprod detpos] log_product
    by (simp add: algebra_simps; linarith)
qed

section \<open>The bound in terms of the conductor\<close>

text \<open>An explicit version of the last estimate in Green's Section 4.
  The constant 11 absorbs the three finite parameter errors.\<close>

lemma green_archimedean_parameter_coefficient:
  fixes c x j :: real
  assumes "2 \<le> c" and "c \<le> x"
    and "0 \<le> j" and "c * j \<le> x"
  shows "4 * c + 2 * j * c + (x + j) * (c + 5) / 2 \<le> x * (c + 22) / 2"
proof -
  have "2 * j \<le> c * j" by (rule mult_right_mono[OF \<open>2 \<le> c\<close> \<open>0 \<le> j\<close>])
  with assms show ?thesis by (simp add: field_simps; linarith)
qed

lemma green_archimedean_log_four:
  fixes q :: nat
  assumes "2 \<le> q"
  shows "ln (4::real) \<le> 2 * ln (real q)"
proof -
  have sq: "(4::real) \<le> (real q)\<^sup>2"
    using power_mono[of "2::real" "real q" 2] assms by simp
  have "ln (4::real) \<le> ln ((real q)\<^sup>2)"
    by (rule ln_mono) (use sq in simp_all)
  also have "... = 2 * ln (real q)"
    by (simp add: ln_realpow)
  finally show ?thesis .
qed

lemma green_archimedean_log_box:
  fixes q cparam :: nat
  assumes "2 \<le> q" and "even cparam"
  shows "ln (2 * real (green_N q cparam) * sqrt (real q)) \<le>
    (real cparam + 5) / 2 * ln (real q)"
proof -
  have "0 < real q" using \<open>2 \<le> q\<close> by simp
  then have "0 < sqrt (real q)" by simp
  have "ln (2 * real (green_N q cparam) * sqrt (real q)) =
    ln 4 + real (cparam div 2) * ln (real q) + ln (real q) / 2"
    using \<open>0 < real q\<close> \<open>0 < sqrt (real q)\<close>
    by (simp add: green_N_def ln_mult ln_realpow ln_sqrt algebra_simps)
  moreover have "real (cparam div 2) = real cparam / 2"
  proof -
    have "cparam = cparam div 2 + cparam div 2"
      using even_two_times_div_two[OF \<open>even cparam\<close>] by (simp add: mult_2)
    then show ?thesis by simp
  qed
  ultimately have "ln (2 * real (green_N q cparam) * sqrt (real q)) \<le>
    2 * ln (real q) + real cparam / 2 * ln (real q) + ln (real q) / 2"
    using green_archimedean_log_four[OF \<open>2 \<le> q\<close>] by simp
  also have "... = (real cparam + 5) / 2 * ln (real q)"
    by (simp add: algebra_simps)
  finally show ?thesis .
qed

lemma green_archimedean_paper_first_log:
  fixes q cparam :: nat
  assumes "even cparam" and "2 \<le> cparam"
    and large: "2 * cparam \<le> q ^ (cparam div 2)"
  shows "ln (2 * real (green_N q cparam * green_N q cparam *
      green_J q cparam)) \<le> 4 * ln (real (green_X q cparam))"
proof -
  let ?t = "q ^ (cparam div 2)"
  let ?X = "green_X q cparam"
  let ?N = "green_N q cparam"
  let ?J = "green_J q cparam"
  have "?X = ?t * ?t"
    by (rule green_even_exponent_square[OF \<open>even cparam\<close>])
  have Xge: "16 \<le> real ?X"
    using green_paper_X_lower_bound[OF assms] by simp
  have Nsquare: "real (?N * ?N) = 4 * real ?X"
    by (simp add: green_N_def \<open>?X = ?t * ?t\<close> algebra_simps)
  have "real ?J \<le> real ?X"
    by (simp add: green_J_def)
  have Xsq: "8 \<le> (real ?X)\<^sup>2"
    using power_mono[OF Xge, of 2] by simp
  have "2 * real (?N * ?N * ?J) = 8 * real ?X * real ?J"
    using Nsquare by (simp add: algebra_simps)
  also have "... \<le> 8 * (real ?X)\<^sup>2"
    using mult_left_mono[OF \<open>real ?J \<le> real ?X\<close>, of "real ?X"]
    by (simp add: power2_eq_square)
  also have "... \<le> (real ?X)^4"
    using mult_right_mono[OF Xsq, of "(real ?X)\<^sup>2"] by (simp add: power_add)
  finally have cap: "2 * real (?N * ?N * ?J) \<le> (real ?X)^4" .
  have pos: "0 < (2 * real (?N * ?N * ?J))"
  proof -
    have "0 < ?t" using large \<open>2 \<le> cparam\<close> by linarith
    then show ?thesis using green_paper_J_positive[OF assms] by (simp add: green_N_def)
  qed
  have "ln (2 * real (?N * ?N * ?J)) \<le> ln ((real ?X)^4)"
    by (rule ln_mono) (use pos cap in simp_all)
  also have "... = 4 * ln (real ?X)"
    by (simp add: ln_realpow)
  finally show ?thesis .
qed

lemma (in green_quadratic_character) green_paper_gram_archimedean_parameter:
  assumes even: "even cparam" and cge: "2 \<le> cparam"
    and large: "2 * cparam \<le> q ^ (cparam div 2)"
    and "distinct idxs"
      "set idxs = green_lattice_grid d (green_N q cparam) \<times> {..<green_J q cparam}"
  shows "ln (real_of_int (green_row_gram_determinant d
      (green_lattice_grid d (green_N q cparam))
      (green_J q cparam) (green_X q cparam) (green_J q cparam)))
    \<le> (1 / 2 + 11 / cparam) *
      (real (green_X q cparam)) ^ 2 * real (green_J q cparam) *
      ln (real (green_X q cparam))"
proof -
  let ?X = "green_X q cparam"
  let ?J = "green_J q cparam"
  let ?N = "green_N q cparam"
  let ?x = "real ?X"
  let ?j = "real ?J"
  let ?c = "real cparam"
  let ?L = "ln (real q)"
  let ?M = "?x * ?j"
  let ?A = "2 * real (?N * ?N * ?J)"
  let ?B = "2 * real ?N * sqrt (real q)"
  let ?K = "4 * ?c + 2 * ?j * ?c + (?x + ?j) * (?c + 5) / 2"
  let ?D = "real_of_int (green_row_gram_determinant d
      (green_lattice_grid d ?N) ?J ?X ?J)"
  have "2 \<le> q" using char.n by linarith
  then have "0 \<le> ?L" by simp
  have lnX: "ln ?x = ?c * ?L"
    using \<open>2 \<le> q\<close> by (simp add: green_X_def ln_realpow)
  have "0 \<le> ?M" by simp
  have first: "ln ?A \<le> 4 * ?c * ?L"
    using green_archimedean_paper_first_log[OF even cge large]
    by (simp add: lnX)
  have box: "ln ?B \<le> (?c + 5) / 2 * ?L"
    by (rule green_archimedean_log_box[OF \<open>2 \<le> q\<close> even])
  have t1: "?M * ln ?A \<le> ?M * (4 * ?c * ?L)"
    by (rule mult_left_mono[OF first \<open>0 \<le> ?M\<close>])
  have t3: "?M * (?x + ?j) * ln ?B \<le> ?M * (?x + ?j) * ((?c + 5) / 2 * ?L)"
    by (rule mult_left_mono[OF box]) simp
  have middle: "2 * ?j * ?M * ln ?x = ?M * (2 * ?j * ?c * ?L)"
    by (simp add: lnX algebra_simps)
  have logdet:
    "ln ?D \<le> ?M * ln ?A + 2 * ?j * ?M * ln ?x + ?M * (?x + ?j) * ln ?B"
    using green_paper_gram_archimedean_log[OF assms] by simp
  have Hcap: "?M * ln ?A + 2 * ?j * ?M * ln ?x + ?M * (?x + ?j) * ln ?B \<le>
    ?M * ?K * ?L"
    using t1 t3 middle by (auto simp: field_simps)
  have square: "?X = (q ^ (cparam div 2)) * (q ^ (cparam div 2))"
    by (rule green_even_exponent_square[OF even])
  have "q ^ (cparam div 2) \<le> ?X"
    using square by simp
  with large have "?c \<le> ?x" by linarith
  have jcap_nat: "cparam * ?J \<le> ?X" by (simp add: green_J_def)
  have "?c * ?j \<le> ?x"
    using of_nat_mono[OF jcap_nat] by simp
  have coeff: "?K \<le> ?x * (?c + 22) / 2"
    by (rule green_archimedean_parameter_coefficient)
      (use cge \<open>?c \<le> ?x\<close> \<open>?c * ?j \<le> ?x\<close> in simp_all)
  have scaled: "?M * ?K * ?L \<le> ?M * (?x * (?c + 22) / 2) * ?L"
  proof -
    have "?M * ?K \<le> ?M * (?x * (?c + 22) / 2)"
      by (rule mult_left_mono[OF coeff \<open>0 \<le> ?M\<close>])
    then show ?thesis by (rule mult_right_mono[OF _ \<open>0 \<le> ?L\<close>])
  qed
  have "?c \<noteq> 0" using cge by simp
  then have "(1 / 2 + 11 / ?c) * ?c = (?c + 22) / 2"
    by (simp add: field_simps)
  with \<open>?c \<noteq> 0\<close> have "?M * (?x * (?c + 22) / 2) * ?L = (1 / 2 + 11 / ?c) * ?x\<^sup>2 * ?j * ln ?x"
    by (simp add: lnX power2_eq_square algebra_simps)
  with logdet Hcap scaled show ?thesis
    by linarith
qed

end
