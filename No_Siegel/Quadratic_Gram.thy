theory Quadratic_Gram
  imports Paper_Parameters
begin

text \<open>The coefficient pairing below is Green's quadratic trace pairing
  (Sections 2 and 4). It is positive for either sign of the discriminant.\<close>

definition green_quadratic_integer :: "int \<Rightarrow> complex \<Rightarrow> bool" where
  "green_quadratic_integer d z \<longleftrightarrow>
    (\<exists>a b::int. z = of_int a + of_int b * cpx_sqrt d)"

definition green_quad_embed :: "int \<Rightarrow> int \<times> int \<Rightarrow> complex" where
  "green_quad_embed d p = of_int (fst p) + of_int (snd p) * cpx_sqrt d"

lemma green_quadratic_integer_embed:
  "green_quadratic_integer d (green_quad_embed d p)"
  by (cases p) (auto simp: green_quad_embed_def green_quadratic_integer_def)

lemma green_quadratic_integerE:
  assumes "green_quadratic_integer d z"
  obtains a b where "z = green_quad_embed d (a,b)"
  using assms by (auto simp: green_quad_embed_def green_quadratic_integer_def)

lemma green_quad_embed_inj:
  assumes "cpx_sqrt d \<notin> Rats"
  shows "inj (green_quad_embed d)"
proof (rule injI)
  fix p q
  assume eq: "green_quad_embed d p = green_quad_embed d q"
  have "cpx_sqrt d * (of_int (snd p) - of_int (snd q)) = of_int (fst q) - of_int (fst p)"
    using eq by (simp add: green_quad_embed_def algebra_simps)
  then have "(of_int (snd p) - of_int (snd q) :: complex) = 0"
    by (rule irrational_mult_rational_eq_imp_zero[OF _ assms]) simp_all
  with eq show "p = q" by (cases p; cases q) (simp add: green_quad_embed_def)
qed

definition green_quad_coeff :: "int \<Rightarrow> complex \<Rightarrow> int \<times> int" where
  "green_quad_coeff d z = (SOME p. green_quad_embed d p = z)"

lemma green_quad_coeff_embed:
  assumes "cpx_sqrt d \<notin> Rats"
  shows "green_quad_coeff d (green_quad_embed d p) = p"
  unfolding green_quad_coeff_def
  by (rule some_equality) (auto dest: injD[OF green_quad_embed_inj[OF assms]])

lemma green_quad_embed_coeff:
  assumes "green_quadratic_integer d z"
  shows "green_quad_embed d (green_quad_coeff d z) = z"
  unfolding green_quad_coeff_def
  by (rule someI_ex) (use assms in \<open>auto simp: green_quadratic_integer_def green_quad_embed_def\<close>)

definition green_quad_coeff_pair ::
  "int \<Rightarrow> int \<times> int \<Rightarrow> int \<times> int \<Rightarrow> int" where
  "green_quad_coeff_pair d p q = 2 * (fst p * fst q + \<bar>d\<bar> * snd p * snd q)"

definition green_quad_trace_pair :: "int \<Rightarrow> complex \<Rightarrow> complex \<Rightarrow> int" where
  "green_quad_trace_pair d z w =
    green_quad_coeff_pair d (green_quad_coeff d z) (green_quad_coeff d w)"

lemma green_quad_trace_pair_embed:
  fixes p q :: "int \<times> int"
  assumes "cpx_sqrt d \<notin> Rats"
  shows "green_quad_trace_pair d (green_quad_embed d p) (green_quad_embed d q) =
    2 * (fst p * fst q + \<bar>d\<bar> * snd p * snd q)"
  by (simp add: green_quad_trace_pair_def green_quad_coeff_pair_def
    green_quad_coeff_embed[OF assms])

lemma green_quad_trace_pair_sym:
  "green_quad_trace_pair d z w = green_quad_trace_pair d w z"
  by (simp add: green_quad_trace_pair_def green_quad_coeff_pair_def ac_simps)

definition green_quad_galois :: "int \<Rightarrow> complex \<Rightarrow> complex" where
  "green_quad_galois d z =
    green_quad_embed d
      (fst (green_quad_coeff d z), - snd (green_quad_coeff d z))"

definition green_quad_field_trace :: "int \<Rightarrow> complex \<Rightarrow> complex" where
  "green_quad_field_trace d z = z + green_quad_galois d z"

lemma green_quad_field_trace_embed:
  assumes "cpx_sqrt d \<notin> Rats"
  shows "green_quad_field_trace d (green_quad_embed d (a,b)) = of_int (2*a)"
proof -
  have coeff: "green_quad_coeff d (green_quad_embed d (a,b)) = (a,b)"
    by (rule green_quad_coeff_embed[OF assms])
  show ?thesis
    unfolding green_quad_field_trace_def green_quad_galois_def
    by (simp only: coeff fst_conv snd_conv;
      simp add: green_quad_embed_def algebra_simps)
qed

lemma green_quad_embed_mult:
  "green_quad_embed d (a,b) * green_quad_embed d (c,e) =
    green_quad_embed d (a * c + d * b * e, a * e + b * c)"
  using square_sqrt[of d]
  by (simp add: green_quad_embed_def algebra_simps power2_eq_square)

lemma cnj_cpx_sqrt:
  "cnj (cpx_sqrt d) = (if d < 0 then - cpx_sqrt d else cpx_sqrt d)"
  by (simp add: cpx_sqrt_def)

lemma green_quad_trace_pair_as_field_trace:
  assumes "cpx_sqrt d \<notin> Rats"
  shows "of_int (green_quad_trace_pair d
      (green_quad_embed d (a,b)) (green_quad_embed d (c,e))) =
    green_quad_field_trace d
      (green_quad_embed d (a,b) * cnj (green_quad_embed d (c,e)))"
proof (cases "d < 0")
  case True
  have conjugate: "cnj (green_quad_embed d (c,e)) = green_quad_embed d (c,-e)"
    using True by (simp add: green_quad_embed_def cnj_cpx_sqrt algebra_simps)
  show ?thesis
    using True assms
    by (simp add: conjugate green_quad_embed_mult
      green_quad_field_trace_embed green_quad_trace_pair_embed)
next
  case False
  have conjugate: "cnj (green_quad_embed d (c,e)) = green_quad_embed d (c,e)"
    using False by (simp add: green_quad_embed_def cnj_cpx_sqrt)
  show ?thesis
    using False assms
    by (simp add: conjugate green_quad_embed_mult
      green_quad_field_trace_embed green_quad_trace_pair_embed)
qed

lemma green_quad_trace_pair_self_pos:
  assumes "d \<noteq> 0"
    and irrational: "cpx_sqrt d \<notin> Rats"
    and nz: "green_quad_embed d (a,b) \<noteq> 0"
  shows "0 < green_quad_trace_pair d
    (green_quad_embed d (a,b)) (green_quad_embed d (a,b))"
proof -
  have pair_nz: "a \<noteq> 0 \<or> b \<noteq> 0"
    using nz by (auto simp: green_quad_embed_def)
  have "0 < \<bar>d\<bar>" using \<open>d \<noteq> 0\<close> by simp
  have nonneg: "0 \<le> \<bar>d\<bar> * b^2" by simp
  have "0 < a^2 + \<bar>d\<bar> * b^2"
  proof (cases "a = 0")
    case True
    then have "b \<noteq> 0" using pair_nz by simp
    then have "0 < b^2" by simp
    then show ?thesis using True \<open>0 < \<bar>d\<bar>\<close> by simp
  next
    case False
    then have "0 < a^2" by simp
    with nonneg show ?thesis by linarith
  qed
  then show ?thesis
    by (simp add: green_quad_trace_pair_embed[OF irrational]
      power2_eq_square algebra_simps)

qed

lemma green_quadratic_integer_of_int [simp]:
  "green_quadratic_integer d (of_int a)"
  unfolding green_quadratic_integer_def
  by (rule exI[where x=a], rule exI[where x=0], simp)

lemma green_quadratic_integer_of_nat [simp]:
  "green_quadratic_integer d (of_nat n)"
  using green_quadratic_integer_of_int[of d "int n"] by simp

lemma green_quadratic_integer_sqrt [simp]:
  "green_quadratic_integer d (cpx_sqrt d)"
  unfolding green_quadratic_integer_def
  by (rule exI[where x=0], rule exI[where x=1], simp)

lemma green_quadratic_integer_zero_one [simp]:
  "green_quadratic_integer d 0" "green_quadratic_integer d 1"
  using green_quadratic_integer_of_int[of d 0] green_quadratic_integer_of_int[of d 1]
  by simp_all

lemma green_quadratic_integer_add:
  assumes "green_quadratic_integer d z" "green_quadratic_integer d w"
  shows "green_quadratic_integer d (z + w)"
proof -
  obtain a b c e where "z = green_quad_embed d (a,b)" "w = green_quad_embed d (c,e)"
    using assms by (meson green_quadratic_integerE)
  then show ?thesis using green_quadratic_integer_embed[of d "(a + c, b + e)"]
    by (simp add: green_quad_embed_def algebra_simps)
qed

lemma green_quadratic_integer_minus:
  assumes "green_quadratic_integer d z"
  shows "green_quadratic_integer d (- z)"
proof -
  obtain a b where "z = green_quad_embed d (a,b)" by (rule green_quadratic_integerE[OF assms])
  then show ?thesis using green_quadratic_integer_embed[of d "(-a, -b)"]
    by (simp add: green_quad_embed_def algebra_simps)
qed

lemma green_quadratic_integer_mult:
  assumes "green_quadratic_integer d z" "green_quadratic_integer d w"
  shows "green_quadratic_integer d (z * w)"
  using assms
  by (elim green_quadratic_integerE)
    (simp add: green_quad_embed_mult green_quadratic_integer_embed)

lemma green_quadratic_integer_power:
  assumes "green_quadratic_integer d z"
  shows "green_quadratic_integer d (z ^ n)"
  by (induction n) (simp_all add: green_quadratic_integer_mult assms)

lemma green_monom_eval:
  "insertion \<alpha> (MPoly_Type.monom (green_monom_index (r,s)) (1::complex)) =
    \<alpha> 0 ^ r * \<alpha> 1 ^ s"
proof -
  have eq: "MPoly_Type.monom (green_monom_index (r,s)) (1::complex) =
      MPoly_Type.monom (Poly_Mapping.single 0 r) 1 *
      MPoly_Type.monom (Poly_Mapping.single 1 s) 1"
    by (simp add: green_monom_index_def MPoly_Type.mult_monom)
  show ?thesis by (subst eq) (simp only: insertion_mult insertion_single mult_1)
qed

lemma green_specialized_monom:
  "specialize_second a (MPoly_Type.monom (green_monom_index (r,s)) (1::complex)) =
    Polynomial.monom (a ^ s) r"
  using green_monom_eval by (auto simp: poly_specialize_second poly_monom)

lemma higher_pderiv_monom_Suc:
  "(pderiv ^^ Suc j) (Polynomial.monom c r) =
    (pderiv ^^ j) (Polynomial.monom (of_nat r * c) (r - 1))"
  by (simp del: funpow.simps add: funpow_Suc_right pderiv_monom)

lemma green_quadratic_integer_monom_derivative:
  assumes "green_quadratic_integer d c"
    and "green_quadratic_integer d z"
  shows "green_quadratic_integer d
    (poly ((pderiv ^^ j) (Polynomial.monom c r)) z)"
  using assms
  by (induction j arbitrary: c r)
    (simp_all del: funpow.simps(2) add: higher_pderiv_monom_Suc poly_monom
      green_quadratic_integer_mult green_quadratic_integer_power)

definition green_row_value ::
    "nat \<times> nat \<Rightarrow> nat \<Rightarrow> complex \<times> complex \<Rightarrow> complex" where
  "green_row_value k j p =
    green_first_derivative j (MPoly_Type.monom (green_monom_index k) 1) p"

lemma green_row_entry_quadratic_integer:
  assumes z: "green_quadratic_integer d (fst p)"
    and w: "green_quadratic_integer d (snd p)"
  shows "green_quadratic_integer d
    (green_first_derivative j
      (MPoly_Type.monom (green_monom_index (r,s)) 1) p)"
  using w z
  by (auto simp: green_first_derivative_specialize green_specialized_monom intro: green_quadratic_integer_power green_quadratic_integer_monom_derivative)

lemma green_lattice_coordinates_quadratic_integer:
  "green_quadratic_integer d
      (fst (diagonal_point (cpx_sqrt d) (of_nat x, of_nat y)))"
  "green_quadratic_integer d
      (snd (diagonal_point (cpx_sqrt d) (of_nat x, of_nat y)))"
  using green_quadratic_integer_embed[of d "(int x, int y)"]
    green_quadratic_integer_embed[of d "(int x, - int y)"]
  by (simp_all add: diagonal_point_def green_quad_embed_def mult.commute)

lemma green_lattice_row_entry_quadratic_integer:
  "green_quadratic_integer d
    (green_first_derivative j
      (MPoly_Type.monom (green_monom_index (r,s)) 1)
      (diagonal_point (cpx_sqrt d) (of_nat x, of_nat y)))"
  by (rule green_row_entry_quadratic_integer)
    (rule green_lattice_coordinates_quadratic_integer)+

lemma green_lattice_grid_row_quadratic_integer:
  assumes "p \<in> green_lattice_grid d N"
  shows "green_quadratic_integer d (green_row_value k j p)"
proof -
  obtain x y :: nat where eq:
      "p = diagonal_point (cpx_sqrt d) (of_nat x, of_nat y)"
    using assms by (auto simp: diagonal_grid_def natural_grid_def)
  obtain r s where k: "k = (r,s)" by (cases k) auto
  show ?thesis
    unfolding eq k green_row_value_def
    by (rule green_lattice_row_entry_quadratic_integer)
qed

lemma green_gram_sum_square:
  fixes c :: "'k \<Rightarrow> real" and a :: "'k \<Rightarrow> int"
  shows "(\<Sum>k\<in>K. \<Sum>l\<in>K. c k * c l * real_of_int (a k * a l)) =
    (\<Sum>k\<in>K. c k * real_of_int (a k))^2"
  by (simp add: power2_eq_square sum_distrib_left sum_distrib_right
    algebra_simps)

definition green_gram_entry ::
  "int \<Rightarrow> 'i set \<Rightarrow> ('k \<Rightarrow> 'i \<Rightarrow> int \<times> int) \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> int" where
  "green_gram_entry d I f k l = (\<Sum>i\<in>I. green_quad_coeff_pair d (f k i) (f l i))"

lemma green_gram_entry_sym:
  "green_gram_entry d I f k l = green_gram_entry d I f l k"
  by (simp add: green_gram_entry_def green_quad_coeff_pair_def ac_simps)

lemma green_gram_entry_trace:
  assumes "cpx_sqrt d \<notin> Rats"
  shows "green_gram_entry d I f k l =
    (\<Sum>i\<in>I. green_quad_trace_pair d
      (green_quad_embed d (f k i)) (green_quad_embed d (f l i)))"
  by (simp add: green_gram_entry_def green_quad_trace_pair_def green_quad_coeff_embed[OF assms])

lemma green_gram_entry_field_trace:
  assumes "cpx_sqrt d \<notin> Rats"
  shows "of_int (green_gram_entry d I f k l) =
    (\<Sum>i\<in>I. green_quad_field_trace d
      (green_quad_embed d (f k i) *
        cnj (green_quad_embed d (f l i))))"
proof -
  have trace: "of_int (green_quad_trace_pair d (green_quad_embed d p) (green_quad_embed d q)) =
      green_quad_field_trace d (green_quad_embed d p * cnj (green_quad_embed d q))" for p q
    by (cases p; cases q) (simp add: green_quad_trace_pair_as_field_trace[OF assms])
  show ?thesis by (simp add: green_gram_entry_trace[OF assms] trace)
qed

lemma green_gram_point_square:
  fixes c :: "'k \<Rightarrow> real" and f :: "'k \<Rightarrow> int \<times> int"
  shows "(\<Sum>k\<in>K. \<Sum>l\<in>K. c k * c l *
      real_of_int (2 * (fst (f k) * fst (f l) +
        \<bar>d\<bar> * snd (f k) * snd (f l)))) =
    2 * ((\<Sum>k\<in>K. c k * real_of_int (fst (f k)))^2 +
      real_of_int \<bar>d\<bar> *
        (\<Sum>k\<in>K. c k * real_of_int (snd (f k)))^2)"
  by (simp add: green_gram_sum_square[symmetric]
    sum.distrib sum_distrib_left sum_distrib_right algebra_simps)

definition green_gram_form ::
  "int \<Rightarrow> 'i set \<Rightarrow> ('k \<Rightarrow> 'i \<Rightarrow> int \<times> int) \<Rightarrow> 'k set \<Rightarrow> ('k \<Rightarrow> real) \<Rightarrow> real" where
  "green_gram_form d I f K c =
    (\<Sum>k\<in>K. \<Sum>l\<in>K. c k * c l * real_of_int (green_gram_entry d I f k l))"

lemma green_gram_form_squares:
  assumes "finite I" and "finite K"
  shows "green_gram_form d I f K c =
    (\<Sum>i\<in>I. 2 * (
      (\<Sum>k\<in>K. c k * real_of_int (fst (f k i)))^2 +
      real_of_int \<bar>d\<bar> *
      (\<Sum>k\<in>K. c k * real_of_int (snd (f k i)))^2))"
proof -
  let ?h = "\<lambda>k l i. c k * c l *
    real_of_int (2 * (fst (f k i) * fst (f l i) +
      \<bar>d\<bar> * snd (f k i) * snd (f l i)))"
  have "green_gram_form d I f K c = (\<Sum>k\<in>K. \<Sum>l\<in>K. \<Sum>i\<in>I. ?h k l i)"
    by (simp only: green_gram_form_def green_gram_entry_def
      green_quad_coeff_pair_def
      of_int_sum sum_distrib_left)
  moreover have "(\<Sum>k\<in>K. \<Sum>l\<in>K. \<Sum>i\<in>I. ?h k l i) = (\<Sum>k\<in>K. \<Sum>i\<in>I. \<Sum>l\<in>K. ?h k l i)"
  proof (rule sum.cong)
    show "K = K" by simp
    fix k assume "k \<in> K"
    show "(\<Sum>l\<in>K. \<Sum>i\<in>I. ?h k l i) = (\<Sum>i\<in>I. \<Sum>l\<in>K. ?h k l i)"
      by (rule sum.swap)
  qed
  moreover have "(\<Sum>k\<in>K. \<Sum>i\<in>I. \<Sum>l\<in>K. ?h k l i) = (\<Sum>i\<in>I. \<Sum>k\<in>K. \<Sum>l\<in>K. ?h k l i)"
    by (rule sum.swap)
  moreover have "(\<Sum>k\<in>K. \<Sum>l\<in>K. ?h k l i) =
    2 * ((\<Sum>k\<in>K. c k * real_of_int (fst (f k i)))^2 +
      real_of_int \<bar>d\<bar> *
      (\<Sum>k\<in>K. c k * real_of_int (snd (f k i)))^2)" for i
    by (rule green_gram_point_square)
  ultimately show ?thesis
    by simp
qed

lemma green_gram_linear_eval:
  fixes c :: "'k \<Rightarrow> real" and f :: "'k \<Rightarrow> int \<times> int"
  shows "(\<Sum>k\<in>K. of_real (c k) * green_quad_embed d (f k)) =
    of_real (\<Sum>k\<in>K. c k * real_of_int (fst (f k))) +
    of_real (\<Sum>k\<in>K. c k * real_of_int (snd (f k))) * cpx_sqrt d"
  by (simp add: green_quad_embed_def sum.distrib sum_distrib_left algebra_simps)

lemma green_gram_form_positive:
  assumes "finite I" and "finite K"
    and "d \<noteq> 0"
    and independent: "\<And>c::'k \<Rightarrow> real.
      (\<And>i. i \<in> I \<Longrightarrow>
        (\<Sum>k\<in>K. of_real (c k) * green_quad_embed d (f k i)) = 0)
      \<Longrightarrow> (\<forall>k\<in>K. c k = 0)"
    and nonzero: "\<exists>k\<in>K. c k \<noteq> 0"
  shows "0 < green_gram_form d I f K c"
proof -
  let ?A = "\<lambda>i. \<Sum>k\<in>K. c k * real_of_int (fst (f k i))"
  let ?B = "\<lambda>i. \<Sum>k\<in>K. c k * real_of_int (snd (f k i))"
  let ?term = "\<lambda>i. 2 * (?A i^2 + real_of_int \<bar>d\<bar> * ?B i^2)"
  have "\<exists>i\<in>I. ?A i \<noteq> 0 \<or> ?B i \<noteq> 0"
  proof (rule ccontr)
    assume "\<not> (\<exists>i\<in>I. ?A i \<noteq> 0 \<or> ?B i \<noteq> 0)"
    then have zero: "?A i = 0" "?B i = 0" if "i \<in> I" for i
      using that by auto
    have "(\<Sum>k\<in>K. of_real (c k) * green_quad_embed d (f k i)) = 0"
      if "i \<in> I" for i
      using green_gram_linear_eval[where c=c and K=K and d=d
        and f="\<lambda>k. f k i"] zero[OF that]
      by simp
    then have "\<forall>k\<in>K. c k = 0" by (rule independent)
    with nonzero show False by blast
  qed
  then obtain i where "i \<in> I" and nz: "?A i \<noteq> 0 \<or> ?B i \<noteq> 0"
    by blast
  have term_nonneg: "0 \<le> ?term j" for j by simp
  have "0 < ?term i"
  proof (cases "?A i = 0")
    case True
    with nz have "?B i \<noteq> 0" by simp
    then show ?thesis using True \<open>d \<noteq> 0\<close> by simp
  next
    case False
    then have "0 < ?A i^2" by simp
    moreover have "0 \<le> real_of_int \<bar>d\<bar> * ?B i^2" by simp
    ultimately have "0 < ?A i^2 + real_of_int \<bar>d\<bar> * ?B i^2"
      by linarith
    then show ?thesis by simp
  qed
  have "0 < (\<Sum>j\<in>I. ?term j)"
  proof (rule sum_pos2)
    show "finite I" by fact
    show "i \<in> I" by fact
    show "0 < ?term i" by fact
    fix j assume "j \<in> I"
    show "0 \<le> ?term j" by (rule term_nonneg)
  qed
  then show ?thesis by (simp add: green_gram_form_squares[OF \<open>finite I\<close> \<open>finite K\<close>])
qed

definition green_row_gram_coeff ::
  "int \<Rightarrow> nat \<times> nat \<Rightarrow> (complex \<times> complex) \<times> nat \<Rightarrow> int \<times> int" where
  "green_row_gram_coeff d k ij =
    green_quad_coeff d (green_row_value k (snd ij) (fst ij))"

definition green_row_gram_form ::
  "int \<Rightarrow> (complex \<times> complex) set \<Rightarrow>
    nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow>
    (nat \<times> nat \<Rightarrow> real) \<Rightarrow> real" where
  "green_row_gram_form d P J R S c =
    green_gram_form d (P \<times> {..<J}) (green_row_gram_coeff d)
      (green_row_indices R S) c"

lemma green_row_gram_form_positive:
  assumes "finite P" and "d \<noteq> 0"
    and entries: "\<And>p j k. p \<in> P \<Longrightarrow> j < J \<Longrightarrow>
      k \<in> green_row_indices R S \<Longrightarrow>
      green_quadratic_integer d (green_row_value k j p)"
    and independent: "\<And>e::nat \<times> nat \<Rightarrow> complex.
      green_row_relation P J R S e \<Longrightarrow>
      (\<forall>k\<in>green_row_indices R S. e k = 0)"
    and nonzero: "\<exists>k\<in>green_row_indices R S. c k \<noteq> 0"
  shows "0 < green_row_gram_form d P J R S c"
proof -
  let ?K = "green_row_indices R S"
  let ?I = "P \<times> {..<J}"
  have "finite ?I" using \<open>finite P\<close> by simp
  have "finite ?K" by simp
  have independent_real: "\<forall>k\<in>?K. e k = 0" if zero: "\<And>ij. ij \<in> ?I \<Longrightarrow>
      (\<Sum>k\<in>?K. of_real (e k) *
        green_quad_embed d (green_row_gram_coeff d k ij)) = 0"
    for e :: "nat \<times> nat \<Rightarrow> real"
  proof -
    have relation: "green_row_relation P J R S (\<lambda>k. of_real (e k))"
      unfolding green_row_relation_def
    proof (intro ballI allI impI)
      fix p j
      assume "p \<in> P" and "j < J"
      have coeff: "green_quad_embed d (green_row_gram_coeff d k (p,j)) =
        green_row_value k j p" if "k \<in> ?K" for k
        using green_quad_embed_coeff[OF entries[OF \<open>p \<in> P\<close> \<open>j < J\<close> that]]
        by (simp add: green_row_gram_coeff_def)
      have "(\<Sum>k\<in>?K. of_real (e k) *
        green_quad_embed d (green_row_gram_coeff d k (p,j))) = 0"
        by (rule zero) (use \<open>p \<in> P\<close> \<open>j < J\<close> in auto)
      moreover have "(\<Sum>k\<in>?K. of_real (e k) *
        green_first_derivative j
          (MPoly_Type.monom (green_monom_index k) 1) p) =
        (\<Sum>k\<in>?K. of_real (e k) *
          green_quad_embed d (green_row_gram_coeff d k (p,j)))"
        using coeff by (simp add: green_row_value_def)
      ultimately show "(\<Sum>k\<in>?K. of_real (e k) *
        green_first_derivative j
          (MPoly_Type.monom (green_monom_index k) 1) p) = 0"
        by simp
    qed
    show ?thesis using independent relation by auto
  qed
  show ?thesis
    unfolding green_row_gram_form_def
    by (rule green_gram_form_positive[OF \<open>finite ?I\<close> \<open>finite ?K\<close> \<open>d \<noteq> 0\<close> independent_real nonzero])
qed

context green_quadratic_character
begin

lemma green_paper_gram_form_positive:
  assumes "even cparam" and "2 \<le> cparam"
    and large: "2 * cparam \<le> q ^ (cparam div 2)"
    and nonzero: "\<exists>k\<in>green_row_indices
      (green_X q cparam) (green_J q cparam). c k \<noteq> 0"
  shows "0 < green_row_gram_form d
    (green_lattice_grid d (green_N q cparam))
    (green_J q cparam) (green_X q cparam) (green_J q cparam) c"
proof -
  have finiteP: "finite (green_lattice_grid d (green_N q cparam))"
    by (simp add: diagonal_grid_def natural_grid_finite)
  have "d \<noteq> 0" using char.n discriminant_abs by auto
  have entries: "green_quadratic_integer d (green_row_value k j p)"
    if "p \<in> green_lattice_grid d (green_N q cparam)"
      for p j k
    by (rule green_lattice_grid_row_quadratic_integer[OF that])
  have independent: "\<forall>k\<in>green_row_indices
      (green_X q cparam) (green_J q cparam). e k = 0"
    if "green_row_relation
      (green_lattice_grid d (green_N q cparam))
      (green_J q cparam) (green_X q cparam) (green_J q cparam) e"
    for e :: "nat \<times> nat \<Rightarrow> complex"
    using green_paper_rows_independent[OF \<open>even cparam\<close> \<open>2 \<le> cparam\<close> large that] by blast
  show ?thesis
    by (rule green_row_gram_form_positive[OF finiteP \<open>d \<noteq> 0\<close> _ _ nonzero])
      (use entries independent in auto)
qed

end

end
