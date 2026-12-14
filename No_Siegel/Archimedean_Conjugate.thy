theory Archimedean_Conjugate
  imports Gram_Hadamard
begin

text \<open>Green, Section 4: elementary bounds for the lattice coordinates
  and derivative entries used in the archimedean determinant estimate.\<close>

lemma green_diagonal_coordinate_norm_bound:
  fixes a :: complex
  assumes "x < N" and "y < N"
  shows "norm (fst (diagonal_point a (of_nat x, of_nat y))) \<le>
    real N * (1 + norm a)"
    and "norm (snd (diagonal_point a (of_nat x, of_nat y))) \<le>
      real N * (1 + norm a)"
proof -
  have "real x \<le> real N" using \<open>x < N\<close> by simp
  have "real y \<le> real N" using \<open>y < N\<close> by simp
  have bound: "real x + norm a * real y \<le> real N * (1 + norm a)"
    using add_mono[OF \<open>real x \<le> real N\<close> mult_left_mono[OF \<open>real y \<le> real N\<close> norm_ge_zero]]
    by (simp add: algebra_simps)
  have "norm (of_nat x + a * of_nat y) \<le> real x + norm a * real y"
    using norm_triangle_ineq[of "of_nat x" "a * of_nat y"]
    by (simp add: norm_mult)
  then show "norm (fst (diagonal_point a (of_nat x, of_nat y))) \<le>
    real N * (1 + norm a)"
    using bound by (simp add: diagonal_point_def)
  have "norm (of_nat x - a * of_nat y) \<le> real x + norm a * real y"
    using norm_triangle_ineq4[of "of_nat x" "a * of_nat y"]
    by (simp add: norm_mult)
  then show "norm (snd (diagonal_point a (of_nat x, of_nat y))) \<le>
    real N * (1 + norm a)"
    using bound by (simp add: diagonal_point_def)
qed

lemma (in green_quadratic_character) green_paper_coordinate_norm_bound:
  assumes "x < N" and "y < N"
  shows "norm (fst (diagonal_point (cpx_sqrt d) (of_nat x, of_nat y))) \<le>
    2 * real N * sqrt (real q)"
    and "norm (snd (diagonal_point (cpx_sqrt d) (of_nat x, of_nat y))) \<le>
      2 * real N * sqrt (real q)"
proof -
  have "1 \<le> sqrt (real q)"
    using char.n by simp
  then have "real N * 1 \<le> real N * sqrt (real q)"
    by (rule mult_left_mono) simp
  then have ne: "real N * (1 + norm (cpx_sqrt d)) \<le> 2 * real N * sqrt (real q)"
    using lattice_slope_norm by (simp add: algebra_simps; linarith)
  then show "norm (fst (diagonal_point (cpx_sqrt d) (of_nat x, of_nat y))) \<le>
    2 * real N * sqrt (real q)"
    using green_diagonal_coordinate_norm_bound(1)[OF assms, of "cpx_sqrt d"] by linarith
  show "norm (snd (diagonal_point (cpx_sqrt d) (of_nat x, of_nat y))) \<le>
    2 * real N * sqrt (real q)"
    using green_diagonal_coordinate_norm_bound(2)[OF assms, of "cpx_sqrt d"]
      ne by linarith
qed

fun green_falling_factorial :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "green_falling_factorial r 0 = 1"
| "green_falling_factorial r (Suc j) =
    r * green_falling_factorial (r - 1) j"

lemma green_complex_higher_pderiv_monom:
  fixes c :: complex
  assumes "j \<le> r"
  shows "(pderiv ^^ j) (Polynomial.monom c r) =
    Polynomial.monom (of_nat (green_falling_factorial r j) * c) (r-j)"
  using assms
  by (induction j arbitrary: r c)
    (simp_all del: funpow.simps(2) add: higher_pderiv_monom_Suc mult_ac)

lemma green_complex_higher_pderiv_monom_zero:
  fixes c :: complex
  assumes "r < j"
  shows "(pderiv ^^ j) (Polynomial.monom c r) = 0"
  by (rule poly_eqI) (use assms in \<open>auto simp: coeff_higher_pderiv\<close>)

lemma green_row_value_monom_formula:
  assumes "j \<le> r"
  shows "green_row_value (r,s) j p =
    of_nat (green_falling_factorial r j) * fst p ^ (r-j) * snd p ^ s"
  using green_complex_higher_pderiv_monom[OF assms, of "snd p ^ s"]
  by (simp add: green_row_value_def green_first_derivative_specialize
    green_specialized_monom poly_monom mult_ac)

lemma green_row_value_monom_zero:
  assumes "r < j"
  shows "green_row_value (r,s) j p = 0"
  using green_complex_higher_pderiv_monom_zero[OF assms, of "snd p ^ s"]
  by (simp add: green_row_value_def green_first_derivative_specialize
    green_specialized_monom)

lemma green_quad_coeff_pair_as_two_norms:
  fixes a b d :: int
  shows "real_of_int (green_quad_coeff_pair d (a,b) (a,b)) =
    norm (green_quad_embed d (a,b)) ^ 2 +
    norm (green_quad_embed d (a, - b)) ^ 2" (is "_ = ?rhs")
proof -
  have parallelogram:
    "norm (z+w) ^ 2 + norm (z-w) ^ 2 =
      2 * (norm z ^ 2 + norm w ^ 2)" for z w :: complex
    by (simp add: power2_norm_eq_inner algebra_simps)
  have "norm (cpx_sqrt d) ^ 2 = real_of_int \<bar>d\<bar>"
    using norm_cpx_sqrt[of d] by simp
  then have "?rhs =
      2 * (real_of_int a ^ 2 +
        real_of_int \<bar>d\<bar> * real_of_int b ^ 2)"
    using parallelogram[of "of_int a" "of_int b * cpx_sqrt d"]
    by (simp add: green_quad_embed_def norm_mult power_mult_distrib
      algebra_simps)
  then show ?thesis
    by (simp add: green_quad_coeff_pair_def power2_eq_square algebra_simps)
qed

text \<open>Green, Section 4: the derivative coefficient is a falling
  factorial, bounded by the row dimension to the derivative order.\<close>

lemma green_falling_coefficient_bound:
  assumes "j \<le> r" and "r < R"
  shows "green_falling_factorial r j \<le> R ^ j"
  using assms
proof (induction j arbitrary: r)
  case 0
  then show ?case by simp
next
  case (Suc j)
  have "j \<le> r - 1" using Suc.prems by arith
  have smaller: "green_falling_factorial (r-1) j \<le> R ^ j"
    by (rule Suc.IH[OF \<open>j \<le> r - 1\<close>]) (use Suc.prems in simp)
  have "r \<le> R" using Suc.prems by simp
  have "r * green_falling_factorial (r-1) j \<le> R * R ^ j"
    by (rule mult_mono[OF \<open>r \<le> R\<close> smaller]) simp_all
  then show ?case by (simp add: power_Suc mult_ac)
qed

lemma green_row_value_norm_bound:
  fixes B :: real
  assumes "r < R" and "j \<le> J" and B1: "1 \<le> B"
    and z: "norm (fst p) \<le> B" and w: "norm (snd p) \<le> B"
  shows "norm (green_row_value (r,s) j p) \<le> real R ^ J * B ^ (r+s)"
proof (cases "j \<le> r")
  case False
  show ?thesis using False B1 green_row_value_monom_zero by simp
next
  case True
  let ?c = "of_nat (green_falling_factorial r j) :: complex"
  have "1 \<le> real R" using \<open>r < R\<close> by simp
  have B0: "0 \<le> B" using B1 by linarith
  have coeff: "norm ?c \<le> real R ^ j"
    using green_falling_coefficient_bound[OF True \<open>r < R\<close>] by simp
  have zpow: "norm (fst p) ^ (r-j) \<le> B ^ (r-j)"
    by (rule power_mono) (use z in simp_all)
  have wpow: "norm (snd p) ^ s \<le> B ^ s"
    by (rule power_mono) (use w in simp_all)
  have arg: "norm (fst p) ^ (r-j) * norm (snd p) ^ s \<le> B ^ (r-j+s)"
    by (simp add: B0 mult_mono power_add wpow zpow)
  have Rpow: "real R ^ j \<le> real R ^ J"
    by (rule power_increasing[OF \<open>j \<le> J\<close> \<open>1 \<le> real R\<close>])
  have Bpow: "B ^ (r-j+s) \<le> B ^ (r+s)"
    by (rule power_increasing) (use True B1 in simp_all)
  have "norm (green_row_value (r,s) j p) =
    norm ?c * (norm (fst p) ^ (r-j) * norm (snd p) ^ s)"
    by (simp add: green_row_value_monom_formula[OF True]
      norm_mult norm_power algebra_simps)
  also have "... \<le> real R ^ j * B ^ (r-j+s)"
    by (rule mult_mono[OF coeff arg]) (use B0 in simp_all)
  also have "... \<le> real R ^ J * B ^ (r+s)"
    by (rule mult_mono[OF Rpow Bpow]) (use B0 in simp_all)
  finally show ?thesis .
qed

lemma (in green_quadratic_character) green_paper_box_ge_one:
  assumes "0 < N"
  shows "1 \<le> 2 * real N * sqrt (real q)"
  using assms char.n mult_ge1_I by auto

text \<open>Green, Section 4: the two embeddings of a lattice row are
  bounded by the same coordinate estimate.\<close>

lemma green_quad_galois_embed:
  assumes "cpx_sqrt d \<notin> Rats"
  shows "green_quad_galois d (green_quad_embed d (a,b)) =
    green_quad_embed d (a,-b)"
  by (simp add: green_quad_galois_def green_quad_coeff_embed[OF assms])

lemma green_quad_galois_of_nat:
  assumes "cpx_sqrt d \<notin> Rats"
  shows "green_quad_galois d (of_nat n) = of_nat n"
  using green_quad_galois_embed[OF assms, of "int n" 0]
  by (simp add: green_quad_embed_def)

lemma green_quad_galois_mult:
  assumes irrational: "cpx_sqrt d \<notin> Rats"
    and z: "green_quadratic_integer d z"
    and w: "green_quadratic_integer d w"
  shows "green_quad_galois d (z * w) =
    green_quad_galois d z * green_quad_galois d w"
proof -
  obtain a b :: int where ze: "z = green_quad_embed d (a,b)"
    using z by (auto simp: green_quadratic_integer_def green_quad_embed_def)
  obtain c e :: int where we: "w = green_quad_embed d (c,e)"
    using w by (auto simp: green_quadratic_integer_def green_quad_embed_def)
  show ?thesis
    by (simp add: ze we green_quad_embed_mult
      green_quad_galois_embed[OF irrational] algebra_simps)
qed

lemma green_quad_galois_power:
  assumes irrational: "cpx_sqrt d \<notin> Rats"
    and z: "green_quadratic_integer d z"
  shows "green_quad_galois d (z ^ n) = green_quad_galois d z ^ n"
proof (induction n)
  case 0
  then show ?case
    using green_quad_galois_of_nat[OF irrational, of 1] by simp
next
  case (Suc n)
  have zn: "green_quadratic_integer d (z ^ n)"
    by (rule green_quadratic_integer_power[OF z])
  show ?case
    using green_quad_galois_mult[OF irrational zn z] Suc.IH
    by (simp add: power_Suc mult.commute)
qed

lemma green_quad_galois_diagonal_coordinates:
  assumes "cpx_sqrt d \<notin> Rats"
  shows "green_quad_galois d
      (fst (diagonal_point (cpx_sqrt d) (of_nat x, of_nat y))) =
      snd (diagonal_point (cpx_sqrt d) (of_nat x, of_nat y))"
    and "green_quad_galois d
      (snd (diagonal_point (cpx_sqrt d) (of_nat x, of_nat y))) =
      fst (diagonal_point (cpx_sqrt d) (of_nat x, of_nat y))"
  using green_quad_galois_embed[OF assms, of "int x" "int y"]
    green_quad_galois_embed[OF assms, of "int x" "- int y"]
  by (simp_all add: diagonal_point_def green_quad_embed_def algebra_simps)

lemma green_quad_galois_row_value:
  assumes irrational: "cpx_sqrt d \<notin> Rats"
    and z: "green_quadratic_integer d (fst p)"
    and w: "green_quadratic_integer d (snd p)"
    and swap: "green_quad_galois d (fst p) = snd p"
      "green_quad_galois d (snd p) = fst p"
  shows "green_quad_galois d (green_row_value (r,s) j p) =
    green_row_value (r,s) j (snd p, fst p)" (is "_ = ?rhs")
proof (cases "j \<le> r")
  case False
  then have "r < j" by simp
  then have zero1: "green_row_value (r,s) j p = 0"
    by (rule green_row_value_monom_zero)
  have zero2: "?rhs = 0"
    by (rule green_row_value_monom_zero[OF \<open>r < j\<close>])
  show ?thesis
    using green_quad_galois_of_nat[OF irrational, of 0]
    by (simp add: zero1 zero2)
next
  case True
  let ?c = "green_falling_factorial r j"
  have c: "green_quadratic_integer d (of_nat ?c)" by simp
  have zn: "green_quadratic_integer d (fst p ^ (r-j))"
    by (rule green_quadratic_integer_power[OF z])
  have first:
    "green_quad_galois d (of_nat ?c * fst p ^ (r-j)) = of_nat ?c * snd p ^ (r-j)"
    by (simp add: assms green_quad_galois_mult green_quad_galois_of_nat green_quad_galois_power zn)
  have product: "green_quadratic_integer d (of_nat ?c * fst p ^ (r-j))"
    by (rule green_quadratic_integer_mult[OF c zn])
  have "green_quad_galois d ((of_nat ?c * fst p ^ (r-j)) * snd p ^ s) =
      (of_nat ?c * snd p ^ (r-j)) * fst p ^ s"
    using green_quad_galois_mult[OF irrational product green_quadratic_integer_power[OF w]]
      green_quad_galois_power[OF irrational w, of s] first swap
    by simp
  then show ?thesis
    by (simp add: green_row_value_monom_formula[OF True] algebra_simps)
qed

lemma green_quad_coeff_pair_self_bound:
  assumes irrational: "cpx_sqrt d \<notin> Rats"
    and integral: "green_quadratic_integer d z"
    and "norm z \<le> M"
    and gbound: "norm (green_quad_galois d z) \<le> M"
  shows "real_of_int
    (green_quad_coeff_pair d (green_quad_coeff d z)
      (green_quad_coeff d z)) \<le> 2 * M ^ 2"
proof -
  obtain a b where ab: "green_quad_coeff d z = (a,b)"
    by (cases "green_quad_coeff d z") auto
  have eq: "z = green_quad_embed d (a,b)"
    using green_quad_embed_coeff[OF integral] by (simp add: ab)
  have geq: "green_quad_galois d z = green_quad_embed d (a,-b)"
    using green_quad_galois_embed[OF irrational, of a b] by (simp add: eq)
  have "norm z ^ 2 \<le> M ^ 2"
    by (rule power_mono) (use \<open>norm z \<le> M\<close> in simp_all)
  moreover have "norm (green_quad_galois d z) ^ 2 \<le> M ^ 2"
    by (rule power_mono) (use gbound in simp_all)
  moreover have "real_of_int
      (green_quad_coeff_pair d (green_quad_coeff d z)
        (green_quad_coeff d z)) =
      norm z ^ 2 + norm (green_quad_galois d z) ^ 2"
    using ab eq geq green_quad_coeff_pair_as_two_norms by auto
  ultimately show ?thesis by linarith
qed

lemma green_row_coeff_pair_bound:
  assumes irrational: "cpx_sqrt d \<notin> Rats"
    and z: "green_quadratic_integer d (fst p)"
    and w: "green_quadratic_integer d (snd p)"
    and swap: "green_quad_galois d (fst p) = snd p"
      "green_quad_galois d (snd p) = fst p"
    and bounds: "r < R" "j \<le> J" "1 \<le> B"
    and zb: "norm (fst p) \<le> B" and wb: "norm (snd p) \<le> B"
  shows "real_of_int
    (green_quad_coeff_pair d
      (green_quad_coeff d (green_row_value (r,s) j p))
      (green_quad_coeff d (green_row_value (r,s) j p))) \<le>
    2 * (real R ^ J * B ^ (r+s)) ^ 2"
proof -
  have integral: "green_quadratic_integer d (green_row_value (r,s) j p)"
    unfolding green_row_value_def
    by (rule green_row_entry_quadratic_integer[OF z w])
  have first: "norm (green_row_value (r,s) j p) \<le> real R ^ J * B ^ (r+s)"
    by (rule green_row_value_norm_bound[OF bounds zb wb])
  have second: "norm (green_quad_galois d (green_row_value (r,s) j p)) \<le>
    real R ^ J * B ^ (r+s)"
    using bounds zb wb irrational z w swap green_row_value_norm_bound green_quad_galois_row_value
    by simp
  show ?thesis
    by (rule green_quad_coeff_pair_self_bound[OF irrational integral
      first second])
qed

end
