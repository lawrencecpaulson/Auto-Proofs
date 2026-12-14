theory Inert_Rows
  imports Inert_Frobenius Gram_Determinant
begin

text \<open>Green, Section 5: derivatives of the transformed rows.\<close>

definition green_quad_power_divisible ::
    "nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> complex \<Rightarrow> bool" where
  "green_quad_power_divisible p h d z \<longleftrightarrow>
    (\<exists>w. green_quadratic_integer d w \<and> z = (of_nat p)^h * w)"

lemma green_quad_power_divisible_iff:
  "green_quad_power_divisible p h d z \<longleftrightarrow> green_quad_divisible (p ^ h) d z"
  by (simp add: green_quad_power_divisible_def green_quad_divisible_def)

lemma green_quad_power_divisible_zero [simp]:
  "green_quad_power_divisible p h d 0"
  by (simp add: green_quad_power_divisible_iff)

lemma green_quad_power_divisible_add:
  assumes "green_quad_power_divisible p h d z"
    and "green_quad_power_divisible p h d w"
  shows "green_quad_power_divisible p h d (z+w)"
  using assms by (simp add: green_quad_power_divisible_iff green_quad_divisible_add)

lemma green_quad_power_divisible_mult:
  assumes "green_quad_power_divisible p h d z"
    and "green_quad_power_divisible p k d w"
  shows "green_quad_power_divisible p (h+k) d (z*w)"
proof -
  obtain a where a: "green_quadratic_integer d a" "z = (of_nat p)^h * a"
    using assms by (auto simp: green_quad_power_divisible_def)
  obtain b where b: "green_quadratic_integer d b" "w = (of_nat p)^k * b"
    using assms by (auto simp: green_quad_power_divisible_def)
  show ?thesis
    unfolding green_quad_power_divisible_def
    by (rule exI[of _ "a*b"])
      (use a b in \<open>simp add: green_quadratic_integer_mult power_add algebra_simps\<close>)
qed

lemma green_quad_power_divisible_iff_one:
  "green_quad_power_divisible p 1 d z \<longleftrightarrow> green_quad_divisible p d z"
  by (simp add: green_quad_power_divisible_iff)

lemma green_quad_power_divisible_iff_zero:
  "green_quad_power_divisible p 0 d z \<longleftrightarrow> green_quadratic_integer d z"
  by (auto simp: green_quad_power_divisible_def)

lemma green_quad_power_divisible_quadratic_integer:
  assumes "green_quad_power_divisible p h d z"
  shows "green_quadratic_integer d z"
  using assms by (auto simp: green_quad_power_divisible_def green_quadratic_integer_mult
    green_quadratic_integer_power)

lemma green_quad_power_divisible_coeff:
  assumes irrational: "cpx_sqrt d \<notin> Rats"
    and divisible: "green_quad_power_divisible p h d z"
  obtains a b :: int where
    "green_quad_coeff d z = (int p ^ h * a, int p ^ h * b)"
proof -
  obtain w where w: "green_quadratic_integer d w"
    "z = (of_nat p)^h * w"
    using divisible by (auto simp: green_quad_power_divisible_def)
  obtain a b where "w = green_quad_embed d (a,b)"
    by (rule green_quadratic_integerE[OF w(1)])
  with w have ze: "z = green_quad_embed d (int p ^ h * a, int p ^ h * b)"
    by (simp add: green_quad_embed_def algebra_simps)
  show thesis
    using that[of a b] by (simp add: ze green_quad_coeff_embed[OF irrational])
qed

lemma green_gram_entry_power_divisible:
  assumes irrational: "cpx_sqrt d \<notin> Rats"
    and left: "\<And>i. i \<in> I \<Longrightarrow> green_quad_power_divisible p h d
      (green_quad_embed d (f u i))"
    and right: "\<And>i. i \<in> I \<Longrightarrow> green_quad_power_divisible p k d
      (green_quad_embed d (f v i))"
  shows "int p ^ (h+k) dvd green_gram_entry d I f u v"
  unfolding green_gram_entry_def
proof (rule dvd_sum)
  fix i assume "i \<in> I"
  obtain a b :: int where ab:
      "green_quad_coeff d (green_quad_embed d (f u i)) =
        (int p ^ h * a, int p ^ h * b)"
    by (rule green_quad_power_divisible_coeff[OF irrational left[OF \<open>i \<in> I\<close>]])
  obtain c e :: int where ce:
      "green_quad_coeff d (green_quad_embed d (f v i)) =
        (int p ^ k * c, int p ^ k * e)"
    by (rule green_quad_power_divisible_coeff[OF irrational right[OF \<open>i \<in> I\<close>]])
  have fu: "f u i = (int p ^ h * a, int p ^ h * b)"
    using ab by (simp add: green_quad_coeff_embed[OF irrational])
  have fv: "f v i = (int p ^ k * c, int p ^ k * e)"
    using ce by (simp add: green_quad_coeff_embed[OF irrational])
  show "int p ^ (h+k) dvd green_quad_coeff_pair d (f u i) (f v i)"
    by (simp add: fu fv green_quad_coeff_pair_def power_add)
qed

definition green_derivative_jets_divisible ::
    "nat \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> complex \<Rightarrow> complex poly \<Rightarrow> bool" where
  "green_derivative_jets_divisible p h d z F \<longleftrightarrow>
    (\<forall>j. green_quad_power_divisible p h d (poly ((pderiv ^^ j) F) z))"

lemma green_derivative_jets_mult_aux:
  assumes "\<And>i. green_quad_power_divisible p h d (poly ((pderiv ^^ i) F) z)"
    and "\<And>i. green_quad_power_divisible p k d (poly ((pderiv ^^ i) G) z)"
  shows "green_quad_power_divisible p (h+k) d (poly ((pderiv ^^ j) (F*G)) z)"
  using assms
proof (induction j arbitrary: F G)
  case 0
  note hyp = this
  have a: "green_quad_power_divisible p h d (poly F z)"
    using hyp(1)[of 0] by simp
  have "green_quad_power_divisible p k d (poly G z)"
    using hyp(2)[of 0] by simp
  with a have "green_quad_power_divisible p (h+k) d (poly F z * poly G z)"
    by (rule green_quad_power_divisible_mult)
  then show ?case by (simp add: poly_mult)
next
  case (Suc j)
  have F': "\<And>i. green_quad_power_divisible p h d
      (poly ((pderiv ^^ i) (pderiv F)) z)"
    using Suc.prems(1)[of "Suc i" for i]
    by (simp del: funpow.simps add: funpow_simps_right)
  have G': "\<And>i. green_quad_power_divisible p k d
      (poly ((pderiv ^^ i) (pderiv G)) z)"
    using Suc.prems(2)[of "Suc i" for i]
    by (simp del: funpow.simps add: funpow_simps_right)
  have one: "green_quad_power_divisible p (h+k) d
      (poly ((pderiv ^^ j) (pderiv F * G)) z)"
    by (rule Suc.IH[OF F' Suc.prems(2)])
  have two: "green_quad_power_divisible p (h+k) d
      (poly ((pderiv ^^ j) (F * pderiv G)) z)"
    by (rule Suc.IH[OF Suc.prems(1) G'])
  show ?case
    using green_quad_power_divisible_add[OF one two]
    by (simp del: funpow.simps add: funpow_simps_right
      pderiv_mult higher_pderiv_add poly_add ac_simps)
qed

lemma green_derivative_jets_mult:
  assumes "green_derivative_jets_divisible p h d z F"
    and "green_derivative_jets_divisible p k d z G"
  shows "green_derivative_jets_divisible p (h+k) d z (F*G)"
  using assms
  by (auto simp: green_derivative_jets_divisible_def
    intro: green_derivative_jets_mult_aux)

lemma green_derivative_jets_power:
  assumes "green_derivative_jets_divisible p 1 d z F"
  shows "green_derivative_jets_divisible p h d z (F^h)"
proof (induction h)
  case 0
  have "green_quad_power_divisible p 0 d (poly ((pderiv ^^ j) 1) z)" for j
    by (cases j) (simp_all add: green_quad_power_divisible_iff_zero funpow_Suc_right funpow_swap1)
  then show ?case by (simp add: green_derivative_jets_divisible_def)
next
  case (Suc h)
  have "green_derivative_jets_divisible p (h+1) d z (F^h * F)"
    by (rule green_derivative_jets_mult[OF Suc.IH assms])
  then show ?case by (simp add: power_Suc mult.commute)
qed

definition green_inert_psi :: "nat \<Rightarrow> complex \<Rightarrow> complex poly" where
  "green_inert_psi p w = Polynomial.monom 1 p - [:w:]"

lemma green_inert_psi_eval [simp]:
  "poly (green_inert_psi p w) z = z^p - w"
  by (simp add: green_inert_psi_def poly_monom)

lemma green_inert_psi_derivative:
  "(pderiv ^^ Suc j) (green_inert_psi p w) =
    Polynomial.smult (complex_of_nat p)
      ((pderiv ^^ j) (Polynomial.monom 1 (p-1)))"
proof -
  have first: "pderiv (green_inert_psi p w) =
    Polynomial.smult (complex_of_nat p) (Polynomial.monom 1 (p-1))"
    by (simp add: green_inert_psi_def pderiv_diff pderiv_monom smult_monom)
  show ?thesis
    by (simp del: funpow.simps add: funpow_simps_right first
      higher_pderiv_smult)
qed

lemma green_inert_psi_jets:
  assumes z: "green_quadratic_integer d z"
    and frob: "green_quad_divisible p d (z^p-w)"
  shows "green_derivative_jets_divisible p 1 d z (green_inert_psi p w)"
  unfolding green_derivative_jets_divisible_def
proof
  fix j
  show "green_quad_power_divisible p 1 d
      (poly ((pderiv ^^ j) (green_inert_psi p w)) z)"
  proof (cases j)
    case 0
    show ?thesis
      using frob 0 by (simp add: green_quad_power_divisible_def green_quad_divisible_def)
  next
    case (Suc i)
    have qi: "green_quadratic_integer d
        (poly ((pderiv ^^ i) (Polynomial.monom 1 (p-1))) z)"
      by (rule green_quadratic_integer_monom_derivative[OF green_quadratic_integer_zero_one(2) z])
    show ?thesis
      unfolding Suc green_inert_psi_derivative
        green_quad_power_divisible_def
      by (rule exI[of _ "poly ((pderiv ^^ i) (Polynomial.monom 1 (p-1))) z"])
        (use qi in simp)
  qed
qed

definition green_transformed_row_poly ::
    "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> complex \<Rightarrow> complex poly" where
  "green_transformed_row_poly p h r s w =
    Polynomial.monom (w^s) (r-p*h) * (green_inert_psi p w)^h"

lemma green_transformed_row_divisible:
  assumes z: "green_quadratic_integer d z"
    and w: "green_quadratic_integer d w"
    and frob: "green_quad_divisible p d (z^p-w)"
  shows "green_quad_power_divisible p h d
    (poly ((pderiv ^^ j) (green_transformed_row_poly p h r s w)) z)"
proof -
  have mon: "green_derivative_jets_divisible p 0 d z
      (Polynomial.monom (w^s) (r-p*h))"
    using z w by (auto simp: green_derivative_jets_divisible_def
      green_quad_power_divisible_iff_zero
      intro: green_quadratic_integer_monom_derivative
        green_quadratic_integer_power)
  have "green_derivative_jets_divisible p (0+h) d z
      (Polynomial.monom (w^s) (r-p*h) * green_inert_psi p w ^ h)"
    using z frob mon green_derivative_jets_power green_inert_psi_jets green_derivative_jets_mult
    by blast
  then show ?thesis
    by (simp add: green_derivative_jets_divisible_def
      green_transformed_row_poly_def)
qed

definition green_inert_h :: "nat \<Rightarrow> nat \<Rightarrow> nat \<times> nat \<Rightarrow> nat" where
  "green_inert_h p S k = min (fst k div p) (S-1-snd k)"

lemma green_inert_h_bounds:
  assumes "0 < p" and "s < S" and i: "i \<le> green_inert_h p S (r,s)"
  shows "p*i \<le> r" "s+i < S"
proof -
  have "i \<le> r div p" and b: "i \<le> S-1-s"
    using i by (auto simp: green_inert_h_def)
  have "p*i \<le> p*(r div p)"
    using \<open>i \<le> r div p\<close> by (simp add: mult_left_mono)
  also have "... \<le> r" by simp
  finally show "p*i \<le> r" .
  show "s+i < S" using b \<open>s < S\<close> by linarith
qed

lemma green_inert_h_lower_row:
  assumes "0 < p" and "s < S"
    and "0 < i" and ih: "i \<le> green_inert_h p S (r,s)"
  shows "r-p*i < r" "s+i < S"
proof -
  have "p*i \<le> r" and "s+i < S"
    by (rule green_inert_h_bounds[OF \<open>0 < p\<close> \<open>s < S\<close> ih])+
  have "0 < p*i" using \<open>0 < p\<close> \<open>0 < i\<close> by simp
  then show "r-p*i < r" using \<open>p*i \<le> r\<close> by linarith
  show "s+i < S" by fact
qed

lemma green_transformed_row_poly_expand:
  assumes "p*h \<le> r"
  shows "green_transformed_row_poly p h r s w =
    (\<Sum>i\<le>h. Polynomial.smult ((-1)^i * of_nat (h choose i))
      (Polynomial.monom (w^(s+i)) (r-p*i)))"
proof (rule poly_ext)
  fix z :: complex
  have bin: "(z^p-w)^h = (\<Sum>i\<le>h. of_nat (h choose i) * (-w)^i * (z^p)^(h-i))"
    using binomial_ring[of "-w" "z^p" h] by (simp add: add.commute)
  have e: "r-p*h+p*(h-i) = r-p*i" if "i \<le> h" for i
  proof -
    have hi: "h = i + (h-i)" using that by simp
    have "p*h = p*i + p*(h-i)"
      by (subst hi) (simp add: distrib_left)
    with assms show ?thesis by linarith
  qed
  have point: "w^s * z^(r-p*h) *
      (of_nat (h choose i) * (-w)^i * (z^p)^(h-i)) =
      ((-1)^i * of_nat (h choose i)) *
        (w^(s+i) * z^(r-p*i))" if "i \<le> h" for i
  proof -
    have zw: "z^(r-p*h) * (z^p)^(h-i) = z^(r-p*i)"
    proof -
      have "z^(r-p*h) * (z^p)^(h-i) = z^(r-p*h+p*(h-i))"
        by (simp add: power_add power_mult)
      also have "... = z^(r-p*i)"
        by (simp only: e[OF that])
      finally show ?thesis .
    qed
    have wi: "w^s * (-w)^i = (-1)^i * w^(s+i)"
    proof -
      have "w^s * (-w)^i = w^s * ((-1)^i * w^i)"
        by (simp only: power_minus[of w i])
      also have "... = (-1)^i * (w^s * w^i)"
        by (simp only: mult_ac)
      also have "... = (-1)^i * w^(s+i)"
        by (simp only: power_add)
      finally show ?thesis .
    qed
    have "w^s * z^(r-p*h) * (of_nat (h choose i) * (-w)^i * (z^p)^(h-i)) =
      of_nat (h choose i) * (w^s * (-w)^i) * (z^(r-p*h) * (z^p)^(h-i))"
      by (simp add: mult_ac)
    also have "... = of_nat (h choose i) * ((-1)^i * w^(s+i)) * z^(r-p*i)"
      by (simp only: wi zw)
    finally show ?thesis by (simp add: mult_ac)
  qed
  have sums: "(\<Sum>i\<le>h. w^s *
        (of_nat (h choose i) *
          ((-w)^i * (z^(r-p*h) * (z^p)^(h-i))))) =
      (\<Sum>i\<le>h. of_nat (h choose i) *
        ((-1)^i * (w^(s+i) * z^(r-p*i))))"
    using point by (auto simp: mult_ac intro: sum.cong)
  show "poly (green_transformed_row_poly p h r s w) z =
    poly (\<Sum>i\<le>h. Polynomial.smult ((-1)^i * of_nat (h choose i))
      (Polynomial.monom (w^(s+i)) (r-p*i))) z"
    unfolding green_transformed_row_poly_def
    using sums by (simp add: poly_sum poly_monom bin sum_distrib_left mult_ac)
qed

lemma green_row_value_as_poly:
  "green_row_value (r,s) j P =
    poly ((pderiv ^^ j) (Polynomial.monom ((snd P)^s) r)) (fst P)"
  by (simp add: green_row_value_def green_first_derivative_specialize
    green_specialized_monom)

lemma green_transformed_row_value_expand:
  assumes "p*h \<le> r"
  shows "poly ((pderiv ^^ j)
      (green_transformed_row_poly p h r s (snd P))) (fst P) =
    (\<Sum>i\<le>h. ((-1)^i * of_nat (h choose i)) *
      green_row_value (r-p*i,s+i) j P)"
  by (simp add: green_transformed_row_poly_expand[OF assms]
    green_row_value_as_poly higher_pderiv_sum higher_pderiv_smult
    poly_sum sum_distrib_left)

lemma (in green_quadratic_character) green_inert_transformed_lattice_entry:
  assumes "prime p" and "odd p" and "chi p = -1"
  shows "green_quad_power_divisible p h d
    (poly ((pderiv ^^ j)
      (green_transformed_row_poly p h r s
        (snd (diagonal_point (cpx_sqrt d) (of_nat x, of_nat y)))))
      (fst (diagonal_point (cpx_sqrt d) (of_nat x, of_nat y))))"
proof -
  let ?P = "diagonal_point (cpx_sqrt d) (of_nat x, of_nat y)"
  have frob: "green_quad_divisible p d (fst ?P ^ p - snd ?P)"
    using green_inert_odd_prime_lattice_frobenius[OF assms, of x y]
    by (simp add: diagonal_point_def mult.commute)
  show ?thesis
    by (rule green_transformed_row_divisible[OF
      green_lattice_coordinates_quadratic_integer(1)
      green_lattice_coordinates_quadratic_integer(2) frob])
qed

definition green_transformed_row_coeff ::
  "int \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> (nat \<times> nat) \<Rightarrow>
    ((complex \<times> complex) \<times> nat) \<Rightarrow> int \<times> int" where
  "green_transformed_row_coeff d p S k Pj =
    green_quad_coeff d
      (poly ((pderiv ^^ snd Pj)
        (green_transformed_row_poly p (green_inert_h p S k)
          (fst k) (snd k) (snd (fst Pj)))) (fst (fst Pj)))"

lemma (in green_quadratic_character) green_inert_transformed_grid_coeff:
  assumes odd_inert: "prime p" "odd p" "chi p = -1"
    and P: "P \<in> green_lattice_grid d N"
  shows "green_quad_power_divisible p (green_inert_h p S k) d
    (green_quad_embed d (green_transformed_row_coeff d p S k (P,j)))"
proof -
  obtain x y :: nat where eq:
    "P = diagonal_point (cpx_sqrt d) (of_nat x, of_nat y)"
    using P by (auto simp: diagonal_grid_def natural_grid_def)
  obtain r s where k: "k = (r,s)" by (cases k) auto
  have "green_quad_power_divisible p (green_inert_h p S k) d
    (poly ((pderiv ^^ j)
      (green_transformed_row_poly p (green_inert_h p S k)
        r s (snd P))) (fst P))"
    unfolding eq k
    by (rule green_inert_transformed_lattice_entry[OF odd_inert])
  then show ?thesis
    by (simp add: green_transformed_row_coeff_def k
      green_quad_embed_coeff[OF green_quad_power_divisible_quadratic_integer])
qed

lemma (in green_quadratic_character) green_inert_transformed_gram_entry:
  assumes odd_inert: "prime p" "odd p" "chi p = -1"
    and P: "P \<subseteq> green_lattice_grid d N"
  shows "int p ^ (green_inert_h p S u + green_inert_h p S v) dvd
    green_gram_entry d (P \<times> {..<J})
      (green_transformed_row_coeff d p S) u v"
proof -
  have entry: "green_quad_power_divisible p (green_inert_h p S k) d
      (green_quad_embed d (green_transformed_row_coeff d p S k i))"
    if "i \<in> P \<times> {..<J}" for i k
    using that P green_inert_transformed_grid_coeff odd_inert by blast
  show ?thesis
    by (rule green_gram_entry_power_divisible[OF lattice_slope_irrational]) (use entry in blast)+
qed

lemma green_determinant_power_divisible:
  fixes A :: "int mat"
  assumes A: "A \<in> carrier_mat n n"
    and entries: "\<And>i j. i < n \<Longrightarrow> j < n \<Longrightarrow> int p ^ (h i + h j) dvd A $$ (i,j)"
  shows "int p ^ (2 * (\<Sum>i<n. h i)) dvd det A"
  unfolding det_def'[OF A]
proof (rule dvd_sum)
  fix \<sigma>
  assume "\<sigma> \<in> {p. p permutes {0..<n}}"
  then have perm': "\<sigma> permutes {0..<n}" by simp
  have inj: "inj_on \<sigma> {0..<n}"
    using permutes_inj[OF perm'] by (rule inj_on_subset) simp
  have image: "\<sigma> ` {0..<n} = {0..<n}"
    by (rule permutes_image[OF perm'])
  then have sum_perm: "(\<Sum>i<n. h (\<sigma> i)) = (\<Sum>i<n. h i)"
    using sum.reindex[OF inj, of h] by (simp add: atLeast0LessThan)
  have powers: "(\<Prod>i<n. int p ^ (h i + h (\<sigma> i))) = int p ^ (2 * (\<Sum>i<n. h i))"
    by (simp add: power_sum[symmetric] sum.distrib sum_perm mult_2)
  have "(\<Prod>i<n. int p ^ (h i + h (\<sigma> i))) dvd (\<Prod>i<n. A $$ (i,\<sigma> i))"
  proof (rule prod_dvd_prod)
    fix i assume i: "i \<in> {..<n}"
    with image have "\<sigma> i < n" by auto
    show "int p ^ (h i + h (\<sigma> i)) dvd A $$ (i,\<sigma> i)"
      by (rule entries[OF _ \<open>\<sigma> i < n\<close>]) (use i in simp)
  qed
  then have "int p ^ (2 * (\<Sum>i<n. h i)) dvd (\<Prod>i<n. A $$ (i,\<sigma> i))"
    by (simp only: powers)
  then show "int p ^ (2 * (\<Sum>i<n. h i)) dvd signof \<sigma> * (\<Prod>i=0..<n. A $$ (i,\<sigma> i))"
    by (simp add: atLeast0LessThan)
qed

lemma green_inert_h_order_sum:
  "(\<Sum>a<R*S. green_inert_h p S (green_row_order R S ! a)) =
    (\<Sum>r<R. \<Sum>s<S. min (r div p) (S-1-s))" (is "?lhs = ?rhs")
proof -
  have "?lhs = sum_list (map (green_inert_h p S) (green_row_order R S))"
    by (simp add: sum_list_sum_nth atLeast0LessThan)
  also have "... = (\<Sum>k\<in>green_row_indices R S. green_inert_h p S k)"
    by (simp add: sum_list_distinct_conv_sum_set)
  also have "... = ?rhs"
    by (simp add: green_row_indices_def green_inert_h_def
      sum.cartesian_product split_def)
  finally show ?thesis .
qed

lemma (in green_quadratic_character) green_inert_transformed_determinant_divisible:
  assumes "prime p" and "odd p" and "chi p = -1"
    and "P \<subseteq> green_lattice_grid d N"
  shows "int p ^ (2 * (\<Sum>a<R*S.
      green_inert_h p S (green_row_order R S ! a))) dvd
    green_gram_determinant d (P \<times> {..<J})
      (green_transformed_row_coeff d p S) (green_row_order R S)"
  unfolding green_gram_determinant_def
proof (rule green_determinant_power_divisible[
    where n="R*S" and h="\<lambda>a. green_inert_h p S (green_row_order R S ! a)"])
  show "green_gram_matrix d (P \<times> {..<J})
      (green_transformed_row_coeff d p S) (green_row_order R S)
    \<in> carrier_mat (R*S) (R*S)"
  proof -
    show ?thesis by (metis green_row_order_length green_gram_matrix_carrier)
  qed
  fix a b assume "a < R*S" and "b < R*S"
  have al: "a < length (green_row_order R S)" using \<open>a < R*S\<close> by simp
  have bl: "b < length (green_row_order R S)" using \<open>b < R*S\<close> by simp
  show "int p ^ (green_inert_h p S (green_row_order R S ! a) +
      green_inert_h p S (green_row_order R S ! b)) dvd
    green_gram_matrix d (P \<times> {..<J})
      (green_transformed_row_coeff d p S) (green_row_order R S) $$ (a,b)"
    unfolding green_gram_matrix_entry[OF al bl]
    by (rule green_inert_transformed_gram_entry[OF assms])
qed

lemma (in green_quadratic_character) green_inert_transformed_paper_determinant_divisible:
  assumes "prime p" and "odd p" and "chi p = -1"
    and "P \<subseteq> green_lattice_grid d N"
  shows "int p ^ (2 * (\<Sum>r<R. \<Sum>s<S.
      min (r div p) (S-1-s))) dvd
    green_gram_determinant d (P \<times> {..<J})
      (green_transformed_row_coeff d p S) (green_row_order R S)"
  using green_inert_transformed_determinant_divisible[OF assms,
      where R=R and S=S and J=J]
  by (simp only: green_inert_h_order_sum)

end
