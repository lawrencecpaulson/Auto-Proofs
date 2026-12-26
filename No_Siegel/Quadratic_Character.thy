theory Quadratic_Character
  imports Finite_Grid
    "Primitive_Real_Characters.Character_Discriminant_Assembly"
begin

text \<open>Green, Sections 2, 3 and 5: the quadratic parameter of the
  lattice, the character's inert primes, and the Frobenius congruence.
  We keep Green's lattice lemmas in this theory while the classification
  of primitive real characters is provided by the independent character entry.\<close>

lemma cpx_sqrt_nonsquare_irrational:
  fixes d :: int
  assumes "\<not> (\<exists>m::int. d = m\<^sup>2)"
  shows "cpx_sqrt d \<notin> Rats"
proof (cases "0 \<le> d")
  case True
  have "\<not> is_square (nat d)"
    using True assms by (metis int_nat_eq is_nth_power_def of_nat_power)
  then show ?thesis
    using True cpx_sqrt_def sqrt_nat_iff_is_square sqrt_nat_or_irrat' by force
next
  case False
  have im: "0 < Im (cpx_sqrt d)" using False by (simp add: cpx_sqrt_def)
  show ?thesis
  proof  (*FIXME always \<rat> never Rats*)
    assume "cpx_sqrt d \<in> \<rat>"
    then have "Im (cpx_sqrt d) = 0"
      unfolding Rats_def image_iff
      by (metis Im_complex_of_real coercion_coherent)
    with im show False by simp
  qed
qed

locale green_quadratic_character = quadratic_real_character_data q chi d
  for q chi d
begin

sublocale char: dcharacter q "residue_mult_group q" chi
  using character by (simp_all add: dcharacter_def)

lemma discriminant_abs: "\<bar>d\<bar> = int q"
  using conductor_discriminant by simp

lemma discriminant_nonsquare: "\<not> (\<exists>m::int. d = m\<^sup>2)"
  using fundamental char.n discriminant_abs fundamental_discriminant_nonsquare by auto

lemma prime_dvd_conductor_iff:
  "p dvd q \<longleftrightarrow> int p dvd d"
  by (simp add: conductor_discriminant)

lemma lattice_slope_norm:
  "norm (cpx_sqrt d) = sqrt (real q)"
  using norm_cpx_sqrt[of d] discriminant_abs by simp

lemma lattice_slope_irrational: "cpx_sqrt d \<notin> Rats"
  by (rule cpx_sqrt_nonsquare_irrational[OF discriminant_nonsquare])

lemma prime_character_zero_iff:
  assumes "prime p"
  shows "chi p = 0 \<longleftrightarrow> p dvd q"
  using assms by (auto simp: char.eq_zero_iff coprime_commute dest: prime_imp_coprime)

lemma ramified_prime_legendre:
  assumes "prime p" "p dvd q"
  shows "Legendre d (int p) = 0"
  using prime_dvd_conductor_iff[of p] assms
  by (simp add: Legendre_def cong_iff_dvd_diff)

lemma odd_prime_character_value:
  assumes "prime p" "odd p"
  shows "chi p = of_int (Legendre d (int p))"
proof (cases "p dvd q")
  case True
  then show ?thesis
    using prime_character_zero_iff[OF \<open>prime p\<close>] ramified_prime_legendre[OF \<open>prime p\<close>]
    by simp
next
  case False
  then show ?thesis using odd_prime_character assms by auto
qed

lemma inert_odd_prime_iff:
  assumes "prime p" "odd p"
  shows "chi p = -1 \<longleftrightarrow> Legendre d (int p) = -1"
  using odd_prime_character_value[OF assms]
  by (metis of_int_eq_iff of_int_minus of_int_1)

lemma inert_odd_prime_euler:
  assumes "prime p" "odd p" "chi p = -1"
  shows "[d ^ ((p - 1) div 2) = -1] (mod p)"
proof -
  have "p \<noteq> 2"
    using \<open>odd p\<close> dvd_refl by blast
  have "2 < p"
    using prime_gt_1_nat[OF \<open>prime p\<close>] \<open>p \<noteq> 2\<close> by arith
  have "[Legendre d (int p) = d ^ ((p - 1) div 2)] (mod p)"
    by (rule euler_criterion[OF \<open>prime p\<close> \<open>2 < p\<close>])
  then show ?thesis
    using assms cong_sym inert_odd_prime_iff by auto
qed

end

lemma primitive_real_character_fundamental_discriminant:
  assumes "primitive_real_dcharacter q chi"
  obtains d where "green_quadratic_character q chi d"
  using assms by (meson primitive_real_character_discriminant green_quadratic_character_def)

end
