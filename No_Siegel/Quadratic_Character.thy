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
  proof
    assume "is_square (nat d)"
    then obtain m :: nat where m: "nat d = m\<^sup>2"
      by (elim is_nth_powerE)
    have "d = int (nat d)" using True by simp
    with m have "d = (int m)\<^sup>2" by simp
    then show False using assms by blast
  qed
  then have "sqrt (real (nat d)) \<notin> Rats"
    by (rule irrat_sqrt_nonsquare)
  then show ?thesis
    using True by (simp add: cpx_sqrt_def)
next
  case False
  have im: "0 < Im (cpx_sqrt d)" using False by (simp add: cpx_sqrt_def)
  show ?thesis
  proof
    assume "cpx_sqrt d \<in> Rats"
    then obtain r :: rat where "cpx_sqrt d = of_rat r"
      by (elim Rats_cases)
    then have "Im (cpx_sqrt d) = 0"
      by (simp add: coercion_coherent[symmetric])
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
  proof
    assume "p = 2"
    then show False using \<open>odd p\<close> by simp
  qed
  have "2 < p"
    using prime_gt_1_nat[OF \<open>prime p\<close>] \<open>p \<noteq> 2\<close> by arith
  have "[Legendre d (int p) = d ^ ((p - 1) div 2)] (mod p)"
    by (rule euler_criterion[OF \<open>prime p\<close> \<open>2 < p\<close>])
  then show ?thesis
    using inert_odd_prime_iff[OF \<open>prime p\<close> \<open>odd p\<close>] \<open>chi p = -1\<close> by (simp add: cong_sym)
qed

end

lemma primitive_real_character_fundamental_discriminant:
  assumes "primitive_real_dcharacter q chi"
  obtains d where "green_quadratic_character q chi d"
  using assms by (meson primitive_real_character_discriminant green_quadratic_character_def)

end
