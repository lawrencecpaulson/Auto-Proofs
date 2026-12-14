theory Polynomial_Heights
  imports "Multivariate_Hasse_Derivatives.MPoly_Hasse_Support"
begin

section \<open>Heights at rational points\<close>

definition pheight_rat_height :: "rat \<Rightarrow> nat" where
  "pheight_rat_height x \<equiv> nat (max \<bar>fst (quotient_of x)\<bar> (snd (quotient_of x)))"

definition pheight_rat_log_height :: "rat \<Rightarrow> real" where
  "pheight_rat_log_height x \<equiv> ln (real (pheight_rat_height x))"

lemma pheight_rat_height_pos [simp]: "0 < pheight_rat_height x"
  using quotient_of_denom_pos'[of x] by (simp add: pheight_rat_height_def)

lemma pheight_rat_height_ge_one [simp]: "1 \<le> pheight_rat_height x"
  using pheight_rat_height_pos[of x] by (simp only: Suc_le_eq)

lemma pheight_rat_log_height_nonneg [simp]: "0 \<le> pheight_rat_log_height x"
  using pheight_rat_height_ge_one[of x]
  by (simp add: pheight_rat_log_height_def)

lemma pheight_rat_height_Fract:
  assumes "q > 0" "coprime p q"
  shows "pheight_rat_height (Fract p q) = nat (max \<bar>p\<bar> q)"
  using assms by (simp add: pheight_rat_height_def quotient_of_Fract)

lemma pheight_rat_log_height_Fract:
  assumes "q > 0" "coprime p q"
  shows "pheight_rat_log_height (Fract p q) = ln (real (nat (max \<bar>p\<bar> q)))"
  using pheight_rat_height_Fract[OF assms]
  by (simp add: pheight_rat_log_height_def)

section \<open>Coefficient sup norm\<close>

definition pheight_int_coeff_sup :: "int mpoly \<Rightarrow> nat" where
  "pheight_int_coeff_sup P \<equiv> Max (insert 1 ((\<lambda>c. nat \<bar>c\<bar>) ` coeffs P))"

lemma pheight_int_coeff_sup_pos [simp]: "0 < pheight_int_coeff_sup P"
proof -
  have "1 \<le> Max (insert 1 ((\<lambda>c. nat \<bar>c\<bar>) ` coeffs P))"
    by (rule Max_ge) simp_all
  then show ?thesis
    unfolding pheight_int_coeff_sup_def by linarith
qed

lemma pheight_int_coeff_sup_ge_one [simp]:
  "1 \<le> pheight_int_coeff_sup P"
  using pheight_int_coeff_sup_pos[of P] by linarith

lemma pheight_coeffs_range:
  "coeffs P = range (coeff P) - {0}"
  by (simp add: coeffs.rep_eq Poly_Mapping.range.rep_eq coeff_def)

lemma pheight_int_coeff_sup_coeff:
  "nat \<bar>coeff P I\<bar> \<le> pheight_int_coeff_sup P"
proof (cases "coeff P I = 0")
  case True
  then show ?thesis by simp
next
  case False
  then have "coeff P I \<in> coeffs P"
    by (auto simp: pheight_coeffs_range)
  then have mem: "nat \<bar>coeff P I\<bar> \<in> insert 1 ((\<lambda>c. nat \<bar>c\<bar>) ` coeffs P)"
    by blast
  show ?thesis using mem by (simp add: pheight_int_coeff_sup_def)
qed

section \<open>Projective polynomial height\<close>

definition pheight_integral_rep ::
  "rat mpoly \<Rightarrow> int mpoly \<Rightarrow> bool" where
  "pheight_integral_rep P Q \<equiv>
    (\<exists>c::rat. c \<noteq> 0 \<and> replace_coeff of_int Q = smult c P)"

lemma pheight_smult_smult: "smult a (smult b (P::rat mpoly)) = smult (a*b) P"
  by (simp add: smult_conv_mult mult.assoc mult_monom)

lemma pheight_integral_rep_smult:
  assumes "a \<noteq> (0::rat)"
  shows "pheight_integral_rep (smult a P) Q = pheight_integral_rep P Q"
    (is "?lhs = ?rhs")
proof (rule iffI)
  assume "?lhs"
  then obtain c :: rat where "c \<noteq> 0"
    and eq: "replace_coeff of_int Q = smult c (smult a P)"
    by (auto simp: pheight_integral_rep_def)
  show "?rhs"
    unfolding pheight_integral_rep_def using assms \<open>c \<noteq> 0\<close> eq
    by (intro exI[of _ "c*a"]) (simp add: pheight_smult_smult)
next
  assume "?rhs"
  then obtain c :: rat where "c \<noteq> 0" and eq: "replace_coeff of_int Q = smult c P"
    by (auto simp: pheight_integral_rep_def)
  show "?lhs"
    unfolding pheight_integral_rep_def using assms \<open>c \<noteq> 0\<close> eq
    by (intro exI[of _ "c/a"]) (simp add: pheight_smult_smult)
qed

lemma pheight_integral_rep_cast: "pheight_integral_rep (replace_coeff of_int Q) Q"
  unfolding pheight_integral_rep_def
  by (rule exI[of _ 1]) (simp add: smult_conv_mult)

section \<open>Clearing denominators\<close>

lemma pheight_rat_clear_denominator:
  obtains d n::int where "d > 0" "(of_int d::rat) * x = of_int n"
proof -
  obtain n d :: int where q: "quotient_of x = (n,d)"
    by (cases "quotient_of x") auto
  have "d > 0" using quotient_of_denom_pos[OF q] .
  have "x = of_int n / of_int d" using quotient_of_div[OF q] .
  then show thesis using that[OF \<open>d > 0\<close>] \<open>d > 0\<close> by simp
qed

lemma pheight_clear_monom:
  fixes x :: rat
  shows "\<exists>d::int. d > 0 \<and> (\<exists>Q::int mpoly. replace_coeff of_int Q = smult (of_int d) (monom I x))"
proof -
  obtain d n::int where "d > 0" and dn: "(of_int d::rat) * x = of_int n"
    by (rule pheight_rat_clear_denominator)
  have "replace_coeff of_int (monom I n) = smult (of_int d) (monom I x)"
    using dn by (simp add: replace_coeff_monom)
  with \<open>d > 0\<close> show ?thesis by blast
qed

lemma pheight_smult_add:
  fixes P Q :: "'a::comm_ring_1 mpoly"
  shows "smult a (P+Q) = smult a P + smult a Q"
  by (simp add: smult_conv_mult algebra_simps)

lemma pheight_cast_smult:
  fixes P :: "int mpoly"
  shows "replace_coeff of_int (smult d P) = smult (of_int d::rat) (replace_coeff of_int P)"
  by (induction P rule: mpoly_induct)
     (simp_all add: replace_coeff_monom replace_coeff_add pheight_smult_add)

lemma pheight_clear_add:
  fixes P R :: "rat mpoly"
  assumes P: "\<exists>d::int. d>0 \<and> (\<exists>Q::int mpoly. replace_coeff of_int Q = smult (of_int d) P)"
    and R: "\<exists>e::int. e>0 \<and> (\<exists>S::int mpoly. replace_coeff of_int S = smult (of_int e) R)"
  shows "\<exists>f::int. f>0 \<and> (\<exists>T::int mpoly.
    replace_coeff of_int T = smult (of_int f) (P+R))"
proof -
  obtain d :: int and Q :: "int mpoly" where "d>0"
    and Q: "replace_coeff of_int Q = smult (of_int d) P"
    using P by blast
  obtain e :: int and S :: "int mpoly" where "e>0"
    and S: "replace_coeff of_int S = smult (of_int e) R"
    using R by blast
  have comp: "smult a (smult b (F::rat mpoly)) = smult (a*b) F"
    for a b F by (simp add: smult_conv_mult mult.assoc mult_monom)
  have "replace_coeff of_int (smult e Q + smult d S) = smult (of_int (d*e)) (P+R)"
    using Q S
    by (simp add: replace_coeff_add pheight_cast_smult pheight_smult_add comp mult.commute)
  with \<open>d>0\<close> \<open>e>0\<close> show ?thesis
    by (intro exI[of _ "d*e"] exI[of _ "smult e Q + smult d S"]) auto
qed

lemma pheight_clear_polynomial:
  fixes P :: "rat mpoly"
  shows "\<exists>d::int. d>0 \<and> (\<exists>Q::int mpoly.
    replace_coeff of_int Q = smult (of_int d) P)"
proof (induction P rule: mpoly_induct)
  case (monom m a)
  show ?case by (rule pheight_clear_monom)
next
  case (sum p1 p2 m a)
  show ?case by (rule pheight_clear_add) (use sum.IH in auto)
qed

lemma pheight_integral_rep_exists: "\<exists>Q. pheight_integral_rep P Q"
proof -
  obtain d::int and Q::"int mpoly" where "d>0"
    and eq: "replace_coeff of_int Q = smult (of_int d) P"
    using pheight_clear_polynomial[of P] by blast
  show ?thesis
    unfolding pheight_integral_rep_def using \<open>d>0\<close> eq
    by (intro exI[of _ Q] exI[of _ "of_int d"]) auto
qed

definition pheight_proj_height :: "rat mpoly \<Rightarrow> nat" where
  "pheight_proj_height P \<equiv>
    Inf {pheight_int_coeff_sup Q | Q. pheight_integral_rep P Q}"

definition pheight_proj_log_height :: "rat mpoly \<Rightarrow> real" where
  "pheight_proj_log_height P \<equiv> ln (real (pheight_proj_height P))"

lemma pheight_proj_height_ge_one [simp]:
  "1 \<le> pheight_proj_height P"
proof -
  have ne: "{pheight_int_coeff_sup Q | Q. pheight_integral_rep P Q} \<noteq> {}"
    using pheight_integral_rep_exists[of P] by auto
  have lower: "\<And>x. x \<in> {pheight_int_coeff_sup Q | Q. pheight_integral_rep P Q} \<Longrightarrow> 1 \<le> x"
    by (auto simp: pheight_int_coeff_sup_def intro!: Max_ge)
  show ?thesis
    unfolding pheight_proj_height_def
    by (rule cInf_greatest[OF ne lower])
qed

lemma pheight_proj_log_height_nonneg [simp]: "0 \<le> pheight_proj_log_height P"
  using pheight_proj_height_ge_one[of P]
  by (simp add: pheight_proj_log_height_def)

lemma pheight_proj_height_attained:
  "\<exists>Q. pheight_integral_rep P Q \<and> pheight_int_coeff_sup Q = pheight_proj_height P"
  unfolding pheight_proj_height_def
  using pheight_integral_rep_exists[of P]
        Inf_nat_def1[of "{pheight_int_coeff_sup Q | Q. pheight_integral_rep P Q}"]
  by auto

lemma pheight_proj_height_le:
  assumes "pheight_integral_rep P Q"
  shows "pheight_proj_height P \<le> pheight_int_coeff_sup Q"
  unfolding pheight_proj_height_def
  by (rule cInf_lower) (use assms in auto)

lemma pheight_proj_height_cast:
  "pheight_proj_height (replace_coeff of_int Q) \<le> pheight_int_coeff_sup Q"
  by (rule pheight_proj_height_le[OF pheight_integral_rep_cast])

lemma pheight_proj_height_smult:
  assumes "a \<noteq> 0"
  shows "pheight_proj_height (smult a P) = pheight_proj_height P"
  by (simp add: pheight_proj_height_def pheight_integral_rep_smult[OF assms])

lemma pheight_proj_log_height_smult:
  assumes "a \<noteq> 0"
  shows "pheight_proj_log_height (smult a P) = pheight_proj_log_height P"
  by (simp add: pheight_proj_log_height_def pheight_proj_height_smult[OF assms])

section \<open>Coefficient content of disjoint products\<close>

lemma pheight_coeffs_eq:
  "coeffs P = {coeff P I | I. I \<in> Poly_Mapping.keys (mapping_of P)}"
  by (auto simp: coeffs.rep_eq coeff_def Poly_Mapping.range.rep_eq in_keys_iff)

lemma pheight_coeffs_nonempty:
  fixes P :: "int mpoly"
  assumes "P \<noteq> 0"
  shows "coeffs P \<noteq> {}"
proof -
  have "mapping_of P \<noteq> 0" using assms by (metis mapping_of_inject zero_mpoly.rep_eq)
  then obtain I where "I \<in> Poly_Mapping.keys (mapping_of P)" by fastforce
  then show ?thesis by (auto simp: pheight_coeffs_eq)
qed

lemma pheight_int_coeff_sup_eq_Max:
  fixes P :: "int mpoly"
  assumes "P \<noteq> 0"
  shows "pheight_int_coeff_sup P = Max ((\<lambda>c. nat \<bar>c\<bar>) ` coeffs P)"
proof -
  obtain c where "c \<in> coeffs P"
    using pheight_coeffs_nonempty[OF assms] by blast
  then have "c \<noteq> 0"
    by (auto simp: pheight_coeffs_range)
  then have "1 \<le> nat \<bar>c\<bar>" by simp
  moreover have "nat \<bar>c\<bar> \<le> Max ((\<lambda>c. nat \<bar>c\<bar>) ` coeffs P)"
    by (rule Max_ge) (use \<open>c \<in> coeffs P\<close> in auto)
  moreover have "((\<lambda>c. nat \<bar>c\<bar>) ` coeffs P) \<noteq> {}"
    using pheight_coeffs_nonempty[OF assms] by auto
  ultimately show ?thesis by (simp add: pheight_int_coeff_sup_def)
qed

lemma pheight_Max_products:
  fixes A B :: "nat set"
  assumes fa: "finite A" and fb: "finite B"
    and "A \<noteq> {}" and "B \<noteq> {}"
  shows "Max {a*b | a b. a \<in> A \<and> b \<in> B} = Max A * Max B"
proof (rule Max_eqI)
  have eq: "{a*b | a b. a \<in> A \<and> b \<in> B} = (\<lambda>(a,b). a*b) ` (A \<times> B)" by auto
  show "finite {a*b | a b. a \<in> A \<and> b \<in> B}"
    using fa fb by (simp add: eq)
  show "y \<le> Max A * Max B" if "y \<in> {a*b | a b. a \<in> A \<and> b \<in> B}" for y
    using that fa fb by (auto intro: mult_le_mono Max_ge)
  show "Max A * Max B \<in> {a*b | a b. a \<in> A \<and> b \<in> B}"
    using Max_in[OF fa \<open>A \<noteq> {}\<close>] Max_in[OF fb \<open>B \<noteq> {}\<close>] by blast
qed

lemma pheight_coeffs_disjoint_mult:
  fixes P Q :: "int mpoly"
  assumes disj: "vars P \<inter> vars Q = {}"
  shows "coeffs (P*Q) = {a*b | a b. a \<in> coeffs P \<and> b \<in> coeffs Q}"  (is "?L = ?R")
proof (intro equalityI subsetI)
  fix c assume "c \<in> ?L"
  then obtain K where K: "K \<in> Poly_Mapping.keys (mapping_of (P*Q))"  "c = coeff (P*Q) K"
    by (auto simp: pheight_coeffs_eq)
  obtain I J where i: "I \<in> Poly_Mapping.keys (mapping_of P)"
        and j: "J \<in> Poly_Mapping.keys (mapping_of Q)"
        and "K = I+J"
    using K Poly_Mapping.keys_mult [of "mapping_of P" "mapping_of Q"]
    by (auto simp: times_mpoly.rep_eq)
  have "coeff (P*Q) K = coeff P I * coeff Q J"
    using \<open>K = I+J\<close> pjet_disjoint_prod_coeff[OF disj i j] by simp
  with K i j show "c \<in> ?R"
    by (auto simp: pheight_coeffs_eq)
next
  fix c assume "c \<in> {a*b | a b. a \<in> coeffs P \<and> b \<in> coeffs Q}"
  then obtain a b where "a \<in> coeffs P" and "b \<in> coeffs Q" and "c = a*b" by blast
  obtain I J where i: "I \<in> Poly_Mapping.keys (mapping_of P)" and "a = coeff P I"
    and j: "J \<in> Poly_Mapping.keys (mapping_of Q)" and "b = coeff Q J"
    using \<open>a \<in> coeffs P\<close> \<open>b \<in> coeffs Q\<close> by (auto simp: pheight_coeffs_eq)
  have "coeff (P*Q) (I+J) \<noteq> 0"
    using pjet_disjoint_prod_coeff[OF disj] i j
    by (simp add: coeff_def in_keys_iff)
  then have k: "I+J \<in> Poly_Mapping.keys (mapping_of (P*Q))"
    by (simp add: coeff_def in_keys_iff)
  have "coeff (P*Q) (I+J) = c"
    using \<open>c = a*b\<close> \<open>a = coeff P I\<close> \<open>b = coeff Q J\<close> pjet_disjoint_prod_coeff[OF disj] i j by simp
  then show "c \<in> ?L"
    using k by (auto simp: pheight_coeffs_eq)
qed

lemma pheight_Gcd_products:
  fixes A B :: "int set"
  shows "Gcd {a*b | a b. a \<in> A \<and> b \<in> B} = Gcd A * Gcd B"
proof (rule associated_eqI)
  let ?S = "{a*b | a b. a \<in> A \<and> b \<in> B}"
  have Sb: "Gcd ?S dvd a * Gcd B" if "a \<in> A" for a
  proof -
    have "Gcd ?S dvd Gcd ((*) a ` B)"
      using that by (auto intro: Gcd_greatest Gcd_dvd)
    then show ?thesis by (simp add: Gcd_mult)
  qed
  have "Gcd ?S dvd Gcd ((\<lambda>a. a * Gcd B) ` A)"
    by (rule Gcd_greatest) (auto intro: Sb)
  then show "Gcd ?S dvd Gcd A * Gcd B"
   by (metis (lifting) ext Gcd_mult dvd_abs_iff mult_commute_abs normalize_int_def)
  show "Gcd A * Gcd B dvd Gcd ?S"
    by (rule Gcd_greatest) (auto intro: mult_dvd_mono Gcd_dvd)
  show "normalize (Gcd A * Gcd B) = Gcd A * Gcd B"
    by (simp add: normalize_mult)
qed auto

lemma pheight_content_disjoint_mult:
  fixes P Q :: "int mpoly"
  assumes "vars P \<inter> vars Q = {}"
  shows "Gcd (coeffs (P*Q)) = Gcd (coeffs P) * Gcd (coeffs Q)"
  by (simp add: pheight_coeffs_disjoint_mult[OF assms] pheight_Gcd_products)

lemma pheight_primitive_disjoint_mult:
  fixes P Q :: "int mpoly"
  assumes "vars P \<inter> vars Q = {}" and "primitive P" and "primitive Q"
  shows "primitive (P*Q)"
  using assms by (simp add: primitive_def pheight_content_disjoint_mult)

lemma pheight_int_coeff_sup_disjoint_mult:
  fixes P Q :: "int mpoly"
  assumes disj: "vars P \<inter> vars Q = {}"
    and p: "P \<noteq> 0" and q: "Q \<noteq> 0"
  shows "pheight_int_coeff_sup (P*Q) = pheight_int_coeff_sup P * pheight_int_coeff_sup Q"
proof -
  let ?A = "(\<lambda>c. nat \<bar>c\<bar>) ` coeffs P"
  let ?B = "(\<lambda>c. nat \<bar>c\<bar>) ` coeffs Q"
  have eq: "(\<lambda>c. nat \<bar>c\<bar>) ` coeffs (P*Q) = {a*b | a b. a \<in> ?A \<and> b \<in> ?B}"
    by (force simp: pheight_coeffs_disjoint_mult[OF disj] nat_abs_mult_distrib)
  have "finite ?A" and "finite ?B" by auto
  have "?A \<noteq> {}" and "?B \<noteq> {}"
    using pheight_coeffs_nonempty[OF p] pheight_coeffs_nonempty[OF q] by auto
  have "P*Q \<noteq> 0" using p q by auto
  show ?thesis
    using pheight_Max_products[OF \<open>finite ?A\<close> \<open>finite ?B\<close> \<open>?A \<noteq> {}\<close> \<open>?B \<noteq> {}\<close>] eq
    by (simp add: pheight_int_coeff_sup_eq_Max[OF \<open>P*Q \<noteq> 0\<close>]
      pheight_int_coeff_sup_eq_Max[OF p] pheight_int_coeff_sup_eq_Max[OF q])
qed

section \<open>Primitive integral representatives\<close>

lemma pheight_coeff_sdiv:
  fixes P :: "int mpoly"
  shows "coeff (sdiv d P) I = coeff P I div d"
  by (simp add: coeff_def sdiv.rep_eq Poly_Mapping.map.rep_eq when_def)

lemma pheight_smult_nonzero:
  fixes P :: "'a::semiring_no_zero_divisors mpoly"
  assumes "d \<noteq> 0" and "P \<noteq> 0"
  shows "smult d P \<noteq> 0"
proof -
  obtain I where "coeff P I \<noteq> 0" using \<open>P \<noteq> 0\<close> coeff_all_0 by blast
  then have "coeff (smult d P) I \<noteq> 0" using \<open>d \<noteq> 0\<close> by (simp add: pjet_coeff_smult)
  then show ?thesis by (auto simp: coeff_def zero_mpoly.rep_eq)
qed

lemma pheight_content_dvd_coeff:
  fixes P :: "int mpoly"
  shows "Gcd (coeffs P) dvd coeff P I"
  by (cases "coeff P I = 0")
    (auto simp: pheight_coeffs_eq coeff_def in_keys_iff intro: Gcd_dvd)

lemma pheight_content_sdiv:
  fixes P :: "int mpoly"
  shows "smult (Gcd (coeffs P)) (sdiv (Gcd (coeffs P)) P) = P"
  by (simp add: coeff_eq[symmetric] fun_eq_iff
    pjet_coeff_smult pheight_coeff_sdiv pheight_content_dvd_coeff)

lemma pheight_keys_smult:
  fixes P :: "int mpoly"
  assumes "d \<noteq> 0"
  shows "Poly_Mapping.keys (mapping_of (smult d P)) = Poly_Mapping.keys (mapping_of P)"
  using assms by (auto simp: in_keys_iff coeff_def[symmetric] pjet_coeff_smult)

lemma pheight_coeffs_smult:
  fixes P :: "int mpoly"
  assumes "d \<noteq> 0"
  shows "coeffs (smult d P) = ((*) d) ` coeffs P"
  by (auto simp: pheight_coeffs_eq pjet_coeff_smult pheight_keys_smult[OF assms])

lemma pheight_content_pos:
  fixes P :: "int mpoly"
  assumes "P \<noteq> 0"
  shows "0 < Gcd (coeffs P)"
proof -
  obtain c where "c \<in> coeffs P"
    using pheight_coeffs_nonempty[OF assms] by blast
  then have "c \<noteq> 0"
    by (auto simp: pheight_coeffs_range)
  then have "Gcd (coeffs P) \<noteq> 0"
    using Gcd_dvd[OF \<open>c \<in> coeffs P\<close>] by auto
  moreover have "0 \<le> Gcd (coeffs P)"
    using normalize_Gcd[of "coeffs P"] by (metis abs_ge_zero normalize_int_def)
  ultimately show ?thesis by linarith
qed

lemma pheight_sdiv_primitive:
  fixes P :: "int mpoly"
  assumes "P \<noteq> 0"
  shows "primitive (sdiv (Gcd (coeffs P)) P)"
proof -
  let ?d = "Gcd (coeffs P)"
  have d: "0 < ?d" by (rule pheight_content_pos[OF assms])
  have "Gcd (coeffs P) = Gcd (coeffs (smult ?d (sdiv ?d P)))"
    using pheight_content_sdiv by simp
  with d have "?d = normalize (?d * Gcd (coeffs (sdiv ?d P)))"
    by (simp only: pheight_coeffs_smult Gcd_mult)
  with d Gcd_int_greater_eq_0 have "?d * 1 = ?d * Gcd (coeffs (sdiv ?d P))"
    by simp
  then have "Gcd (coeffs (sdiv ?d P)) = 1"
    using d by (simp only: mult_left_cancel)
  then show ?thesis by (simp add: primitive_def)
qed

lemma pheight_Max_scale:
  fixes A :: "nat set"
  assumes "finite A" "A \<noteq> {}"
  shows "Max ((*) d ` A) = d * Max A"
  using assms by (metis hom_Max_commute nat_mult_max_right)

lemma pheight_int_coeff_sup_smult:
  fixes P :: "int mpoly"
  assumes "d \<noteq> 0" and "P \<noteq> 0"
  shows "pheight_int_coeff_sup (smult d P) = nat \<bar>d\<bar> * pheight_int_coeff_sup P"
proof -
  have "smult d P \<noteq> 0"
    by (rule pheight_smult_nonzero[OF assms])
  let ?A = "(\<lambda>c. nat \<bar>c\<bar>) ` coeffs P"
  have eq: "(\<lambda>c. nat \<bar>c\<bar>) ` coeffs (smult d P) = ((*) (nat \<bar>d\<bar>)) ` ?A"
    by (simp add: pheight_coeffs_smult[OF \<open>d \<noteq> 0\<close>] image_image nat_abs_mult_distrib)
  have "finite ?A" by simp
  have "?A \<noteq> {}"
    using pheight_coeffs_nonempty[OF \<open>P \<noteq> 0\<close>] by simp
  show ?thesis
    using eq pheight_Max_scale[OF \<open>finite ?A\<close> \<open>?A \<noteq> {}\<close>, of "nat \<bar>d\<bar>"]
    by (simp add: pheight_int_coeff_sup_eq_Max[OF \<open>smult d P \<noteq> 0\<close>]
        pheight_int_coeff_sup_eq_Max[OF \<open>P \<noteq> 0\<close>])
qed

lemma pheight_primitive_scalar_integral:
  fixes P Q :: "int mpoly" and c :: rat
  assumes "primitive P"
    and eq: "replace_coeff of_int Q = smult c (replace_coeff of_int P)"
  shows "\<exists>z::int. c = of_int z"
proof -
  obtain a b :: int where quot: "quotient_of c = (a,b)" and ceq: "c = of_int a / of_int b"
    by (metis prod.collapse quotient_of_div)
  have "b > 0" by (rule quotient_of_denom_pos[OF quot])
  have coef: "of_int (coeff Q I) = c * of_int (coeff P I)" for I
    by (metis coeff_replace_coeff of_int_0 pjet_coeff_smult eq)
  have rat: "(of_int (b * coeff Q I)::rat) = of_int (a * coeff P I)" for I
    using coef[of I] ceq \<open>b > 0\<close> by (simp add: field_simps)
  have "b dvd coeff P I" for I
  proof -
    have "b dvd a * coeff P I" using rat by (metis of_int_eq_iff dvd_triv_left)
    then show ?thesis using quotient_of_coprime[OF quot]
      by (simp add: coprime_commute coprime_dvd_mult_right_iff)
  qed
  then have "b dvd Gcd (coeffs P)"
  by (smt (cvc5, trigger_multi) Gcd_greatest mem_Collect_eq pheight_coeffs_eq)
  with \<open>primitive P\<close> \<open>b > 0\<close> have "b = 1"
    by (simp add: primitive_def)
  with ceq show ?thesis by auto
qed

lemma pheight_cast_smult_inject:
  fixes P Q :: "int mpoly"
  assumes "replace_coeff of_int Q = smult (of_int z::rat) (replace_coeff of_int P)"
  shows "Q = smult z P"
  by (metis (no_types, lifting) ext assms coeff_eq of_int_eq_iff
      pheight_cast_smult of_int_0 coeff_replace_coeff)

lemma pheight_proj_height_cast_primitive:
  fixes P :: "int mpoly"
  assumes "P \<noteq> 0" and "primitive P"
  shows "pheight_proj_height (replace_coeff of_int P) = pheight_int_coeff_sup P"
    (is "?lhs = _")
proof (intro pheight_proj_height_cast antisym)
  show "pheight_int_coeff_sup P \<le> pheight_proj_height (replace_coeff of_int P)"
  proof -
    obtain Q where rep: "pheight_integral_rep (replace_coeff of_int P) Q"
      and min: "pheight_int_coeff_sup Q = ?lhs"
      using pheight_proj_height_attained by blast
    obtain c::rat where "c \<noteq> 0"
      and eq: "replace_coeff of_int Q = smult c (replace_coeff of_int P)"
      using rep by (auto simp: pheight_integral_rep_def)
    obtain z::int where "c = of_int z"
      using pheight_primitive_scalar_integral[OF \<open>primitive P\<close> eq] by blast
    then have "Q = smult z P"
      using pheight_cast_smult_inject[of Q z P] eq by simp
    have one: "1 \<le> nat \<bar>z\<bar>" using \<open>c \<noteq> 0\<close> \<open>c = of_int z\<close> by simp
    have finaleq: "?lhs = nat \<bar>z\<bar> * pheight_int_coeff_sup P"
      using \<open>c \<noteq> 0\<close> \<open>c = of_int z\<close> min \<open>P \<noteq> 0\<close> \<open>Q = smult z P\<close>
      by (metis of_int_0 pheight_int_coeff_sup_smult)
    show ?thesis using one by (simp add: finaleq)
  qed
qed

lemma pheight_vars_smult_rat:
  fixes P :: "rat mpoly"
  assumes "c \<noteq> 0"
  shows "vars (smult c P) = vars P"
  using assms by (auto simp: vars_def coeff_keys pjet_coeff_smult)

lemma pheight_vars_cast:
  fixes P :: "int mpoly"
  shows "vars (replace_coeff of_int P :: rat mpoly) = vars P"
  by (auto simp: vars_def coeff_keys coeff_replace_coeff)

lemma pheight_cast_nonzero:
  fixes P :: "int mpoly"
  assumes "P \<noteq> 0"
  shows "(replace_coeff of_int P :: rat mpoly) \<noteq> 0"
proof
  assume "(replace_coeff of_int P :: rat mpoly) = 0"
  then have "(replace_coeff of_int P :: rat mpoly) = smult 0 (replace_coeff of_int 0)"
    by simp
  then have "P = 0"
    by (metis pheight_cast_smult_inject mult_eq_0_iff of_int_0 smult_conv_mult)
  then show False using assms by simp
qed

lemma pheight_integral_rep_sdiv:
  fixes P :: "rat mpoly" and Q :: "int mpoly"
  assumes rep: "pheight_integral_rep P Q" and "Q \<noteq> 0"
  shows "pheight_integral_rep P (sdiv (Gcd (coeffs Q)) Q)"
proof -
  let ?d = "Gcd (coeffs Q)"
  let ?V = "sdiv ?d Q"
  obtain c::rat where "c \<noteq> 0" and eq: "replace_coeff of_int Q = smult c P"
    using rep by (auto simp: pheight_integral_rep_def)
  have "?d \<noteq> 0"
    using pheight_content_pos[OF \<open>Q \<noteq> 0\<close>] by linarith
  have "(replace_coeff of_int (smult ?d ?V) :: rat mpoly) = replace_coeff of_int Q"
    using pheight_content_sdiv[of Q] by (rule arg_cong)
  moreover have "(replace_coeff of_int (smult ?d ?V) :: rat mpoly) =
    smult (of_int ?d) (replace_coeff of_int ?V)"
    by (rule pheight_cast_smult)
  ultimately have eq2: "(replace_coeff of_int Q :: rat mpoly) =
    smult (of_int ?d) (replace_coeff of_int ?V)"
    by simp
  have smult1: "smult 1 X = X" for X :: "rat mpoly"
    by (simp add: smult_conv_mult)
  have "smult (inverse (of_int ?d)) (replace_coeff of_int Q :: rat mpoly) =
      replace_coeff of_int ?V"
    using arg_cong[OF eq2, of "smult (inverse (of_int ?d))"] \<open>?d \<noteq> 0\<close>
    by (simp add: pheight_smult_smult smult1)
  with eq have "(replace_coeff of_int ?V :: rat mpoly) = smult (c / of_int ?d) P"
    by (simp add: pheight_smult_smult divide_inverse mult.commute)
  moreover have "c / of_int ?d \<noteq> 0" using \<open>c \<noteq> 0\<close> \<open>?d \<noteq> 0\<close> by simp
  ultimately show ?thesis unfolding pheight_integral_rep_def by blast
qed

lemma pheight_primitive_rep_exists:
  fixes P :: "rat mpoly"
  assumes "P \<noteq> 0"
  shows "\<exists>Q::int mpoly. pheight_integral_rep P Q \<and> Q \<noteq> 0 \<and> primitive Q"
proof -
  obtain Q::"int mpoly" where rep: "pheight_integral_rep P Q"
    using pheight_integral_rep_exists[of P] by blast
  then obtain c::rat where "c \<noteq> 0" and eq: "replace_coeff of_int Q = smult c P"
    by (auto simp: pheight_integral_rep_def)
  have "(replace_coeff of_int (0::int mpoly) :: rat mpoly) = 0"
    using replace_coeff_monom[of of_int 0 0] by simp
  then have "Q \<noteq> 0"
    using eq pheight_smult_nonzero[OF \<open>c \<noteq> 0\<close> assms] by auto
  then have "sdiv (Gcd (coeffs Q)) Q \<noteq> 0"
    using pheight_content_sdiv[of Q] by (auto simp: smult_conv_mult)
  then show ?thesis
    using pheight_integral_rep_sdiv[OF rep \<open>Q \<noteq> 0\<close>]
      pheight_sdiv_primitive[OF \<open>Q \<noteq> 0\<close>] by blast
qed

lemma pheight_proj_height_primitive_rep:
  fixes P :: "rat mpoly" and Q :: "int mpoly"
  assumes "P \<noteq> 0" and "Q \<noteq> 0" and "primitive Q" and rep: "pheight_integral_rep P Q"
  shows "pheight_proj_height P = pheight_int_coeff_sup Q"
proof -
  obtain c::rat where "c \<noteq> 0" and eq: "replace_coeff of_int Q = smult c P"
    using rep by (auto simp: pheight_integral_rep_def)
  have "pheight_proj_height (replace_coeff of_int Q) = pheight_proj_height P"
    using eq pheight_proj_height_smult[OF \<open>c \<noteq> 0\<close>, of P] by simp
  then show ?thesis
    using pheight_proj_height_cast_primitive[OF \<open>Q \<noteq> 0\<close> \<open>primitive Q\<close>] by simp
qed

lemma pheight_integral_rep_mult:
  fixes P Q :: "rat mpoly" and U V :: "int mpoly"
  assumes "pheight_integral_rep P U" "pheight_integral_rep Q V"
  shows "pheight_integral_rep (P*Q) (U*V)"
proof -
  obtain c d where "c \<noteq> 0" and ceq: "replace_coeff of_int U = smult c P"
    and "d \<noteq> 0" and deq: "replace_coeff of_int V = smult d Q"
    using assms by (auto simp: pheight_integral_rep_def)
  have eq: "(replace_coeff of_int (U*V) :: rat mpoly) = smult (c*d) (P*Q)"
    using ceq deq
    by (simp add: pjet_replace_coeff_mult mult_smult_left smult_conv_mult mult_monom algebra_simps)
  have "c*d \<noteq> 0" using \<open>c \<noteq> 0\<close> \<open>d \<noteq> 0\<close> by simp
  show ?thesis unfolding pheight_integral_rep_def
    using \<open>c*d \<noteq> 0\<close> eq by blast
qed

lemma pheight_vars_integral_rep:
  fixes P :: "rat mpoly" and U :: "int mpoly"
  assumes "pheight_integral_rep P U"
  shows "vars U = vars P"
using assms
by (metis pheight_integral_rep_def pheight_vars_cast pheight_vars_smult_rat)

lemma pheight_proj_height_disjoint_mult:
  fixes P Q :: "rat mpoly"
  assumes p: "P \<noteq> 0" and q: "Q \<noteq> 0"
    and disj: "vars P \<inter> vars Q = {}"
  shows "pheight_proj_height (P*Q) = pheight_proj_height P * pheight_proj_height Q"
proof -
  obtain U::"int mpoly" where
    urep: "pheight_integral_rep P U" and u: "U \<noteq> 0"
    and "primitive U"
    using pheight_primitive_rep_exists[OF p] by blast
  obtain V::"int mpoly" where
    vrep: "pheight_integral_rep Q V" and v: "V \<noteq> 0"
    and "primitive V"
    using pheight_primitive_rep_exists[OF q] by blast
  have duv: "vars U \<inter> vars V = {}"
    using disj pheight_vars_integral_rep[OF urep] pheight_vars_integral_rep[OF vrep]
    by simp
  have uvprim: "primitive (U*V)"
    by (rule pheight_primitive_disjoint_mult[OF duv \<open>primitive U\<close> \<open>primitive V\<close>])
  have uvrep: "pheight_integral_rep (P*Q) (U*V)"
    by (rule pheight_integral_rep_mult[OF urep vrep])
  have "pheight_proj_height (P*Q) = pheight_int_coeff_sup (U*V)"
    by (simp add: p q pheight_proj_height_primitive_rep u uvprim uvrep v)
  moreover have "pheight_proj_height P = pheight_int_coeff_sup U"
    by (rule pheight_proj_height_primitive_rep[OF p u \<open>primitive U\<close> urep])
  moreover have "pheight_proj_height Q = pheight_int_coeff_sup V"
    by (rule pheight_proj_height_primitive_rep[OF q v \<open>primitive V\<close> vrep])
  ultimately show ?thesis
    using pheight_int_coeff_sup_disjoint_mult[OF duv u v] by simp
qed

lemma pheight_proj_log_height_disjoint_mult:
  fixes P Q :: "rat mpoly"
  assumes "P \<noteq> 0" and "Q \<noteq> 0"
    and "vars P \<inter> vars Q = {}"
  shows "pheight_proj_log_height (P*Q) = pheight_proj_log_height P + pheight_proj_log_height Q"
  using pheight_proj_height_disjoint_mult[OF assms]
    pheight_proj_height_ge_one[of P]
    pheight_proj_height_ge_one[of Q]
  by (simp add: pheight_proj_log_height_def ln_mult)

lemma pheight_proj_log_height_disjoint_factor_le:
  fixes P Q :: "rat mpoly"
  assumes "P \<noteq> 0" and "Q \<noteq> 0"
    and "vars P \<inter> vars Q = {}"
  shows "pheight_proj_log_height P \<le> pheight_proj_log_height (P*Q)"
  using pheight_proj_log_height_disjoint_mult[OF assms]
    pheight_proj_log_height_nonneg[of Q]
  by simp

end
