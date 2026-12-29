theory Prime_Valuation_Log
  imports Complex_Main "HOL-Computational_Algebra.Primes"
begin

definition green_inert_primes :: "(nat \<Rightarrow> complex) \<Rightarrow> nat \<Rightarrow> nat set" where
  "green_inert_primes chi X \<equiv> {p. prime p \<and> p \<le> X \<and> chi p = -1}"

definition green_odd_inert_primes :: "(nat \<Rightarrow> complex) \<Rightarrow> nat \<Rightarrow> nat set" where
  "green_odd_inert_primes chi X \<equiv> {p \<in> green_inert_primes chi X. odd p}"

definition green_inert_prime_weight :: "(nat \<Rightarrow> complex) \<Rightarrow> nat \<Rightarrow> real" where
  "green_inert_prime_weight chi X \<equiv>
    (\<Sum>p\<in>green_inert_primes chi X. ln (real p) / p)"

definition green_odd_inert_prime_weight :: "(nat \<Rightarrow> complex) \<Rightarrow> nat \<Rightarrow> real" where
  "green_odd_inert_prime_weight chi X \<equiv>
    (\<Sum>p\<in>green_odd_inert_primes chi X. ln (real p) / p)"

lemma green_inert_primes_finite [simp]:
  "finite (green_inert_primes chi X)"
  by (simp add: green_inert_primes_def) 

lemma green_odd_inert_primes_finite [simp]:
  "finite (green_odd_inert_primes chi X)"
  by (simp add: green_odd_inert_primes_def)

lemma green_inert_primes_odd_split:
  "green_inert_primes chi X =
    (if 2 \<le> X \<and> chi 2 = -1
      then insert 2 (green_odd_inert_primes chi X)
      else green_odd_inert_primes chi X)"
proof -
  have "p = 2 \<or> odd p" if "prime p" for p :: nat
    using primes_dvd_imp_eq that two_is_prime by blast
  then show ?thesis
    by (auto simp: green_odd_inert_primes_def green_inert_primes_def)
qed

lemma green_inert_prime_weight_split:
  "green_inert_prime_weight chi X =
    green_odd_inert_prime_weight chi X +
      (if 2 \<le> X \<and> chi 2 = -1 then ln 2 / 2 else 0)"
proof (cases "2 \<le> X \<and> chi 2 = -1")
  case True
  have "green_inert_primes chi X = insert 2 (green_odd_inert_primes chi X)"
    using green_inert_primes_odd_split[of chi X] True by simp
  moreover have "2 \<notin> green_odd_inert_primes chi X"
    by (simp add: green_odd_inert_primes_def)
  ultimately show ?thesis
    using True by (simp add: green_inert_prime_weight_def
      green_odd_inert_prime_weight_def)
next
  case False
  show ?thesis
    using False green_inert_primes_odd_split
    by (auto simp: green_inert_prime_weight_def green_odd_inert_prime_weight_def)
qed

lemma green_inert_prime_weight_two_correction:
  "green_inert_prime_weight chi X < green_odd_inert_prime_weight chi X + 1"
  by (simp add: green_inert_prime_weight_split)

lemma green_log_prime_factorization:
  fixes n p :: nat
  assumes "0 < n"
  shows "ln (real n) =
    (\<Sum>p\<in>prime_factors n. real (multiplicity p n) * ln (real p))" (is "_ = ?rhs")
proof -
  have factorization:
    "real n = (\<Prod>p\<in>prime_factors n. p ^ multiplicity p n)"
    using assms prime_factorization_nat by presburger
  have nonzero: "p ^ multiplicity p n \<noteq> 0" if "p \<in> prime_factors n" for p
    using power_not_zero by fastforce
  have log_product:
    "ln (\<Prod>p\<in>prime_factors n. p ^ multiplicity p n) =
      (\<Sum>p\<in>prime_factors n. ln (p ^ multiplicity p n))"
    using ln_prod[of "prime_factors n" "\<lambda>p. real p ^ multiplicity p n"] 
    by fastforce
  then show ?thesis
    using factorization ln_realpow by auto
qed

lemma green_weighted_prime_valuation_log:
  fixes n :: nat and h :: "nat \<Rightarrow> nat"
  assumes "0 < n" and "finite P"
    and prime: "\<And>p. p \<in> P \<Longrightarrow> prime p"
    and bound: "\<And>p. p \<in> P \<Longrightarrow> h p \<le> multiplicity p n"
  shows "(\<Sum>p\<in>P. real (h p) * ln p) \<le> ln (real n)"
proof -
  let ?F = "prime_factors n"
  let ?f = "\<lambda>p. real (multiplicity p n) * ln p"
  have log_nonneg: "0 \<le> ln p" if "prime p" for p :: nat
    using prime_gt_1_nat[OF that] by simp
  have first: "(\<Sum>p\<in>P. real (h p) * ln p) \<le> (\<Sum>p\<in>P. ?f p)"
    using prime bound log_nonneg by (intro sum_mono mult_right_mono) auto
  have zero: "?f p = 0" if "p \<in> P - ?F" for p
    using that prime[of p] by (auto simp: prime_factors_multiplicity)
  have "(\<Sum>p\<in>P. ?f p) = (\<Sum>p\<in>P \<inter> ?F. ?f p)"
    using \<open>finite P\<close> zero by (intro sum.mono_neutral_right) auto
  moreover have "(\<Sum>p\<in>P \<inter> ?F. ?f p) \<le> (\<Sum>p\<in>?F. ?f p)"
    by (intro sum_mono2 mult_nonneg_nonneg log_nonneg) auto
  ultimately show ?thesis
    using first green_log_prime_factorization[OF \<open>0 < n\<close>] by linarith
qed

lemma green_multiplicity_int_nat:
  fixes D :: int
  assumes "0 \<le> D"
  shows "multiplicity (int p) D = multiplicity p (nat D)"
proof -
  have "int (nat D) = D" using assms by simp
  then have "((int p) ^ k dvd D) = (p ^ k dvd nat D)" for k
    using int_dvd_int_iff by fastforce
  then have sets: "{k. (int p) ^ k dvd D} = {k. p ^ k dvd nat D}"
    by auto
  show ?thesis by (simp only: multiplicity_def sets)
qed

lemma green_weighted_integer_prime_valuation_log:
  fixes D :: int and h :: "nat \<Rightarrow> nat"
  assumes D: "0 < D" and "finite P"
    and prime: "\<And>p. p \<in> P \<Longrightarrow> prime p"
    and bound: "\<And>p. p \<in> P \<Longrightarrow> h p \<le> multiplicity (int p) D"
  shows "(\<Sum>p\<in>P. real (h p) * ln p) \<le> ln (real_of_int D)"
proof -
  have "h p \<le> multiplicity p (nat D)" if "p \<in> P" for p
    using bound[OF that] green_multiplicity_int_nat[of D p] D by simp
  with \<open>0 < D\<close> \<open>finite P\<close> prime
  have "(\<Sum>p\<in>P. real (h p) * ln p) \<le> ln (real (nat D))"
    by (intro green_weighted_prime_valuation_log) auto
  then show ?thesis using D by simp
qed

end
