theory Inert_Prime_Analytic
  imports Inert_Prime_Formula "Prime_Number_Theorem.Mertens_Theorems" "HOL-Decision_Procs.Approximation"
begin

text \<open>Green, Section 6: bounds for the reciprocal-prime, theta,
  and inverse-square error terms in the final comparison.\<close>

lemma green_odd_inert_sum_le_all_primes:
  fixes f :: "nat \<Rightarrow> real"
  assumes "\<And>p. prime p \<Longrightarrow> p \<le> X \<Longrightarrow> 0 \<le> f p"
  shows "(\<Sum>p\<in>green_odd_inert_primes chi X. f p) \<le> (\<Sum>p | prime p \<and> p \<le> X. f p)"
  using assms
  by (auto simp: green_odd_inert_primes_def green_inert_primes_def intro: sum_mono2)

lemma green_odd_inert_prime_weight_bound:
  assumes "1 \<le> X"
  shows "green_odd_inert_prime_weight chi X \<le> ln (real X) + 2"
proof -
  have "green_odd_inert_prime_weight chi X \<le>
    (\<Sum>p | prime p \<and> p \<le> X. ln (real p) / p)"
    unfolding green_odd_inert_prime_weight_def
    by (rule green_odd_inert_sum_le_all_primes)
      (auto simp: divide_nonneg_pos dest: prime_gt_1_nat)
  also have "... = primes_M (real X)"
    by (simp add: primes_M_def prime_sum_upto_def)
  also have "... < ln (real X) + 2"
    using mertens_first_theorem[of "real X"] assms by (simp add: abs_less_iff)
  finally show ?thesis by simp
qed

lemma green_odd_inert_theta_bound:
  assumes "1 \<le> X"
  shows "green_odd_inert_theta chi X \<le> ln 4 * real X"
proof -
  have "green_odd_inert_theta chi X \<le> (\<Sum>p | prime p \<and> p \<le> X. ln (real p))"
    unfolding green_odd_inert_theta_def
    by (rule green_odd_inert_sum_le_all_primes)
      (auto dest: prime_gt_1_nat)
  also have "... = primes_theta (real X)"
    by (simp add: primes_theta_def prime_sum_upto_def)
  also have "... < ln 4 * real X"
    using \<theta>_upper_bound[of "real X"] assms by simp
  finally show ?thesis by simp
qed

lemma green_odd_inert_inverse_square_weight_bound:
  "green_odd_inert_inverse_square_weight chi X \<le> 2"
proof -
  let ?I = "green_odd_inert_primes chi X"
  let ?A = "(\<lambda>p::nat. (p, 2::nat)) ` ?I"
  let ?B = "{z::nat \<times> nat. case z of (p, i) \<Rightarrow>
    prime p \<and> i > 1 \<and> real (p ^ i) \<le> real (X ^ 2)}"
  let ?f = "\<lambda>z::nat \<times> nat. case z of (p, i) \<Rightarrow> ln (real p) / (p ^ i)"
  have "?A \<subseteq> ?B"
    by (auto simp: green_odd_inert_primes_def green_inert_primes_def)
  have "finite ?B"
  proof (rule finite_subset[of ?B "{..X ^ 2} \<times> {..X ^ 2}"])
    show "?B \<subseteq> {..X ^ 2} \<times> {..X ^ 2}"
    proof
      fix z assume "z \<in> ?B"
      then obtain p i where z: "z = (p, i)"
        and "prime p" "i > 1"
        and le_real: "real (p ^ i) \<le> real (X ^ 2)"
        by (cases z) auto
      have le: "p ^ i \<le> X ^ 2"
        by (rule of_nat_le_iff[THEN iffD1]) (rule le_real)
      have "2 \<le> p" using prime_gt_1_nat[OF \<open>prime p\<close>] by linarith
      have "i \<le> X ^ 2"
        using \<open>2 \<le> p\<close> le by (meson le_trans self_le_ge2_pow) 
      moreover have "p \<le> p ^ i"
        using \<open>i > 1\<close> \<open>2 \<le> p\<close>
        by (metis add_leD2 nat_1_add_1 nat_less_le power_increasing power_one_right)
      ultimately show "z \<in> {..X ^ 2} \<times> {..X ^ 2}"
        using le z by auto
    qed
  qed simp
  have nonneg: "0 \<le> ?f z" if "z \<in> ?B" for z
    using that prime_ge_1_nat
    by (cases z) auto
  have reindex: "(\<Sum>z\<in>?A. ?f z) = green_odd_inert_inverse_square_weight chi X"
    unfolding green_odd_inert_inverse_square_weight_def
    by (rule sum.reindex_cong) (auto simp: inj_on_def)
  have "green_odd_inert_inverse_square_weight chi X \<le> (\<Sum>z\<in>?B. ?f z)"
    unfolding reindex[symmetric] by (rule sum_mono2[OF \<open>finite ?B\<close> \<open>?A \<subseteq> ?B\<close>])
      (use nonneg in auto)
  also have "... < 9 / pi ^ 2"
    by (rule mertens_remainder_aux_bound[where x="real (X ^ 2)"])
  also have "... \<le> 2"
    by (approximation 3)
  finally show ?thesis by simp
qed

end
