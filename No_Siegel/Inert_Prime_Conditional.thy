theory Inert_Prime_Conditional
  imports Inert_Determinant_Transfer Archimedean_Log_Bound Inert_Prime_Formula
begin

lemma (in green_quadratic_character) green_odd_inert_valuation_log:
  fixes cutoff :: nat
  assumes grid: "P \<subseteq> green_lattice_grid d N"
    and positive: "0 < green_row_gram_determinant d P J R S"
  shows "(\<Sum>p\<in>green_odd_inert_primes chi cutoff.
      2 * green_min_mass R S p * ln (real p))
    \<le> ln (real_of_int (green_row_gram_determinant d P J R S))"
proof -
  let ?D = "green_row_gram_determinant d P J R S"
  let ?I = "green_odd_inert_primes chi cutoff"
  let ?h = "\<lambda>p. 2 * (\<Sum>r<R. \<Sum>s<S. min (r div p) (S-1-s))"
  have bound: "?h p \<le> multiplicity (int p) ?D" if "p \<in> ?I" for p
  proof -
    have odd_inert: "prime p" "odd p" "chi p = -1"
      using that by (auto simp: green_odd_inert_primes_def green_inert_primes_def)
    have "?D \<noteq> 0" using positive by simp
    show ?thesis
      by (rule green_inert_original_paper_valuation[
        OF odd_inert grid \<open>?D \<noteq> 0\<close>])
  qed
  have "(\<Sum>p\<in>?I. real (?h p) * ln (real p)) \<le> ln (real_of_int ?D)"
  proof (rule green_weighted_integer_prime_valuation_log[OF positive])
    show "finite ?I" by simp
    show "prime p" if "p \<in> ?I" for p
      using that by (auto simp: green_odd_inert_primes_def green_inert_primes_def)
    show "?h p \<le> multiplicity (int p) ?D" if "p \<in> ?I" for p
      by (rule bound[OF that])
  qed
  then show ?thesis
    by (simp add: green_min_mass_def algebra_simps)
qed

lemma (in green_quadratic_character) green_odd_inert_weighted_floor:
  fixes cutoff :: nat
  assumes "P \<subseteq> green_lattice_grid d N"
    and "0 < green_row_gram_determinant d P J R S"
  shows "(\<Sum>p\<in>green_odd_inert_primes chi cutoff.
      2 * ln (real p) * real S * green_floor_main_term R p)
    \<le> ln (real_of_int (green_row_gram_determinant d P J R S)) +
      (\<Sum>p\<in>green_odd_inert_primes chi cutoff.
        2 * ln (real p) * green_floor_error R p)"
proof -
  let ?I = "green_odd_inert_primes chi cutoff"
  let ?D = "green_row_gram_determinant d P J R S"
  have prime: "prime p" if "p \<in> ?I" for p
    using that by (auto simp: green_odd_inert_primes_def green_inert_primes_def)
  have ppos: "0 < p" if "p \<in> ?I" for p
    using prime[OF that] prime_gt_1_nat by (simp add: prime_gt_0_nat)
  have weight: "0 \<le> ln (real p)" if "p \<in> ?I" for p
    using prime_gt_1_nat[OF prime[OF that]] by simp
  have valuation:
    "(\<Sum>p\<in>?I. 2 * ln (real p) * green_min_mass R S p) \<le> ln (real_of_int ?D)"
    using green_odd_inert_valuation_log[OF assms, where cutoff=cutoff]
    by (simp add: mult.commute mult.left_commute)
  show ?thesis
    by (rule green_weighted_min_mass_bound[OF _ ppos weight valuation]) simp
qed

lemma (in green_quadratic_character) green_paper_odd_inert_weighted_floor:
  assumes "even cparam" and "2 \<le> cparam"
    and large: "2 * cparam \<le> q ^ (cparam div 2)"
    and "distinct idxs"
      "set idxs = green_lattice_grid d (green_N q cparam) \<times> {..<green_J q cparam}"
  shows "(\<Sum>p\<in>green_odd_inert_primes chi (green_X q cparam).
      2 * ln (real p) * real (green_J q cparam) *
        green_floor_main_term (green_X q cparam) p)
    \<le> (1 / 2 + 11 / cparam) *
      (real (green_X q cparam)) ^ 2 * real (green_J q cparam) *
      ln (real (green_X q cparam)) +
      (\<Sum>p\<in>green_odd_inert_primes chi (green_X q cparam).
        2 * ln (real p) * green_floor_error (green_X q cparam) p)"
proof -
  let ?X = "green_X q cparam"
  let ?J = "green_J q cparam"
  let ?P = "green_lattice_grid d (green_N q cparam)"
  let ?D = "green_row_gram_determinant d ?P ?J ?X ?J"
  let ?I = "green_odd_inert_primes chi ?X"
  have "0 < ?D"
    by (rule green_paper_gram_determinant_positive[OF \<open>even cparam\<close> \<open>2 \<le> cparam\<close> large])
  have "(\<Sum>p\<in>?I. 2 * ln (real p) * real ?J * green_floor_main_term ?X p) \<le>
      ln (real_of_int ?D) + (\<Sum>p\<in>?I. 2 * ln (real p) * green_floor_error ?X p)"
    by (rule green_odd_inert_weighted_floor[
      OF _ \<open>0 < ?D\<close>, where cutoff="?X" and N="green_N q cparam"]) simp
  then show ?thesis using green_paper_gram_archimedean_parameter[OF assms] by linarith
qed

lemma (in green_quadratic_character) green_paper_odd_inert_prime_comparison:
  assumes "even cparam" and "2 \<le> cparam"
    and "2 * cparam \<le> q ^ (cparam div 2)"
    and "distinct idxs"
      "set idxs = green_lattice_grid d (green_N q cparam) \<times> {..<green_J q cparam}"
  shows "real (green_J q cparam) *
      ((real (green_X q cparam))^2 - real (green_X q cparam)) *
      green_odd_inert_prime_weight chi (green_X q cparam)
    \<le> (1 / 2 + 11 / cparam) *
      (real (green_X q cparam))^2 * real (green_J q cparam) *
      ln (real (green_X q cparam)) +
      2 * real (green_J q cparam) * real (green_X q cparam) *
        green_odd_inert_theta chi (green_X q cparam) +
      2 * (real (green_X q cparam))^3 *
        green_odd_inert_inverse_square_weight chi (green_X q cparam)"
  using green_paper_odd_inert_weighted_floor[OF assms]
  by (simp only: green_odd_inert_floor_main_formula green_odd_inert_floor_error_formula; linarith)

lemma (in green_quadratic_character) green_paper_odd_inert_rearranged:
  assumes "even cparam" and "2 \<le> cparam"
    and large: "2 * cparam \<le> q ^ (cparam div 2)"
    and "distinct idxs"
      "set idxs = green_lattice_grid d (green_N q cparam) \<times> {..<green_J q cparam}"
  shows "green_odd_inert_prime_weight chi (green_X q cparam)
    \<le> (1 / 2 + 11 / cparam) * ln (real (green_X q cparam)) +
      green_odd_inert_prime_weight chi (green_X q cparam) /
        real (green_X q cparam) +
      2 * green_odd_inert_theta chi (green_X q cparam) /
        real (green_X q cparam) +
      2 * real (green_X q cparam) / green_J q cparam *
        green_odd_inert_inverse_square_weight chi (green_X q cparam)"
proof -
  let ?X = "green_X q cparam"
  let ?J = "green_J q cparam"
  have "0 < real ?X"
    using green_X_positive[OF char.n] by simp
  have "0 < real ?J" using green_paper_J_positive[OF \<open>even cparam\<close> \<open>2 \<le> cparam\<close> large] by simp
  show ?thesis
    by (rule green_weighted_comparison_rearrange[
      OF \<open>0 < real ?X\<close> \<open>0 < real ?J\<close>
      green_paper_odd_inert_prime_comparison[OF assms]])
qed

lemma (in green_quadratic_character) green_paper_odd_inert_conditional:
  assumes even: "even cparam" and cge: "2 \<le> cparam"
    and large: "2 * cparam \<le> q ^ (cparam div 2)"
    and idxs: "distinct idxs"
      "set idxs = green_lattice_grid d (green_N q cparam) \<times> {..<green_J q cparam}"
    and weight: "green_odd_inert_prime_weight chi (green_X q cparam) \<le>
      ln (real (green_X q cparam)) + 2"
    and theta: "green_odd_inert_theta chi (green_X q cparam) \<le>
      ln 4 * real (green_X q cparam)"
    and error: "green_odd_inert_inverse_square_weight chi (green_X q cparam) \<le>
      2"
  shows "green_odd_inert_prime_weight chi (green_X q cparam) \<le>
    (1 / 2 + 11 / cparam) * ln (real (green_X q cparam)) + 8 * real cparam + 4"
proof -
  let ?X = "green_X q cparam"
  let ?J = "green_J q cparam"
  have "4 \<le> real ?X"
    using green_paper_X_lower_bound[OF even cge large] by linarith
  then have "0 < real ?X" by linarith
  have "0 < real ?J" using green_paper_J_positive[OF even cge large] by simp
  then have ratio: "real ?X / ?J \<le> 2 * real cparam"
    using green_division_floor_ratio[where x="?X" and c=cparam] cge
    by (simp add: green_J_def)
  note rearranged = green_paper_odd_inert_rearranged[OF even cge large idxs]
  have "green_odd_inert_prime_weight chi ?X \<le>
      (1 / 2 + 11 / cparam) * ln (real ?X) +
      (ln (real ?X) + 2) / ?X +
      2 * ln 4 + 4 * real ?X / ?J"
    by (rule green_weighted_comparison_cap[
      OF \<open>0 < real ?X\<close> \<open>0 < real ?J\<close> rearranged weight theta error])
  with \<open>4 \<le> real ?X\<close> ratio show ?thesis by (rule green_weighted_comparison_constant)
qed

lemma (in green_quadratic_character) green_paper_inert_conditional:
  assumes "even cparam" and "2 \<le> cparam"
    and "2 * cparam \<le> q ^ (cparam div 2)"
    and "distinct idxs"
      "set idxs = green_lattice_grid d (green_N q cparam) \<times> {..<green_J q cparam}"
    and "green_odd_inert_prime_weight chi (green_X q cparam) \<le>
      ln (real (green_X q cparam)) + 2"
    and "green_odd_inert_theta chi (green_X q cparam) \<le>
      ln 4 * real (green_X q cparam)"
    and "green_odd_inert_inverse_square_weight chi (green_X q cparam) \<le>
      2"
  shows "green_inert_prime_weight chi (green_X q cparam) \<le>
    (1 / 2 + 11 / cparam) * ln (real (green_X q cparam)) + 8 * real cparam + 5"
  using green_paper_odd_inert_conditional[OF assms]
    green_inert_prime_weight_two_correction[of chi "green_X q cparam"] by linarith

end
