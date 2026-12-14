theory Inert_Prime_Bound
  imports Inert_Prime_Conditional Inert_Prime_Analytic
begin

text \<open>Green, Section 6: the weighted inert-prime bound, with an
  explicit conductor threshold and the possible prime 2 included.\<close>

lemma (in green_quadratic_character) green_paper_inert_bound:
  assumes "even cparam" and "2 \<le> cparam"
    and "2 * cparam \<le> q ^ (cparam div 2)"
    and "distinct idxs"
      "set idxs = green_lattice_grid d (green_N q cparam) \<times> {..<green_J q cparam}"
  shows "green_inert_prime_weight chi (green_X q cparam) \<le>
    (1 / 2 + 11 / cparam) * ln (real (green_X q cparam)) + 8 * real cparam + 5"
proof -
  have positive: "1 \<le> green_X q cparam"
    using green_X_positive[OF char.n, of cparam] by simp
  show ?thesis
    by (rule green_paper_inert_conditional[OF assms
      green_odd_inert_prime_weight_bound[OF positive]
      green_odd_inert_theta_bound[OF positive]
      green_odd_inert_inverse_square_weight_bound])
qed

corollary (in green_quadratic_character) green_paper_inert_bound_uniform:
  assumes "even cparam" and "2 \<le> cparam"
    and "2 * cparam \<le> q ^ (cparam div 2)"
  shows "green_inert_prime_weight chi (green_X q cparam) \<le>
    (1 / 2 + 11 / cparam) * ln (real (green_X q cparam)) + 8 * real cparam + 5"
proof -
  let ?I = "green_lattice_grid d (green_N q cparam) \<times> {..<green_J q cparam}"
  have "finite ?I"
    by (simp add: diagonal_grid_def natural_grid_finite)
  then obtain idxs where idxs: "distinct idxs" "set idxs = ?I"
    using finite_distinct_list[OF \<open>finite ?I\<close>] by auto
  show ?thesis by (rule green_paper_inert_bound[OF assms idxs])
qed

corollary (in green_quadratic_character) green_paper_inert_bound_large_conductor:
  assumes "even cparam" and "2 \<le> cparam"
    and "2 * cparam \<le> q"
  shows "green_inert_prime_weight chi (green_X q cparam) \<le>
    (1 / 2 + 11 / cparam) * ln (real (green_X q cparam)) + 8 * real cparam + 5"
proof -
  have "1 \<le> cparam div 2" using \<open>2 \<le> cparam\<close> by simp
  have "q ^ 1 \<le> q ^ (cparam div 2)"
    by (intro power_increasing) (use \<open>1 \<le> cparam div 2\<close> \<open>2 * cparam \<le> q\<close> in auto)
  then have "2 * cparam \<le> q ^ (cparam div 2)"
    using \<open>2 * cparam \<le> q\<close> by simp
  with \<open>even cparam\<close> \<open>2 \<le> cparam\<close> show ?thesis by (rule green_paper_inert_bound_uniform)
qed

corollary (in green_quadratic_character) green_paper_inert_bound_64:
  "green_inert_prime_weight chi (q ^ 64) \<le> 43 * ln (real q) + 517"
proof -
  have "2 \<le> q" using char.n by linarith
  have large: "2 * (64::nat) \<le> q ^ (64 div 2)"
  proof -
    have upper: "2 ^ 32 \<le> q ^ 32"
      by (rule power_mono[OF \<open>2 \<le> q\<close>]) simp
    have "128 \<le> (2::nat) ^ 32" by simp
    show ?thesis using upper \<open>128 \<le> (2::nat) ^ 32\<close> by (simp; linarith)
  qed
  have "green_inert_prime_weight chi (green_X q 64)
      \<le> (1 / 2 + 11 / real (64::nat)) *
        ln (real (green_X q 64)) + 8 * real (64::nat) + 5"
    by (rule green_paper_inert_bound_uniform[OF _ _ large]) simp_all
  then show ?thesis
    by (simp add: green_X_def ln_realpow; linarith)
qed

theorem green_primitive_real_inert_bound:
  assumes character: "primitive_real_dcharacter q chi"
    and parameters: "even cparam" "2 \<le> cparam" "2 * cparam \<le> q"
  shows "green_inert_prime_weight chi (q ^ cparam) \<le>
    (1 / 2 + 11 / cparam) * ln (real (q ^ cparam)) + 8 * real cparam + 5"
proof -
  obtain d where quad: "green_quadratic_character q chi d"
    by (rule primitive_real_character_fundamental_discriminant[OF character])
  interpret Q: green_quadratic_character q chi d by (rule quad)
  show ?thesis
    by (rule Q.green_paper_inert_bound_large_conductor[OF parameters,
      unfolded green_X_def])
qed

theorem green_primitive_real_inert_bound_64:
  assumes "primitive_real_dcharacter q chi"
  shows "green_inert_prime_weight chi (q ^ 64) \<le> 43 * ln (real q) + 517"
proof -
  obtain d where quad: "green_quadratic_character q chi d"
    by (rule primitive_real_character_fundamental_discriminant[OF assms])
  interpret Q: green_quadratic_character q chi d by (rule quad)
  show ?thesis by (rule Q.green_paper_inert_bound_64)
qed

end
