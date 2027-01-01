theory Quantitative_Finish
  imports Complex_Main
begin

text \<open>Green, Section 6 ("Completion of the proof"), after equation
  (6.1): the sum over the second row index is bounded below by
  \<open>S * k - k\<^sup>2\<close>.\<close>

lemma green_min_sum_add_bound:
  fixes S k :: nat
  shows "S * k \<le> k * k + (\<Sum>s<S. min k s)"
proof (induction S)
  case 0
  then show ?case by simp
next
  case (Suc S)
  show ?case
  proof (cases "k \<le> S")
    case True
    with Suc.IH show ?thesis by (simp add: sum.lessThan_Suc; linarith)
  next
    case False
    then show ?thesis
      by (metis mult_le_mono1 not_less_eq_eq trans_le_add1) 
  qed
qed

lemma green_min_sum_lower:
  fixes S k :: nat
  shows "S * k - k * k \<le> (\<Sum>s<S. min k (S - 1 - s))"
  using green_min_sum_add_bound[of S k]
    sum.atLeastLessThan_rev[of "\<lambda>s. min k s" 0 S]
  by (simp add: atLeast0LessThan; arith)

lemma green_double_min_sum_bound:
  fixes R S p :: nat
  shows "S * (\<Sum>r<R. r div p) \<le>
    (\<Sum>r<R. (r div p) * (r div p)) + (\<Sum>r<R. \<Sum>s<S. min (r div p) (S - 1 - s))"
proof -
  have point: "S * (r div p) \<le>
    (r div p) * (r div p) + (\<Sum>s<S. min (r div p) (S - 1 - s))" for r
    using green_min_sum_lower[of S "r div p"] by arith
  have "(\<Sum>r<R. S * (r div p)) \<le>
    (\<Sum>r<R. (r div p) * (r div p) + (\<Sum>s<S. min (r div p) (S - 1 - s)))"
    by (rule sum_mono) (rule point)
  then show ?thesis by (simp add: sum.distrib sum_distrib_left)
qed

lemma green_floor_point_lower:
  fixes r p :: nat
  assumes "0 < p"
  shows "real r / p \<le> real (r div p) + 1"
proof -
  have eq: "real r / p = real (r div p) + real (r mod p) / p"
    by (rule of_nat_of_nat_div_aux)
  have "real (r mod p) / p \<le> 1" using assms by simp
  with eq show ?thesis by linarith
qed

lemma green_floor_sum_lower:
  fixes R p :: nat
  assumes "0 < p"
  shows "(\<Sum>r<R. real r / p) \<le> (\<Sum>r<R. real (r div p)) + real R"
proof -
  have "(\<Sum>r<R. real r / p) \<le> (\<Sum>r<R. real (r div p) + 1)"
    by (rule sum_mono) (use green_floor_point_lower[OF assms] in simp)
  also have "... = (\<Sum>r<R. real (r div p)) + real R"
    by (simp add: sum.distrib)
  finally show ?thesis .
qed

lemma green_floor_square_sum_bound:
  fixes R p :: nat
  assumes "0 < p"
  shows "(\<Sum>r<R. (real (r div p))^2) \<le> real R * (real R / p)^2"
proof -
  have point: "(real (r div p))^2 \<le> (real R / p)^2" if "r < R" for r
  proof -
    have "real (r div p) \<le> real r / p"
      by (rule of_nat_div_le_of_nat)
    also have "... \<le> real R / p"
      using assms that by (intro divide_right_mono) auto
    finally show ?thesis by (intro power_mono) simp_all
  qed
  have "(\<Sum>r<R. (real (r div p))^2) \<le> (\<Sum>r<R. (real R / p)^2)"
    by (rule sum_mono) (use point in simp)
  then show ?thesis by simp
qed

lemma green_real_index_sum:
  "(\<Sum>i<R. real i) = real R * (real R - 1) / 2"
  using double_gauss_sum[of R, where 'a=real]
  by (simp add: atLeast0AtMost algebra_simps flip: lessThan_Suc_atMost; linarith)

lemma green_floor_sum_quadratic:
  fixes R p :: nat
  assumes "0 < p"
  shows "((real R)^2 - real R) / (2 * real p) \<le> (\<Sum>r<R. real (r div p)) + real R"
  using green_floor_sum_lower[OF assms, of R]
  by (simp add: sum_divide_distrib[symmetric] green_real_index_sum power2_eq_square algebra_simps)

lemma green_double_min_sum_real_bound:
  fixes R S p :: nat
  assumes "0 < p"
  shows "real S * (((real R)^2 - real R) / (2 * real p) - real R) \<le>
    (\<Sum>r<R. \<Sum>s<S. real (min (r div p) (S - 1 - s))) + real R * (real R / p)^2"
proof -
  let ?Q = "((real R)^2 - real R) / (2 * real p)"
  let ?F = "(\<Sum>r<R. real (r div p))"
  let ?M = "(\<Sum>r<R. \<Sum>s<S. real (min (r div p) (S - 1 - s)))"
  let ?E = "(\<Sum>r<R. (real (r div p))^2)"
  have base: "real S * ?F \<le> ?E + ?M"
    using of_nat_mono[OF green_double_min_sum_bound]
    by (simp add: power2_eq_square)
  have floor: "?Q \<le> ?F + real R"
    by (rule green_floor_sum_quadratic[OF assms])
  have "real S * (?Q - real R) \<le> real S * ?F"
    by (simp add: diff_le_eq floor ordered_comm_semiring_class.comm_mult_left_mono)
  moreover have "?E \<le> real R * (real R / p)^2"
    by (rule green_floor_square_sum_bound[OF assms])
  ultimately show ?thesis using base by linarith
qed

text \<open>In Green's application, the weight below is \<open>log p\<close> and
  the finite set consists of the inert primes up to \<open>X\<close>.\<close>

definition green_min_mass :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "green_min_mass R S p \<equiv> (\<Sum>r<R. \<Sum>s<S. real (min (r div p) (S - 1 - s)))"

definition green_floor_main_term :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "green_floor_main_term R p \<equiv> ((real R)^2 - real R) / (2 * real p) - real R"

definition green_floor_error :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "green_floor_error R p \<equiv> real R * (real R / p)^2"

lemma green_weighted_min_mass_bound:
  fixes P :: "nat set" and w :: "nat \<Rightarrow> real"
  assumes "finite P"
    and positive: "\<And>p. p \<in> P \<Longrightarrow> 0 < p"
    and weight: "\<And>p. p \<in> P \<Longrightarrow> 0 \<le> w p"
    and valuation: "(\<Sum>p\<in>P. 2 * w p * green_min_mass R S p) \<le> H"
  shows "(\<Sum>p\<in>P. 2 * w p * real S * green_floor_main_term R p) \<le>
    H + (\<Sum>p\<in>P. 2 * w p * green_floor_error R p)"
proof -
  have point: "2 * w p * real S * green_floor_main_term R p \<le>
    2 * w p * green_min_mass R S p + 2 * w p * green_floor_error R p"
    if "p \<in> P" for p
  proof -
    have b: "real S * green_floor_main_term R p \<le>
      green_min_mass R S p + green_floor_error R p"
      using green_double_min_sum_real_bound[OF positive[OF that]]
      by (simp add: green_min_mass_def green_floor_main_term_def green_floor_error_def)
    have "(2 * w p) * (real S * green_floor_main_term R p) \<le>
          (2 * w p) * (green_min_mass R S p + green_floor_error R p)"
      using b mult_left_mono that weight by auto
    then show ?thesis by (simp add: algebra_simps)
  qed
  have "(\<Sum>p\<in>P. 2 * w p * real S * green_floor_main_term R p) \<le>
        (\<Sum>p\<in>P. 2 * w p * green_min_mass R S p) +
        (\<Sum>p\<in>P. 2 * w p * green_floor_error R p)"
    using point by (metis (mono_tags, lifting) sum.distrib sum_mono)
  also have "... \<le> H + (\<Sum>p\<in>P. 2 * w p * green_floor_error R p)"
    using valuation by simp
  finally show ?thesis .
qed

end
