theory Oriented_Integration
  imports Block_Determinant
begin

theorem oriented_integral_change_of_variables:
  fixes g :: "'e::euclidean_space \<Rightarrow> 'e"
    and T :: "'e \<Rightarrow> real"
  assumes measurable: "S \<in> sets lebesgue"
    and dg: "\<And>x. x \<in> S \<Longrightarrow> g differentiable (at x)"
    and "inj_on g S"
    and positive: "\<And>x. x \<in> S \<Longrightarrow> 0 < eucl.det (frechet_derivative g (at x))"
    and integrable: "T absolutely_integrable_on (g ` S)"
  shows "integral (g ` S) T = integral S (pull_top g T)"
proof -
  let ?J = "\<lambda>x. \<bar>eucl.det (frechet_derivative g (at x))\<bar> *\<^sub>R T (g x)"
  have "integral (g ` S) T = integral S ?J"
  proof (intro \<open>inj_on g S\<close> measurable integral_change_of_variables)
    show "(g has_derivative frechet_derivative g (at x)) (at x within S)"
      if "x \<in> S" for x
      using dg frechet_derivative_works has_derivative_at_withinI that by blast
  qed (use integrable in blast)
  also have "\<dots> = integral S (pull_top g T)"
    by (rule integral_cong) (simp add: pull_top_def abs_of_pos positive)
  finally show ?thesis .
qed

corollary oriented_chart_overlap_integral:
  fixes g :: "'e::euclidean_space \<Rightarrow> 'e"
    and \<alpha> \<beta> :: "'e \<Rightarrow> real"
  assumes measurable: "S \<in> sets lebesgue"
    and dg: "\<And>x. x \<in> S \<Longrightarrow> g differentiable (at x)"
    and "inj_on g S"
    and positive: "\<And>x. x \<in> S \<Longrightarrow> 0 < eucl.det (frechet_derivative g (at x))"
    and integrable: "\<beta> absolutely_integrable_on (g ` S)"
    and compatible: "\<And>x. x \<in> S \<Longrightarrow> \<alpha> x = pull_top g \<beta> x"
  shows "integral S \<alpha> = integral (g ` S) \<beta>"
proof -
  have change: "integral (g ` S) \<beta> = integral S (pull_top g \<beta>)"
    by (rule oriented_integral_change_of_variables[OF measurable dg \<open>inj_on g S\<close> positive integrable])
  have "integral S \<alpha> = integral S (pull_top g \<beta>)"
    by (rule integral_cong) (use compatible in auto)
  with change show ?thesis by simp
qed

lemma integral_finite_partition:
  fixes T :: "'a::euclidean_space \<Rightarrow> real"
  assumes "finite I"
    and partition: "\<And>x. x \<in> S \<Longrightarrow> (\<Sum>i\<in>I. \<rho> i x) = 1"
    and integrable: "\<And>i. i \<in> I \<Longrightarrow> (\<lambda>x. \<rho> i x * T x) integrable_on S"
  shows "integral S T = (\<Sum>i\<in>I. integral S (\<lambda>x. \<rho> i x * T x))" (is "_ = ?rhs")
proof -
  have eq: "T x = (\<Sum>i\<in>I. \<rho> i x * T x)" if "x \<in> S" for x
    using partition[OF that]
    by (simp add: sum_distrib_right[symmetric])
  have "integral S T = integral S (\<lambda>x. \<Sum>i\<in>I. \<rho> i x * T x)"
    by (rule integral_cong) (use eq in auto)
  also have "\<dots> = ?rhs"
    by (rule integral_sum[OF \<open>finite I\<close> integrable])
  finally show ?thesis .
qed

lemma integral_common_refinement:
  fixes T :: "'a::euclidean_space \<Rightarrow> real"
    and \<rho> :: "'i \<Rightarrow> 'a \<Rightarrow> real"
    and \<tau> :: "'j \<Rightarrow> 'a \<Rightarrow> real"
  assumes "finite I" and "finite J"
    and \<rho>: "\<And>x. x \<in> S \<Longrightarrow> (\<Sum>i\<in>I. \<rho> i x) = 1"
    and \<tau>: "\<And>x. x \<in> S \<Longrightarrow> (\<Sum>j\<in>J. \<tau> j x) = 1"
    and integrable: "\<And>i j. i \<in> I \<Longrightarrow> j \<in> J \<Longrightarrow> (\<lambda>x. \<rho> i x * \<tau> j x * T x) integrable_on S"
  shows "integral S T = (\<Sum>i\<in>I. \<Sum>j\<in>J. integral S (\<lambda>x. \<rho> i x * \<tau> j x * T x))"
    (is "_ = ?rhs")
proof -
  have partition: "(\<Sum>ij\<in>I \<times> J. \<rho> (fst ij) x * \<tau> (snd ij) x) = 1"
    if "x \<in> S" for x
  proof -
    have "(\<Sum>ij\<in>I \<times> J. \<rho> (fst ij) x * \<tau> (snd ij) x) = (\<Sum>i\<in>I. \<Sum>j\<in>J. \<rho> i x * \<tau> j x)"
      by (simp add: case_prod_unfold sum.cartesian_product)
    also have "\<dots> = (\<Sum>i\<in>I. \<rho> i x) * (\<Sum>j\<in>J. \<tau> j x)"
      by (rule sum_product[symmetric])
    also have "\<dots> = 1" using \<rho>[OF that] \<tau>[OF that] by simp
    finally show ?thesis .
  qed
  have int: "\<And>ij. ij \<in> I \<times> J \<Longrightarrow> (\<lambda>x. (\<rho> (fst ij) x * \<tau> (snd ij) x) * T x) integrable_on S"
    using integrable by auto
  have "integral S T = (\<Sum>ij\<in>I \<times> J. integral S (\<lambda>x. (\<rho> (fst ij) x * \<tau> (snd ij) x) * T x))"
    by (rule integral_finite_partition[OF finite_cartesian_product[OF \<open>finite I\<close> \<open>finite J\<close>]
        partition int])
  also have "\<dots> = ?rhs"
    by (simp add: case_prod_beta' sum.cartesian_product)
  finally show ?thesis .
qed

lemma absolutely_integrable_compact_support:
  fixes f :: "'a::euclidean_space \<Rightarrow> real"
  assumes compact: "compact K"
    and continuous: "continuous_on K f"
    and "K \<subseteq> S"
    and zero: "\<And>x. x \<in> S \<Longrightarrow> x \<notin> K \<Longrightarrow> f x = 0"
  shows "f absolutely_integrable_on S"
  using set_integrable_continuous_compact_support[OF compact \<open>K \<subseteq> S\<close> continuous zero]
  by (rule set_integrable_lborel_imp_lebesgue)

end
