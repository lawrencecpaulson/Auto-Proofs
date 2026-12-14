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
  shows "integral S T = (\<Sum>i\<in>I. integral S (\<lambda>x. \<rho> i x * T x))"
proof -
  have eq: "T x = (\<Sum>i\<in>I. \<rho> i x * T x)" if "x \<in> S" for x
    using partition[OF that]
    by (simp add: sum_distrib_right[symmetric])
  have "integral S T = integral S (\<lambda>x. \<Sum>i\<in>I. \<rho> i x * T x)"
    by (rule integral_cong) (use eq in auto)
  also have "\<dots> = (\<Sum>i\<in>I. integral S (\<lambda>x. \<rho> i x * T x))"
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
  also have "\<dots> = (\<Sum>i\<in>I. \<Sum>j\<in>J. integral S (\<lambda>x. \<rho> i x * \<tau> j x * T x))"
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
proof -
  have "bounded (f ` K)"
    using compact compact_continuous_image compact_imp_bounded continuous by blast
  then obtain B where B: "0 < B" "\<And>x. x \<in> K \<Longrightarrow> norm (f x) \<le> B"
    unfolding bounded_pos by auto
  have "K \<in> sets borel"
    using compact by (auto intro: borel_closed compact_imp_closed)
  have "K \<in> lmeasurable"
    by (rule lmeasurable_compact[OF compact])
  have "(\<lambda>x. indicator K x *\<^sub>R f x) \<in> borel_measurable borel"
    by (rule borel_measurable_continuous_on_indicator[OF \<open>K \<in> sets borel\<close> continuous])
  then have fm_lebesgue: "(\<lambda>x. indicator K x *\<^sub>R f x) \<in> borel_measurable lebesgue"
    by (simp add: measurable_completion)
  have intK: "f absolutely_integrable_on K"
  proof (rule set_integrable_bound)
    show "(\<lambda>_. B) absolutely_integrable_on K"
      using \<open>K \<in> lmeasurable\<close> by simp
    show "set_borel_measurable lebesgue K f"
      using fm_lebesgue by (simp add: set_borel_measurable_def)
    show "AE x in lebesgue. x \<in> K \<longrightarrow> norm (f x) \<le> norm ((\<lambda>_. B) x)"
      using B by (auto intro: always_eventually)
  qed
  have eq: "(\<lambda>x. indicator S x *\<^sub>R f x) = (\<lambda>x. indicator K x *\<^sub>R f x)"
    using \<open>K \<subseteq> S\<close> zero by (metis indicator_scaleR_eq_if subsetD)
  show ?thesis
    using intK unfolding set_integrable_def eq by simp
qed

end
