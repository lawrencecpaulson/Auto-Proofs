theory One_Dimensional_Atlas
  imports Chart_Local One_Dimensional_Chain
begin

lemma halfline_FTC_compact_support_within:
  fixes F f :: "real \<Rightarrow> real"
  assumes deriv: "\<And>t. 0 \<le> t \<Longrightarrow> (F has_vector_derivative f t) (at t within {0..})"
    and cont: "continuous_on {0..} f"
    and support: "compact (closure {t. 0 \<le> t \<and> F t \<noteq> 0})"
  shows "(LINT t : {0..} | lborel. f t) = - F 0"
proof -
  let ?S = "{t. 0 \<le> t \<and> F t \<noteq> 0}"
  have bounded: "bounded (closure ?S)"
    by (rule compact_imp_bounded[OF support])
  obtain R where R: "0 < R"
    and bound: "closure ?S \<subseteq> ball 0 R"
    using bounded_subset_ballD[OF bounded, of 0] by auto
  have zero_F: "F t = 0" if "R \<le> t" for t
  proof (rule ccontr)
    assume "F t \<noteq> 0"
    then have "t \<in> closure ?S"
      using that R closure_subset[of ?S] by auto
    then have "t \<in> ball 0 R"
      using bound by auto
    then show False
      using that by (simp add: dist_real_def)
  qed
  have deriv_box: "(F has_vector_derivative f t) (at t within {0..R})"
    if "t \<in> {0..R}" for t
    by (rule has_vector_derivative_within_subset[OF deriv[of t]]) (use that in auto)
  have cont_box: "continuous_on {0..R} f"
    by (rule continuous_on_subset[OF cont]) auto
  have deriv_tail: "(F has_vector_derivative f t) (at t)" if "R < t" for t
  proof -
    have at: "at t within {0..} = at t"
      by (rule at_within_open_subset[where S="{0<..}"]) (use R that in auto)
    show ?thesis
      using deriv[of t] R that
      by (simp add: at)
  qed
  show ?thesis
    by (rule halfline_FTC_from_coefficient_support[OF less_imp_le[OF R] deriv_box cont_box
        zero_F deriv_tail])
qed

theorem Stokes_one_dimensional_chart_C1:
  fixes F g :: "real \<Rightarrow> real"
  assumes openC: "openin (top_of_set {0::real..}) C"
    and compactK: "compact K"
    and "K \<subseteq> C"
    and zeroF: "\<And>t. t \<in> C \<Longrightarrow> t \<notin> K \<Longrightarrow> F t = 0"
    and deriv: "\<And>t. t \<in> C \<Longrightarrow> (F has_vector_derivative g t) (at t within {0..})"
    and cont: "continuous_on C g"
  shows "(LINT t : C | lborel. g t) =
    finite_boundary_zero_integral ({0::real} \<inter> C) (\<lambda>_. - F 0)"
proof -
  obtain U where openU: "open U"
    and C: "C = {0..} \<inter> U"
    using openC by (auto simp: openin_open)
  have "K \<subseteq> U"
    using \<open>K \<subseteq> C\<close> C by auto
  have "closed K"
    by (rule compact_imp_closed[OF compactK])
  let ?E = "\<lambda>t. if t \<in> U then F t else 0"
  let ?dE = "\<lambda>t. if t \<in> U then g t else 0"
  have zeroU: "F t = 0" if "t \<in> {0..}" "t \<in> U" "t \<notin> K" for t
    by (rule zeroF) (use that C in auto)
  have dE: "(?E has_vector_derivative ?dE t) (at t within {0..})"
    if "0 \<le> t" for t
  proof -
    have "((\<lambda>s. if id s \<in> U then F (id s) else 0) has_vector_derivative
        (if id t \<in> U then g (id t) else 0)) (at t within {0..})"
      by (rule zero_extend_vector_derivative_along
        [where F=F, OF openU \<open>closed K\<close> \<open>K \<subseteq> U\<close> continuous_on_id'])
         (use that deriv C zeroU in auto)
    moreover have "(\<lambda>s. if id s \<in> U then F (id s) else 0) = ?E"
      by (fastforce simp: id_def)
    ultimately show ?thesis
      by fastforce
  qed
  have zero_g: "g t = 0" if "t \<in> C" "t \<notin> K" for t
  proof -
    have "0 \<le> t"
      using that C by auto
    have fun_eq: "(\<lambda>s. F (id s)) = F"
      by (rule ext) (simp add: id_def)
    have raw_deriv: "((\<lambda>s. F (id s)) has_vector_derivative g t) (at t within {0..})"
      using deriv[OF \<open>t \<in> C\<close>] by (simp only: fun_eq)
    show ?thesis
      by (rule vector_derivative_zero_on_relative_open
        [where F=F, OF openU \<open>closed K\<close> continuous_on_id'])
         (use that \<open>0 \<le> t\<close> C zeroU raw_deriv
           at_halfline_not_bot[OF \<open>0 \<le> t\<close>] in auto)
  qed
  have cont_dE: "continuous_on {0..} ?dE"
    by (rule continuous_on_zero_extension_relative[OF openU compactK \<open>K \<subseteq> U\<close>])
       (use cont C zero_g zeroU in auto)
  have "compact (closure {t. 0 \<le> t \<and> ?E t \<noteq> 0})"
  proof -
    have "compact (closure {t. t \<in> {0..} \<and> (if t \<in> U then F t else 0) \<noteq> 0})"
      by (rule compact_support_zero_extension_relative[OF compactK]) (use zeroU in auto)
    then show ?thesis by simp
  qed
  with dE cont_dE have FTC: "(LINT t : {0..} | lborel. ?dE t) = - ?E 0"
    by (rule halfline_FTC_compact_support_within)
  have integral: "(LINT t : {0..} | lborel. ?dE t) = (LINT t : C | lborel. g t)"
    using set_integral_zero_extension[where H="{0..}" and U=U and f=g and M=lborel]
    by (simp add: C)
  have "finite_boundary_zero_integral ({0::real} \<inter> C) (\<lambda>_. - F 0) = - ?E 0"
    by (auto simp: finite_boundary_zero_integral_def C)
  with FTC integral show ?thesis
    by simp
qed

lemma one_dimensional_boundary_partition_sum:
  fixes \<epsilon> :: "'i \<Rightarrow> real"
    and \<sigma> :: "'v \<Rightarrow> real"
    and \<phi> :: "'i \<Rightarrow> 'v \<Rightarrow> real"
    and \<omega> :: "'v \<Rightarrow> real"
  assumes "finite F"
    and "finite B"
    and face_point: "\<And>i. i \<in> F \<Longrightarrow> face i \<Longrightarrow> point i \<in> B"
    and sign: "\<And>i. i \<in> F \<Longrightarrow> face i \<Longrightarrow> \<epsilon> i = \<sigma> (point i)"
    and unity: "\<And>p. p \<in> B \<Longrightarrow> \<omega> p \<noteq> 0 \<Longrightarrow>
        (\<Sum>i\<in>F. if face i \<and> point i = p then \<phi> i p else 0) = 1"
  shows "(\<Sum>i\<in>F. if face i then - \<epsilon> i * \<phi> i (point i) * \<omega> (point i) else 0) =
    finite_boundary_zero_integral B (\<lambda>p. - \<sigma> p * \<omega> p)"
proof -
  let ?weight = "\<lambda>i p. if face i \<and> point i = p then \<phi> i p else 0"
  let ?boundary = "\<lambda>p. - \<sigma> p * \<omega> p"
  let ?term = "\<lambda>i. if face i then - \<epsilon> i * \<phi> i (point i) * \<omega> (point i) else 0"
  have "?term i = (\<Sum>p\<in>B. ?weight i p * ?boundary p)" if "i \<in> F" for i
  proof (cases "face i")
    case True
    have "(\<Sum>p\<in>B. ?weight i p * ?boundary p) =
        (\<Sum>p\<in>B. if point i = p then \<phi> i p * ?boundary p else 0)"
      by (intro sum.cong) (auto simp: True)
    with True face_point[OF that] sign[OF that] show ?thesis
      by (simp add: sum.delta'[OF \<open>finite B\<close>] ac_simps)
  qed simp
  with refl have "(\<Sum>i\<in>F. ?term i) = (\<Sum>i\<in>F. \<Sum>p\<in>B. ?weight i p * ?boundary p)"
    by (rule sum.cong)
  also have "\<dots> = (\<Sum>p\<in>B. (\<Sum>i\<in>F. ?weight i p) * ?boundary p)"
    unfolding sum_distrib_right by (rule sum.swap)
  also have "\<dots> = (\<Sum>p\<in>B. ?boundary p)"
    by (intro sum.cong) (use unity in force)+
  finally show ?thesis by (simp add: finite_boundary_zero_integral_def)
qed

subsection \<open>Gluing a finite atlas\<close>

theorem Stokes_one_dimensional_finite_atlas_gluing:
  fixes \<epsilon> :: "'i \<Rightarrow> real"
    and \<sigma> :: "'v \<Rightarrow> real"
    and \<phi> :: "'i \<Rightarrow> 'v \<Rightarrow> real"
    and \<omega> :: "'v \<Rightarrow> real"
    and G g :: "'i \<Rightarrow> real \<Rightarrow> real"
  assumes "finite F"
    and "finite B"
    and openC: "\<And>i. i \<in> F \<Longrightarrow> openin (top_of_set {0::real..}) (C i)"
    and compactK: "\<And>i. i \<in> F \<Longrightarrow> compact (K i)"
    and KC: "\<And>i. i \<in> F \<Longrightarrow> K i \<subseteq> C i"
    and zeroG: "\<And>i t. i \<in> F \<Longrightarrow> t \<in> C i \<Longrightarrow> t \<notin> K i \<Longrightarrow> G i t = 0"
    and deriv: "\<And>i t. i \<in> F \<Longrightarrow> t \<in> C i \<Longrightarrow>
        (G i has_vector_derivative g i t) (at t within {0..})"
    and cont: "\<And>i. i \<in> F \<Longrightarrow> continuous_on (C i) (g i)"
    and face: "\<And>i. i \<in> F \<Longrightarrow> face i \<longleftrightarrow> 0 \<in> C i"
    and face_point: "\<And>i. i \<in> F \<Longrightarrow> face i \<Longrightarrow> point i \<in> B"
    and boundary_value: "\<And>i. i \<in> F \<Longrightarrow> face i \<Longrightarrow> G i 0 =
        \<phi> i (point i) * \<omega> (point i)"
    and sign: "\<And>i. i \<in> F \<Longrightarrow> face i \<Longrightarrow> \<epsilon> i = \<sigma> (point i)"
    and unity: "\<And>p. p \<in> B \<Longrightarrow> \<omega> p \<noteq> 0 \<Longrightarrow>
        (\<Sum>i\<in>F. if face i \<and> point i = p then \<phi> i p else 0) = 1"
  shows "(\<Sum>i\<in>F. \<epsilon> i * (LINT t : C i | lborel. g i t)) =
    finite_boundary_zero_integral B (\<lambda>p. - \<sigma> p * \<omega> p)"
proof -
  have "(LINT t : C i | lborel. g i t) = (if face i then - G i 0 else 0)"
    if "i \<in> F" for i
  proof -
    have "(LINT t : C i | lborel. g i t) =
        finite_boundary_zero_integral ({0::real} \<inter> C i) (\<lambda>_. - G i 0)"
      by (rule Stokes_one_dimensional_chart_C1
        [OF openC[OF that] compactK[OF that] KC[OF that]
          zeroG[OF that] deriv[OF that] cont[OF that]])
    then show ?thesis
      using face[OF that]
      by (auto simp: finite_boundary_zero_integral_def)
  qed
  with boundary_value have "(\<Sum>i\<in>F. \<epsilon> i * (LINT t : C i | lborel. g i t)) =
      (\<Sum>i\<in>F. if face i then - \<epsilon> i * \<phi> i (point i) * \<omega> (point i) else 0)"
      by (intro sum.cong[OF refl]) (auto simp: algebra_simps)
  then show ?thesis
    using one_dimensional_boundary_partition_sum
        [where F=F and B=B and face=face and
          point=point and \<epsilon>=\<epsilon> and \<sigma>=\<sigma>
          and \<phi>=\<phi> and \<omega>=\<omega>,
          OF \<open>finite F\<close> \<open>finite B\<close> face_point sign unity]
    by simp
qed

end
