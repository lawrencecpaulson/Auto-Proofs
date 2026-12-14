theory One_Dimensional_Global
  imports One_Dimensional_Partition
begin

subsection \<open>Regularity at the boundary\<close>

lemma halfline_has_vector_derivative_of_local_C1:
  fixes H F :: "real \<Rightarrow> real"
  assumes openC: "openin (top_of_set {0::real..}) C"
    and "t \<in> C"
    and smooth: "Ck_on 1 F U"
    and "t \<in> U"
    and agree: "\<And>s. s \<in> U \<inter> C \<Longrightarrow> H s = F s"
  shows "(H has_vector_derivative
    vector_derivative F (at t)) (at t within {0..})"
proof -
  obtain W where "open W"
    and chart_domain: "C = {0::real..} \<inter> W"
    using openC by (auto simp: openin_open)
  have tH: "t \<in> {0::real..}"
    and "t \<in> W"
    using \<open>t \<in> C\<close> \<open>open W\<close> chart_domain by auto
  have "open U"
    by (rule Ck_on_open[OF smooth])
  have diffF: "F differentiable (at t)"
    using Ck_onD[OF smooth \<open>t \<in> U\<close>]
    by (simp add: Ck_at.simps)
  have derF: "(F has_vector_derivative
      vector_derivative F (at t)) (at t within {0..})"
    by (rule has_vector_derivative_at_within)
       (use diffF in \<open>simp add: vector_derivative_works\<close>)
  have openV: "open (U \<inter> W)"
    using \<open>open U\<close> \<open>open W\<close> by auto
  have "t \<in> U \<inter> W"
    using \<open>t \<in> U\<close> \<open>t \<in> W\<close> by auto
  then obtain d :: real where "0 < d"
    and ball_subset: "ball t d \<subseteq> U \<inter> W"
    using open_contains_ball[THEN iffD1, OF openV] by blast
  show ?thesis
  proof (rule has_vector_derivative_transform_within[OF derF \<open>0 < d\<close> tH])
    fix s
    assume sH: "s \<in> {0..}"
      and "dist s t < d"
    have "s \<in> U \<inter> C"
      using ball_subset sH \<open>dist s t < d\<close> chart_domain
      by (auto simp: dist_commute)
    then show "F s = H s"
      by (simp add: agree)
  qed
qed

lemma halfline_at_within_nontrivial:
  assumes "0 \<le> t"
  shows "at t within {0::real..} \<noteq> bot"
proof -
  have limpt: "t islimpt {t..t+1}"
    by (simp add: islimpt_Icc)
  have "{t..t+1} \<subseteq> {0::real..}"
    using assms by auto
  then have "t islimpt {0::real..}"
    by (rule islimpt_subset[OF limpt])
  then show ?thesis
    by (simp add: trivial_limit_within)
qed

lemma halfline_vector_derivative_of_local_C1:
  fixes H F :: "real \<Rightarrow> real"
  assumes openC: "openin (top_of_set {0::real..}) C"
    and "t \<in> C"
    and "Ck_on 1 F U"
    and "t \<in> U"
    and "\<And>s. s \<in> U \<inter> C \<Longrightarrow> H s = F s"
  shows "vector_derivative H (at t within {0..}) = vector_derivative F (at t)"
proof -
  have "0 \<le> t"
    using \<open>t \<in> C\<close> openC by (auto simp: openin_open)
  then have nontrivial: "at t within {0::real..} \<noteq> bot"
    by (rule halfline_at_within_nontrivial)
  show ?thesis
    by (rule vector_derivative_within[OF nontrivial])
       (rule halfline_has_vector_derivative_of_local_C1
         [OF assms])
qed

lemma halfline_C1_derivative_data:
  fixes H :: "real \<Rightarrow> real"
  assumes openC: "openin (top_of_set {0::real..}) C"
    and local: "\<And>t. t \<in> C \<Longrightarrow> \<exists>U F. Ck_on 1 F U \<and> t \<in> U \<and> (\<forall>s\<in>U \<inter> C. H s = F s)"
  shows "\<exists>g. (\<forall>t\<in>C. (H has_vector_derivative g t) (at t within {0..})) \<and>
    continuous_on C g"
proof -
  let ?g = "\<lambda>t. vector_derivative H (at t within {0..})"
  have der: "(H has_vector_derivative ?g t) (at t within {0..})"
    if tC: "t \<in> C" for t
  proof -
    obtain U F where smooth_F: "Ck_on 1 F U" and "t \<in> U"
      and agrees: "\<forall>s\<in>U \<inter> C. H s = F s"
      using local[OF tC] by blast
    have "(H has_vector_derivative
        vector_derivative F (at t)) (at t within {0..})"
      by (rule halfline_has_vector_derivative_of_local_C1[OF openC tC smooth_F \<open>t \<in> U\<close>])
         (use agrees in auto)
    moreover have "?g t = vector_derivative F (at t)"
      by (rule halfline_vector_derivative_of_local_C1[OF openC tC smooth_F \<open>t \<in> U\<close>])
         (use agrees in auto)
    ultimately show ?thesis by simp
  qed
  have cont: "continuous_on C ?g"
  proof (simp add: continuous_on_eq_continuous_within, intro ballI)
    fix t assume "t \<in> C"
    obtain U F where smooth_F: "Ck_on 1 F U" and "t \<in> U"
      and agrees: "\<forall>s\<in>U \<inter> C. H s = F s"
      using local[OF \<open>t \<in> C\<close>] by blast
    have "open U"
      by (rule Ck_on_open[OF smooth_F])
    then have "Ck_on 1 F U \<longleftrightarrow> F C1_differentiable_on U"
      by (rule Ck_on_1_iff_C1_differentiable_on)
    with smooth_F have "F C1_differentiable_on U"
      by blast
    then have "continuous_on U (\<lambda>s. vector_derivative F (at s))"
      by (simp add: C1_differentiable_on_eq)
    then have cont_at: "continuous (at t within C) (\<lambda>s. vector_derivative F (at s))"
      using \<open>open U\<close> \<open>t \<in> U\<close>
      by (meson continuous_on_eq_continuous_at
        continuous_at_imp_continuous_within)
    obtain d :: real where "0 < d"
      "ball t d \<subseteq> U"
      using open_contains_ball[THEN iffD1, OF \<open>open U\<close>]
        \<open>t \<in> U\<close> by blast
    show "continuous (at t within C) ?g"
    proof (rule continuous_transform_within[OF cont_at \<open>0 < d\<close> \<open>t \<in> C\<close>])
      fix s
      assume "s \<in> C"
        and "dist s t < d"
      have "s \<in> U"
        using \<open>ball t d \<subseteq> U\<close> \<open>dist s t < d\<close>
        by (auto simp: dist_commute)
      show "vector_derivative F (at s) = ?g s"
        using halfline_vector_derivative_of_local_C1
          [OF openC \<open>s \<in> C\<close> smooth_F \<open>s \<in> U\<close>]
          agrees by auto
    qed
  qed
  show ?thesis
    by (rule exI[where x="?g"])
       (use der cont in auto)
qed

context oriented_C1_halfline_atlas
begin

lemma chartwise_C1_halfline_derivative_data:
  assumes "chartwise_C1_scalar f"
    and "i \<in> I"
  shows "\<exists>g. (\<forall>t\<in>C i. ((\<lambda>s. f (from_chart i s))
        has_vector_derivative g t) (at t within {0..})) \<and> continuous_on (C i) g"
proof (rule halfline_C1_derivative_data
    [OF halfline_chart.open_C[OF chart[OF \<open>i \<in> I\<close>]]])
  fix t assume "t \<in> C i"
  have "\<forall>t\<in>C i. \<exists>U F. Ck_on 1 F U \<and> t \<in> U \<and>
      (\<forall>s\<in>U \<inter> C i. F s = f (from_chart i s))"
    using assms
    unfolding chartwise_C1_scalar_def
    by blast
  with \<open>t \<in> C i\<close> have "\<exists>U F. Ck_on 1 F U \<and> t \<in> U \<and>
      (\<forall>s\<in>U \<inter> C i. F s = f (from_chart i s))"
    by blast
  then obtain U F where UF: "Ck_on 1 F U" "t \<in> U"
    "\<forall>s\<in>U \<inter> C i. F s = f (from_chart i s)"
    by blast
  show "\<exists>U F. Ck_on 1 F U \<and> t \<in> U \<and> (\<forall>s\<in>U \<inter> C i. f (from_chart i s) = F s)"
    by (rule exI[where x=U], rule exI[where x=F])
       (use UF in auto)
qed

lemma localized_chart_derivative_data:
  fixes \<omega> \<phi> :: "'a \<Rightarrow> real"
  assumes i: "i \<in> I"
    and "compact K"
    and \<omega>_support: "\<And>p. p \<in> M \<Longrightarrow> p \<notin> K \<Longrightarrow> \<omega> p = 0"
    and "closed L"
    and "L \<subseteq> D i"
    and \<phi>_support: "{p\<in>M. \<phi> p \<noteq> 0} \<subseteq> L"
    and \<omega>_C1: "chartwise_C1_scalar \<omega>"
    and \<phi>_C1: "chartwise_C1_scalar \<phi>"
  obtains Q g where
    "compact Q"
    "Q \<subseteq> C i"
    "\<And>t. t \<in> C i \<Longrightarrow> t \<notin> Q \<Longrightarrow> \<phi> (from_chart i t) * \<omega> (from_chart i t) = 0"
    "\<And>t. t \<in> C i \<Longrightarrow> ((\<lambda>s. \<phi> (from_chart i s) * \<omega> (from_chart i s))
        has_vector_derivative g t) (at t within {0..})"
    "continuous_on (C i) g"
proof -
  let ?Q = "to_chart i ` (K \<inter> L)"
  have KL: "compact (K \<inter> L)"
    by (rule compact_Int_closed[OF \<open>compact K\<close> \<open>closed L\<close>])
  have KLD: "K \<inter> L \<subseteq> D i"
    using \<open>L \<subseteq> D i\<close> by auto
  have to_cont: "continuous_on (D i) (to_chart i)"
    by (rule halfline_chart.chart_continuous[OF chart[OF i]])
  have "compact ?Q"
    by (rule compact_continuous_image)
       (use to_cont KL KLD in
         \<open>auto intro: continuous_on_subset\<close>)
  have "?Q \<subseteq> C i"
    using halfline_chart.chart_image[OF chart[OF i]]
      KLD by auto
  have prod_C1: "chartwise_C1_scalar (\<lambda>p. \<phi> p * \<omega> p)"
    by (rule chartwise_C1_scalar_mult[OF \<phi>_C1 \<omega>_C1])
  obtain g where g:
    "\<forall>t\<in>C i. ((\<lambda>s. \<phi> (from_chart i s) * \<omega> (from_chart i s))
        has_vector_derivative g t) (at t within {0..})"
    "continuous_on (C i) g"
    using chartwise_C1_halfline_derivative_data
      [OF prod_C1 i] by blast
  have zero: "\<phi> (from_chart i t) * \<omega> (from_chart i t) = 0"
    if "t \<in> C i" and "t \<notin> ?Q" for t
  proof (rule ccontr)
    assume nz: "\<phi> (from_chart i t) * \<omega> (from_chart i t) \<noteq> 0"
    have "from_chart i t \<in> D i"
      using halfline_chart.inverse_image
        [OF chart[OF i]] \<open>t \<in> C i\<close> by auto
    then have pM: "from_chart i t \<in> M"
      using domain_subset_carrier[OF i] by auto
    have pK: "from_chart i t \<in> K"
      using \<omega>_support[OF pM] nz by auto
    have pL: "from_chart i t \<in> L"
      using \<phi>_support pM nz by auto
    have eq: "to_chart i (from_chart i t) = t"
      by (rule halfline_chart.from_to[OF chart[OF i] \<open>t \<in> C i\<close>])
    have "to_chart i (from_chart i t) \<in> ?Q"
      using pK pL by auto
    then show False using \<open>t \<notin> ?Q\<close> eq by simp
  qed
  show thesis
    by (rule that[where Q="?Q" and g=g])
       (use \<open>compact ?Q\<close> \<open>?Q \<subseteq> C i\<close> zero g in auto)
qed

end

subsection \<open>Integration of exact forms\<close>

context oriented_C1_halfline_atlas
begin

definition exact_chart_data where
  "exact_chart_data K \<omega> F \<phi> Q g \<longleftrightarrow> finite F \<and> F \<subseteq> I \<and>
    K \<subseteq> (\<Union>i\<in>F. D i) \<and> (\<forall>p\<in>K. (\<Sum>i\<in>F. \<phi> i p) = 1) \<and>
    (\<forall>i\<in>F. \<forall>p\<in>M - D i. \<phi> i p = 0) \<and> (\<forall>i\<in>F. compact (Q i) \<and> Q i \<subseteq> C i \<and>
      (\<forall>t\<in>C i. t \<notin> Q i \<longrightarrow> \<phi> i (from_chart i t) * \<omega> (from_chart i t) = 0) \<and>
      (\<forall>t\<in>C i. ((\<lambda>s. \<phi> i (from_chart i s) * \<omega> (from_chart i s))
          has_vector_derivative g i t) (at t within {0..})) \<and>
      continuous_on (C i) (g i))"

definition exact_chart_value where
  "exact_chart_value F g = (\<Sum>i\<in>F. \<epsilon> i * (LINT t : C i | lborel. g i t))"

theorem compact_support_one_dimensional_stokes:
  fixes \<omega> :: "'a \<Rightarrow> real"
  assumes "compact K"
    and "K \<subseteq> M"
    and support: "\<And>p. p \<in> M \<Longrightarrow> p \<notin> K \<Longrightarrow> \<omega> p = 0"
    and smooth: "chartwise_C1_scalar \<omega>"
  obtains F \<phi> Q g where
    "chartwise_C1_partition K \<phi> F"
    "exact_chart_data K \<omega> F \<phi> Q g"
    "exact_chart_value F g = finite_boundary_zero_integral
        (K \<inter> boundary_carrier) (\<lambda>p. boundary_orientation p * \<omega> p)"
proof -
  obtain \<phi> F where partition: "chartwise_C1_partition K \<phi> F"
    using compact_C1_partition_exists[OF \<open>compact K\<close> \<open>K \<subseteq> M\<close>]
    by blast
  let ?P = "\<lambda>i L. closed L \<and> {p\<in>M. \<phi> i p \<noteq> 0} \<subseteq> L \<and> L \<subseteq> D i"
  from partition have "finite F" "F \<subseteq> I"
    and unity: "\<forall>p\<in>K. (\<Sum>i\<in>F. \<phi> i p) = 1"
    and smooth_weights: "\<forall>i\<in>F. chartwise_C1_scalar (\<phi> i)"
    and local_support: "\<forall>i\<in>F. \<exists>L. ?P i L"
    by (auto simp: chartwise_C1_partition_def)
  obtain L where L: "\<forall>i\<in>F. ?P i (L i)"
    using bchoice[OF local_support] by blast
  let ?G = "\<lambda>i t. \<phi> i (from_chart i t) * \<omega> (from_chart i t)"
  let ?Pdata = "\<lambda>i z. compact (fst z) \<and> fst z \<subseteq> C i \<and>
    (\<forall>t\<in>C i. t \<notin> fst z \<longrightarrow> ?G i t = 0) \<and> (\<forall>t\<in>C i. (?G i has_vector_derivative
        snd z t) (at t within {0..})) \<and> continuous_on (C i) (snd z)"
  have data_ex: "\<forall>i\<in>F. \<exists>z. ?Pdata i z"
  proof (intro ballI)
    fix i assume "i \<in> F"
    with \<open>F \<subseteq> I\<close> have "i \<in> I"
      by auto
    have Li: "?P i (L i)"
      using L \<open>i \<in> F\<close> by auto
    then have "closed (L i)"
      by simp
    have "L i \<subseteq> D i"
      using Li by simp
    have supportLi: "{p\<in>M. \<phi> i p \<noteq> 0} \<subseteq> L i"
      using Li by simp
    have \<phi>_C1: "chartwise_C1_scalar (\<phi> i)"
      using smooth_weights \<open>i \<in> F\<close> by auto
    show "\<exists>z. ?Pdata i z"
    proof (rule localized_chart_derivative_data[OF \<open>i \<in> I\<close> \<open>compact K\<close> support
          \<open>closed (L i)\<close> \<open>L i \<subseteq> D i\<close> supportLi smooth \<phi>_C1])
      fix Q g
      assume q: "compact Q" "Q \<subseteq> C i"
        "\<And>t. t \<in> C i \<Longrightarrow> t \<notin> Q \<Longrightarrow> ?G i t = 0"
        "\<And>t. t \<in> C i \<Longrightarrow> (?G i has_vector_derivative g t) (at t within {0..})"
        "continuous_on (C i) g"
      show "\<exists>z. ?Pdata i z"
        by (rule exI[where x="(Q,g)"])
           (use q in auto)
    qed
  qed
  obtain Z where Z: "\<forall>i\<in>F. ?Pdata i (Z i)"
    using bchoice[OF data_ex] by blast
  let ?Q = "\<lambda>i. fst (Z i)"
  let ?g = "\<lambda>i. snd (Z i)"
  have coverF: "K \<subseteq> (\<Union>i\<in>F. D i)"
  proof
    fix p assume "p \<in> K"
    with \<open>K \<subseteq> M\<close> have "p \<in> M"
      by auto
    have "(\<Sum>i\<in>F. \<phi> i p) = 1"
      using unity \<open>p \<in> K\<close> by auto
    then obtain i where "i \<in> F"
      and "\<phi> i p \<noteq> 0"
      by (metis sum.neutral zero_neq_one)
    have "p \<in> D i"
      using local_support \<open>i \<in> F\<close> \<open>p \<in> M\<close> \<open>\<phi> i p \<noteq> 0\<close> by auto
    with \<open>i \<in> F\<close> show "p \<in> (\<Union>i\<in>F. D i)"
      by auto
  qed
  have eq: "(\<Sum>i\<in>F. \<epsilon> i * (LINT t : C i | lborel. ?g i t)) =
      finite_boundary_zero_integral (K \<inter> boundary_carrier)
        (\<lambda>p. boundary_orientation p * \<omega> p)"
  proof (rule oriented_one_dimensional_finite_atlas_stokes
      [where F=F and K=K and \<phi>=\<phi> and G="?G" and g="?g" and L="?Q"])
    show "finite F" by fact
    show "F \<subseteq> I" by fact
    show "K \<subseteq> (\<Union>i\<in>F. D i)"
      by (rule coverF)
    show "\<And>p. p \<in> M \<Longrightarrow> p \<notin> K \<Longrightarrow> \<omega> p = 0"
      by (rule support)
    show "\<And>p. p \<in> K \<Longrightarrow> (\<Sum>i\<in>F. \<phi> i p) = 1"
      using unity by auto
    show "\<And>i p. i \<in> F \<Longrightarrow> p \<in> M \<Longrightarrow> p \<notin> D i \<Longrightarrow> \<phi> i p = 0"
      using local_support by auto
    show "\<And>i. i \<in> F \<Longrightarrow> compact (?Q i)"
      using Z by auto
    show "\<And>i. i \<in> F \<Longrightarrow> ?Q i \<subseteq> C i"
      using Z by auto
    show "\<And>i t. i \<in> F \<Longrightarrow> t \<in> C i \<Longrightarrow> t \<notin> ?Q i \<Longrightarrow> ?G i t = 0"
      using Z by auto
    show "\<And>i t. i \<in> F \<Longrightarrow> t \<in> C i \<Longrightarrow>
        (?G i has_vector_derivative ?g i t) (at t within {0..})"
      using Z by auto
    show "\<And>i. i \<in> F \<Longrightarrow> continuous_on (C i) (?g i)"
      using Z by auto
    show "\<And>i. i \<in> F \<Longrightarrow> 0 \<in> C i \<Longrightarrow> ?G i 0 =
        \<phi> i (from_chart i 0) * \<omega> (from_chart i 0)"
      by simp
  qed
  have "\<phi> i p = 0"
    if "i \<in> F" and "p \<in> M" and "p \<notin> D i" for i p
    using local_support that by auto
  with partition Z coverF have data: "exact_chart_data K \<omega> F \<phi> ?Q ?g"
    by (auto simp: exact_chart_data_def chartwise_C1_partition_def)
  show thesis
    by (rule that[of \<phi> F ?Q ?g])
      (use partition data eq in \<open>auto simp: exact_chart_value_def\<close>)
qed

theorem exact_chart_data_stokes:
  fixes \<omega> :: "'a \<Rightarrow> real"
  assumes support: "\<And>p. p \<in> M \<Longrightarrow> p \<notin> K \<Longrightarrow> \<omega> p = 0"
    and data: "exact_chart_data K \<omega> F \<phi> Q g"
  shows "exact_chart_value F g = finite_boundary_zero_integral
      (K \<inter> boundary_carrier) (\<lambda>p. boundary_orientation p * \<omega> p)"
  unfolding exact_chart_value_def
proof (rule oriented_one_dimensional_finite_atlas_stokes
    [where F=F and K=K and \<phi>=\<phi> and L=Q and g=g and
      G="\<lambda>i t. \<phi> i (from_chart i t) * \<omega> (from_chart i t)"])
  show "finite F"
    using data by (simp add: exact_chart_data_def)
  show "F \<subseteq> I"
    using data by (simp add: exact_chart_data_def)
  show "K \<subseteq> (\<Union>i\<in>F. D i)"
    using data by (simp add: exact_chart_data_def)
  show "\<And>p. p \<in> M \<Longrightarrow> p \<notin> K \<Longrightarrow> \<omega> p = 0"
    by (rule support)
  show "\<And>p. p \<in> K \<Longrightarrow> (\<Sum>i\<in>F. \<phi> i p) = 1"
    using data by (auto simp: exact_chart_data_def)
  show "\<And>i p. i \<in> F \<Longrightarrow> p \<in> M \<Longrightarrow> p \<notin> D i \<Longrightarrow> \<phi> i p = 0"
    using data by (auto simp: exact_chart_data_def)
  show "\<And>i. i \<in> F \<Longrightarrow> compact (Q i)"
    using data by (auto simp: exact_chart_data_def)
  show "\<And>i. i \<in> F \<Longrightarrow> Q i \<subseteq> C i"
    using data by (auto simp: exact_chart_data_def)
  show "\<And>i t. i \<in> F \<Longrightarrow> t \<in> C i \<Longrightarrow> t \<notin> Q i \<Longrightarrow>
      \<phi> i (from_chart i t) * \<omega> (from_chart i t) = 0"
    using data by (auto simp: exact_chart_data_def)
  show "\<And>i t. i \<in> F \<Longrightarrow> t \<in> C i \<Longrightarrow> ((\<lambda>s. \<phi> i (from_chart i s) * \<omega> (from_chart i s))
      has_vector_derivative g i t) (at t within {0..})"
    using data by (auto simp: exact_chart_data_def)
  show "\<And>i. i \<in> F \<Longrightarrow> continuous_on (C i) (g i)"
    using data by (auto simp: exact_chart_data_def)
  show "\<And>i. i \<in> F \<Longrightarrow> 0 \<in> C i \<Longrightarrow> \<phi> i (from_chart i 0) * \<omega> (from_chart i 0) =
      \<phi> i (from_chart i 0) * \<omega> (from_chart i 0)"
    by simp
qed

corollary exact_chart_value_independent:
  fixes \<omega> :: "'a \<Rightarrow> real"
  assumes support: "\<And>p. p \<in> M \<Longrightarrow> p \<notin> K \<Longrightarrow> \<omega> p = 0"
    and first: "exact_chart_data K \<omega> F \<phi> Q g"
    and second: "exact_chart_data K \<omega> H \<psi> R h"
  shows "exact_chart_value F g = exact_chart_value H h"
  using exact_chart_data_stokes[OF support first]
    exact_chart_data_stokes[OF support second]
  by simp

lemma exact_chart_data_exists:
  fixes \<omega> :: "'a \<Rightarrow> real"
  assumes "compact K"
    and "K \<subseteq> M"
    and "\<And>p. p \<in> M \<Longrightarrow> p \<notin> K \<Longrightarrow> \<omega> p = 0"
    and "chartwise_C1_scalar \<omega>"
  shows "\<exists>F \<phi> Q g. exact_chart_data K \<omega> F \<phi> Q g"
proof (rule compact_support_one_dimensional_stokes
    [OF assms])
  fix F \<phi> Q g
  assume "chartwise_C1_partition K \<phi> F"
    and data: "exact_chart_data K \<omega> F \<phi> Q g"
    and "exact_chart_value F g = finite_boundary_zero_integral
        (K \<inter> boundary_carrier) (\<lambda>p. boundary_orientation p * \<omega> p)"
  show ?thesis using data by blast
qed

definition exact_body_integral where
  "exact_body_integral K \<omega> = (SOME v. \<exists>F \<phi> Q g. exact_chart_data K \<omega> F \<phi> Q g \<and>
    v = exact_chart_value F g)"

lemma exact_body_integral_chart_value:
  fixes \<omega> :: "'a \<Rightarrow> real"
  assumes support: "\<And>p. p \<in> M \<Longrightarrow> p \<notin> K \<Longrightarrow> \<omega> p = 0"
    and data: "exact_chart_data K \<omega> F \<phi> Q g"
  shows "exact_body_integral K \<omega> = exact_chart_value F g"
proof -
  let ?P = "\<lambda>v. \<exists>F \<phi> Q g. exact_chart_data K \<omega> F \<phi> Q g \<and> v =
      exact_chart_value F g"
  have ex: "\<exists>v. ?P v"
    using data by blast
  have "?P (exact_body_integral K \<omega>)"
    unfolding exact_body_integral_def
    by (rule someI_ex[OF ex])
  then obtain H \<psi> R h where other_data: "exact_chart_data K \<omega> H \<psi> R h"
      and other_value: "exact_body_integral K \<omega> = exact_chart_value H h"
    by blast
  show ?thesis
    using other_value
      exact_chart_value_independent
        [OF support other_data data]
    by simp
qed

theorem exact_body_integral_stokes:
  fixes \<omega> :: "'a \<Rightarrow> real"
  assumes "compact K"
    and "K \<subseteq> M"
    and support: "\<And>p. p \<in> M \<Longrightarrow> p \<notin> K \<Longrightarrow> \<omega> p = 0"
    and "chartwise_C1_scalar \<omega>"
  shows "exact_body_integral K \<omega> = finite_boundary_zero_integral
      (K \<inter> boundary_carrier) (\<lambda>p. boundary_orientation p * \<omega> p)"
proof -
  obtain F \<phi> Q g where data: "exact_chart_data K \<omega> F \<phi> Q g"
    using exact_chart_data_exists
      [OF assms] by blast
  show ?thesis
    using exact_body_integral_chart_value
        [OF support data]
      exact_chart_data_stokes[OF support data]
    by simp
qed

corollary exact_body_integral_support_independent:
  fixes \<omega> :: "'a \<Rightarrow> real"
  assumes "compact K"
    and KM: "K \<subseteq> M"
    and supportK: "\<And>p. p \<in> M \<Longrightarrow> p \<notin> K \<Longrightarrow> \<omega> p = 0"
    and "compact L"
    and LM: "L \<subseteq> M"
    and supportL: "\<And>p. p \<in> M \<Longrightarrow> p \<notin> L \<Longrightarrow> \<omega> p = 0"
    and smooth: "chartwise_C1_scalar \<omega>"
  shows "exact_body_integral K \<omega> = exact_body_integral L \<omega>"
proof -
  let ?f = "\<lambda>p. boundary_orientation p * \<omega> p"
  let ?S = "K \<inter> L \<inter> boundary_carrier"
  have finiteK: "finite (K \<inter> boundary_carrier)"
    by (rule compact_boundary_finite[OF \<open>compact K\<close> KM])
  have finiteL: "finite (L \<inter> boundary_carrier)"
    by (rule compact_boundary_finite[OF \<open>compact L\<close> LM])
  have "(\<Sum>p\<in>K \<inter> boundary_carrier. ?f p) = (\<Sum>p\<in>?S. ?f p)"
    by (rule sum.mono_neutral_right[OF finiteK])
       (use supportL KM in auto)
  moreover have "(\<Sum>p\<in>L \<inter> boundary_carrier. ?f p) = (\<Sum>p\<in>?S. ?f p)"
    by (rule sum.mono_neutral_right[OF finiteL])
       (use supportK LM in auto)
  ultimately show ?thesis
    using exact_body_integral_stokes
        [OF \<open>compact K\<close> KM supportK smooth]
      exact_body_integral_stokes
        [OF \<open>compact L\<close> LM supportL smooth]
    by (simp add: finite_boundary_zero_integral_def Int_ac)
qed

corollary exact_body_integral_empty_boundary:
  fixes \<omega> :: "'a \<Rightarrow> real"
  assumes "compact K"
    and "K \<subseteq> M"
    and support: "\<And>p. p \<in> M \<Longrightarrow> p \<notin> K \<Longrightarrow> \<omega> p = 0"
    and smooth: "chartwise_C1_scalar \<omega>"
    and empty: "boundary_carrier = {}"
  shows "exact_body_integral K \<omega> = 0"
  using exact_body_integral_stokes
    [OF \<open>compact K\<close> \<open>K \<subseteq> M\<close> support smooth]
  by (simp add: empty finite_boundary_zero_integral_def)

corollary exact_body_integral_compact_carrier:
  fixes \<omega> :: "'a \<Rightarrow> real"
  assumes "compact M"
    and smooth: "chartwise_C1_scalar \<omega>"
  shows "exact_body_integral M \<omega> =
    finite_boundary_zero_integral boundary_carrier
      (\<lambda>p. boundary_orientation p * \<omega> p)"
proof -
  have eq: "M \<inter> boundary_carrier = boundary_carrier"
    using boundary_subset_carrier by auto
  have support: "\<And>p. p \<in> M \<Longrightarrow> p \<notin> M \<Longrightarrow> \<omega> p = 0"
    by simp
  show ?thesis
    using exact_body_integral_stokes
      [OF \<open>compact M\<close> order_refl support smooth]
    by (simp add: eq)
qed

end

end
