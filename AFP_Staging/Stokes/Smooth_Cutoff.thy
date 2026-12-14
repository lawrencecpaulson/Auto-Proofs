theory Smooth_Cutoff
  imports Stokes_Local "HOL-Analysis.Real_Analytic"
    "HOL-Analysis.Abstract_Topological_Spaces"
begin

lemma Hausdorff_space_top_of_set:
  "Hausdorff_space (top_of_set (M :: 'a::t2_space set))"
proof (rule Hausdorff_space_subtopology)
  show "Hausdorff_space (euclidean :: 'a topology)"
    unfolding Hausdorff_space_def by (simp add: disjnt_def; meson separation_t2)
qed

lemma locally_compact_chart_cover:
  assumes cover: "M \<subseteq> (\<Union>i\<in>I. D i)"
    and openD: "\<And>i. i \<in> I \<Longrightarrow> openin (top_of_set M) (D i)"
    and chart: "\<And>i. i \<in> I \<Longrightarrow> homeomorphism (D i) (C i) (f i) (g i)"
    and loc: "\<And>i. i \<in> I \<Longrightarrow> locally compact (C i)"
  shows "locally_compact_space (top_of_set M)"
proof (unfold locally_compact_space_def, intro ballI)
  fix p
  assume "p \<in> topspace (top_of_set M)"
  with cover obtain i where i: "i \<in> I" "p \<in> D i" by auto
  have "f i p \<in> C i" using homeomorphism_image1[OF chart[OF \<open>i \<in> I\<close>]] i by blast
  then obtain U K where open_U: "openin (top_of_set (C i)) U" and "f i p \<in> U"
    and "compact K" "U \<subseteq> K" "K \<subseteq> C i"
    using loc[OF \<open>i \<in> I\<close>] unfolding locally_def by (meson openin_subtopology_self)
  have "openin (top_of_set (D i)) (g i ` U)"
    by (rule homeomorphism_imp_open_map[OF homeomorphism_symD[OF chart[OF \<open>i \<in> I\<close>]] open_U])
  then have "openin (top_of_set M) (g i ` U)" by (rule openin_trans[OF _ openD[OF \<open>i \<in> I\<close>]])
  moreover have "compact (g i ` K)"
    by (rule compact_continuous_image[OF continuous_on_subset[OF
          homeomorphism_cont2[OF chart[OF \<open>i \<in> I\<close>]] \<open>K \<subseteq> C i\<close>] \<open>compact K\<close>])
  moreover have "g i ` K \<subseteq> M"
    using \<open>K \<subseteq> C i\<close> homeomorphism_image2[OF chart[OF \<open>i \<in> I\<close>]]
      openin_imp_subset[OF openD[OF \<open>i \<in> I\<close>]]
    by blast
  moreover have "p \<in> g i ` U"
    using homeomorphism_apply1[OF chart[OF \<open>i \<in> I\<close>] \<open>p \<in> D i\<close>] \<open>f i p \<in> U\<close> by (metis imageI)
  ultimately show "\<exists>V L. openin (top_of_set M) V \<and> compactin (top_of_set M) L \<and>
      p \<in> V \<and> V \<subseteq> L"
    using image_mono[OF \<open>U \<subseteq> K\<close>, of "g i"] by (auto simp: compactin_subtopology)
qed

lemma compactin_open_compact_collar:
  assumes loc: "locally_compact_space X"
    and haus: "Hausdorff_space X"
    and "compactin X K"
    and "openin X W"
    and "K \<subseteq> W"
  obtains V L where "openin X V" "compactin X L"
    "K \<subseteq> V" "V \<subseteq> L" "L \<subseteq> W"
proof -
  let ?Y = "subtopology X W"
  have hausW: "Hausdorff_space ?Y" by (rule Hausdorff_space_subtopology[OF haus])
  have locW: "locally_compact_space ?Y"
    by (rule locally_compact_space_open_subset[OF disjI1[OF haus] loc \<open>openin X W\<close>])
  have "compactin ?Y K" using \<open>compactin X K\<close> \<open>K \<subseteq> W\<close> by (simp add: compactin_subtopology)
  then obtain V L where "openin ?Y V" "compactin ?Y L" "K \<subseteq> V" "V \<subseteq> L"
    using locally_compact_space_compact_closed_compact[OF disjI1[OF hausW]] locW by blast
  then show thesis using that \<open>openin X W\<close> by (meson compactin_subtopology openin_open_subtopology)
qed

lemma finite_compact_chart_refinement:
  fixes X :: "'a::topological_space topology"
    and D :: "'i \<Rightarrow> 'a set"
  assumes loc: "locally_compact_space X"
    and haus: "Hausdorff_space X"
    and "compactin X K"
    and cover: "K \<subseteq> (\<Union>i\<in>I. D i)"
    and openD: "\<And>i. i \<in> I \<Longrightarrow> openin X (D i)"
  shows "\<exists>F Q. finite F \<and> F \<subseteq> I \<and> K \<subseteq> (\<Union>i\<in>F. Q i) \<and>
    (\<forall>i\<in>F. compactin X (Q i)) \<and> (\<forall>i\<in>F. Q i \<subseteq> D i)"
proof -
  have "\<exists>i V L. i \<in> I \<and> openin X V \<and>
      p \<in> V \<and> compactin X L \<and> V \<subseteq> L \<and> L \<subseteq> D i"
    if "p \<in> K" for p
  proof -
    obtain i where i: "i \<in> I" "p \<in> D i"
      using cover \<open>p \<in> K\<close> by auto
    have "compactin X {p}"
      using compactin_subset_topspace[OF \<open>compactin X K\<close>] \<open>p \<in> K\<close>
      by (intro finite_imp_compactin) auto
    obtain V L where V: "openin X V" "compactin X L"
      "{p} \<subseteq> V" "V \<subseteq> L" "L \<subseteq> D i"
      by (rule compactin_open_compact_collar
        [OF loc haus \<open>compactin X {p}\<close> openD[OF \<open>i \<in> I\<close>]])
         (use \<open>p \<in> D i\<close> in auto)
    show ?thesis using i V by blast
  qed
  then obtain j V L where data: "\<And>p. p \<in> K \<Longrightarrow> j p \<in> I \<and> openin X (V p) \<and> p \<in> V p \<and>
      compactin X (L p) \<and> V p \<subseteq> L p \<and> L p \<subseteq> D (j p)"
    by metis
  then have coverV: "K \<subseteq> \<Union>(V ` K)"
    by auto
  obtain T where "finite T" "T \<subseteq> V ` K"
      and cover_T: "K \<subseteq> \<Union>T"
    using compactinD[OF \<open>compactin X K\<close> _ coverV] data by auto
  obtain P where "P \<subseteq> K" "finite P" and image_P: "V ` P = T"
    using finite_subset_image[OF \<open>finite T\<close> \<open>T \<subseteq> V ` K\<close>] by blast
  let ?F = "j ` P"
  let ?Q = "\<lambda>i. \<Union>p\<in>{p\<in>P. j p = i}. L p"
  have "finite ?F" using \<open>P \<subseteq> K\<close> \<open>finite P\<close> image_P by simp
  have "?F \<subseteq> I" using \<open>P \<subseteq> K\<close> \<open>finite P\<close> image_P data by auto
  have coverQ: "K \<subseteq> (\<Union>i\<in>?F. ?Q i)"
  proof
    fix x
    assume "x \<in> K"
    then obtain p where p: "p \<in> P" "x \<in> V p"
      using cover_T image_P by auto
    have "x \<in> L p"
      using data[of p] \<open>P \<subseteq> K\<close> p by auto
    then show "x \<in> (\<Union>i\<in>?F. ?Q i)"
      using p by blast
  qed
  have compactQ: "compactin X (?Q i)" if "i \<in> ?F" for i
    by (rule compactin_Union)
       (use \<open>P \<subseteq> K\<close> \<open>finite P\<close> image_P data in auto)
  have QD: "?Q i \<subseteq> D i" if "i \<in> ?F" for i
    using \<open>P \<subseteq> K\<close> \<open>finite P\<close> image_P data by auto
  show ?thesis
    apply (rule exI[where x="?F"])
    apply (rule exI[where x="?Q"])
    using \<open>finite ?F\<close> \<open>?F \<subseteq> I\<close> coverQ compactQ QD by auto
qed

definition stokes_smooth_step :: "real \<Rightarrow> real"
  where "stokes_smooth_step t = exp_bump t / (exp_bump t + exp_bump (1 - t))"

lemma stokes_exp_bump_nonnegative:
  "0 \<le> exp_bump t"
  by (simp add: exp_bump_def)

lemma stokes_exp_bump_pos_iff:
  "0 < exp_bump t \<longleftrightarrow> 0 < t"
  by (simp add: exp_bump_def)

lemma stokes_smooth_step_denominator_pos:
  "0 < exp_bump t + exp_bump (1 - t)"
proof (cases "0 < t")
  case True
  then show ?thesis
    using stokes_exp_bump_pos_iff[of t]
      stokes_exp_bump_nonnegative[of "1 - t"]
    by linarith
next
  case False
  then have "0 < 1 - t" by simp
  then show ?thesis
    using stokes_exp_bump_pos_iff[of "1 - t"]
      stokes_exp_bump_nonnegative[of t]
    by linarith
qed

lemma stokes_smooth_step_zero:
  assumes "t \<le> 0"
  shows "stokes_smooth_step t = 0"
  using assms stokes_smooth_step_denominator_pos[of t]
  by (simp add: stokes_smooth_step_def exp_bump_def)

lemma stokes_smooth_step_one:
  assumes "1 \<le> t"
  shows "stokes_smooth_step t = 1"
  using assms stokes_smooth_step_denominator_pos[of t]
  by (simp add: stokes_smooth_step_def exp_bump_def)

lemma stokes_smooth_step_nonnegative:
  "0 \<le> stokes_smooth_step t"
  using stokes_smooth_step_denominator_pos[of t]
    stokes_exp_bump_nonnegative[of t]
  by (simp add: stokes_smooth_step_def)

lemma stokes_smooth_step_le_one:
  "stokes_smooth_step t \<le> 1"
  using stokes_smooth_step_denominator_pos[of t]
    stokes_exp_bump_nonnegative[of t]
    stokes_exp_bump_nonnegative[of "1 - t"]
  by (simp add: stokes_smooth_step_def)

lemma stokes_smooth_step_Ck_on:
  "Ck_on k stokes_smooth_step UNIV"
proof -
  have bump: "Ck_on k exp_bump UNIV"
    by (rule Cinfinity_on_imp_Ck_on[OF exp_bump_Cinfinity])
  have sub: "Ck_on k (\<lambda>t::real. 1 - t) UNIV"
    by (intro Ck_on_sub Ck_on_const Ck_on_id) auto
  have "Ck_on k (\<lambda>t. exp_bump (1 - t)) UNIV"
    by (rule Ck_on_compose[OF bump sub]) auto
  with bump have den: "Ck_on k (\<lambda>t. exp_bump t + exp_bump (1 - t)) UNIV"
    by (rule Ck_on_add)
  have quotient: "Ck_on k (\<lambda>t. exp_bump t /
        (exp_bump t + exp_bump (1 - t))) UNIV"
  proof (rule Ck_on_divide[OF bump den])
    fix t :: real
    assume "t \<in> UNIV"
    show "exp_bump t + exp_bump (1 - t) \<noteq> 0"
      using stokes_smooth_step_denominator_pos[of t] by simp
  qed
  show ?thesis
    unfolding stokes_smooth_step_def
    by (rule quotient)
qed

definition stokes_ball_cutoff :: "'a::euclidean_space \<Rightarrow> real \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  where "stokes_ball_cutoff a r R x =
    stokes_smooth_step ((R\<^sup>2 - (norm (x - a))\<^sup>2) / (R\<^sup>2 - r\<^sup>2))"

lemma stokes_ball_cutoff_Ck_on:
  fixes a :: "'a::euclidean_space"
  assumes "0 \<le> r" and "r < R"
  shows "Ck_on k (stokes_ball_cutoff a r R) UNIV"
proof -
  have den_pos: "0 < R\<^sup>2 - r\<^sup>2"
    using power_strict_mono[OF \<open>r < R\<close> \<open>0 \<le> r\<close>, of 2] by simp
  have "Ck_on k (\<lambda>x::'a. x - a) UNIV"
    by (intro Ck_on_sub Ck_on_id Ck_on_const) auto
  then have norm_sq: "Ck_on k (\<lambda>x::'a. (norm (x - a))\<^sup>2) UNIV"
    by (rule Ck_on_norm_sq)
  have num: "Ck_on k (\<lambda>x::'a. R\<^sup>2 - (norm (x - a))\<^sup>2) UNIV"
    by (intro Ck_on_sub Ck_on_const norm_sq) auto
  have den: "Ck_on k (\<lambda>x::'a. R\<^sup>2 - r\<^sup>2) UNIV"
    by (intro Ck_on_const) auto
  have quot: "Ck_on k (\<lambda>x::'a. (R\<^sup>2 - (norm (x - a))\<^sup>2) / (R\<^sup>2 - r\<^sup>2)) UNIV"
    by (rule Ck_on_divide[OF num den])
       (use den_pos in auto)
  have step: "Ck_on k stokes_smooth_step UNIV"
    by (rule stokes_smooth_step_Ck_on)
  show ?thesis
    unfolding stokes_ball_cutoff_def
    by (rule Ck_on_compose[OF step quot]) auto
qed

lemma stokes_ball_cutoff_one:
  fixes a :: "'a::euclidean_space"
  assumes "0 \<le> r" and "r < R"
    and "x \<in> cball a r"
  shows "stokes_ball_cutoff a r R x = 1"
proof -
  have den_pos: "0 < R\<^sup>2 - r\<^sup>2"
    using power_strict_mono[OF \<open>r < R\<close> \<open>0 \<le> r\<close>, of 2] by simp
  have "norm (x - a) \<le> r"
    using \<open>x \<in> cball a r\<close> by (simp add: dist_norm norm_minus_commute)
  with \<open>0 \<le> r\<close> have "(norm (x - a))\<^sup>2 \<le> r\<^sup>2"
    by (intro power_mono) auto
  with den_pos have "1 \<le> (R\<^sup>2 - (norm (x - a))\<^sup>2) / (R\<^sup>2 - r\<^sup>2)"
    by (simp add: le_divide_eq)
  then show ?thesis
    by (simp add: stokes_ball_cutoff_def stokes_smooth_step_one)
qed

lemma stokes_ball_cutoff_zero:
  fixes a :: "'a::euclidean_space"
  assumes "0 \<le> r" and "r < R"
    and "x \<notin> ball a R"
  shows "stokes_ball_cutoff a r R x = 0"
proof -
  have "0 \<le> R" using \<open>0 \<le> r\<close> \<open>r < R\<close> by simp
  have den_pos: "0 < R\<^sup>2 - r\<^sup>2"
    using power_strict_mono[OF \<open>r < R\<close> \<open>0 \<le> r\<close>, of 2] by simp
  have "R \<le> norm (x - a)"
    using \<open>x \<notin> ball a R\<close> by (simp add: dist_norm norm_minus_commute)
  with \<open>0 \<le> R\<close> have "R\<^sup>2 \<le> (norm (x - a))\<^sup>2"
    by (intro power_mono) auto
  then have "R\<^sup>2 - (norm (x - a))\<^sup>2 \<le> 0"
    by simp
  then show ?thesis
    unfolding stokes_ball_cutoff_def
    using den_pos
    by (intro stokes_smooth_step_zero)
       (simp add: divide_nonpos_pos)
qed

theorem euclidean_smooth_compact_cutoff:
  fixes K W :: "'a::euclidean_space set"
  assumes "compact K"
    and "open W"
    and "K \<subseteq> W"
  obtains f :: "'a \<Rightarrow> real" and L where
    "Ck_on k f UNIV"
    "compact L"
    "L \<subseteq> W"
    "{x. f x \<noteq> 0} \<subseteq> L"
    "\<And>x. x \<in> K \<Longrightarrow> f x = 1"
    "\<And>x. 0 \<le> f x"
    "\<And>x. f x \<le> 1"
proof -
  let ?R = "\<lambda>p. SOME R. 0 < R \<and> cball p R \<subseteq> W"
  have radius: "0 < ?R p \<and> cball p (?R p) \<subseteq> W" if "p \<in> K" for p
  proof -
    have "\<exists>R. 0 < R \<and> cball p R \<subseteq> W"
      using \<open>open W\<close> \<open>K \<subseteq> W\<close> that
      by (auto simp: open_contains_cball)
    then show ?thesis by (rule someI_ex)
  qed
  let ?V = "\<lambda>p. ball p (?R p / 2)"
  let ?L = "\<lambda>p. cball p (?R p)"
  have cover: "K \<subseteq> (\<Union>p\<in>K. ?V p)"
    using radius by auto
  obtain P where "P \<subseteq> K" "finite P"
    and cover_P: "K \<subseteq> (\<Union>p\<in>P. ?V p)"
    by (rule compactE_image[OF \<open>compact K\<close>])
       (use cover in auto)
  let ?B = "\<lambda>p x. stokes_ball_cutoff p (?R p / 2) (?R p) x"
  let ?S = "\<lambda>x. \<Sum>p\<in>P. ?B p x"
  let ?f = "\<lambda>x. stokes_smooth_step (?S x)"
  let ?T = "\<Union>p\<in>P. ?L p"
  have r0: "0 \<le> ?R p / 2" and rR: "?R p / 2 < ?R p" if "p \<in> P" for p
    using radius[of p] \<open>P \<subseteq> K\<close> that by auto
  have B_smooth: "Ck_on k (?B p) UNIV" if "p \<in> P" for p
    by (rule stokes_ball_cutoff_Ck_on[OF r0[OF that] rR[OF that]])
  have S_smooth: "Ck_on k ?S UNIV"
  proof (cases "P = {}")
    case True
    then show ?thesis
      by (simp add: Ck_on_const)
  next
    case False
    show ?thesis
      by (rule Ck_on_sum[OF \<open>finite P\<close> False B_smooth])
  qed
  have f_smooth: "Ck_on k ?f UNIV"
    by (rule Ck_on_compose[OF stokes_smooth_step_Ck_on S_smooth]) auto
  have "compact ?T"
    by (rule compact_Union)
       (use \<open>finite P\<close> in auto)
  have "?T \<subseteq> W"
    using radius \<open>P \<subseteq> K\<close> by auto
  have B_nonneg: "0 \<le> ?B p x" for p x
    unfolding stokes_ball_cutoff_def
    by (rule stokes_smooth_step_nonnegative)
  have S_ge_one: "1 \<le> ?S x" if "x \<in> K" for x
  proof -
    obtain p where p: "p \<in> P" "x \<in> ?V p"
      using cover_P \<open>x \<in> K\<close> by auto
    have "?B p x = 1"
      by (rule stokes_ball_cutoff_one[OF r0[OF \<open>p \<in> P\<close>] rR[OF \<open>p \<in> P\<close>]])
         (use p in auto)
    have "?B p x \<le> ?S x"
      by (rule member_le_sum[OF \<open>p \<in> P\<close> _ \<open>finite P\<close>])
         (use B_nonneg in auto)
    then show ?thesis using \<open>?B p x = 1\<close> by simp
  qed
  have oneK: "?f x = 1" if "x \<in> K" for x
    by (rule stokes_smooth_step_one[OF S_ge_one[OF that]])
  have support: "{x. ?f x \<noteq> 0} \<subseteq> ?T"
  proof
    fix x
    assume x: "x \<in> {x. ?f x \<noteq> 0}"
    have "0 < ?S x"
    proof (rule ccontr)
      assume "\<not> 0 < ?S x"
      then have "?S x \<le> 0" by simp
      then have "?f x = 0"
        by (rule stokes_smooth_step_zero)
      then show False using x by simp
    qed
    have "\<exists>p\<in>P. ?B p x \<noteq> 0"
    proof (rule ccontr)
      assume "\<not> (\<exists>p\<in>P. ?B p x \<noteq> 0)"
      then have "(\<Sum>p\<in>P. ?B p x) = 0"
        by (intro sum.neutral) auto
      then show False using \<open>0 < ?S x\<close> by simp
    qed
    then obtain p where p: "p \<in> P" "?B p x \<noteq> 0"
      by auto
    have "x \<in> ball p (?R p)"
      using p r0[OF \<open>p \<in> P\<close>] rR[OF \<open>p \<in> P\<close>]
        stokes_ball_cutoff_zero[of "?R p / 2" "?R p" x p]
      by blast
    then have "x \<in> ?L p" by auto
    then show "x \<in> ?T"
      using \<open>p \<in> P\<close> by blast
  qed
  have nonneg: "0 \<le> ?f x" for x
    by (rule stokes_smooth_step_nonnegative)
  have le_one: "?f x \<le> 1" for x
    by (rule stokes_smooth_step_le_one)
  show thesis
    by (rule that[where f="?f" and L="?T"])
       (use f_smooth \<open>compact ?T\<close> \<open>?T \<subseteq> W\<close> support oneK
         nonneg le_one in auto)
qed

definition chartwise_C1_scalar_on ::
  "'i set \<Rightarrow> ('i \<Rightarrow> 'e::euclidean_space set) \<Rightarrow>
    ('i \<Rightarrow> 'e \<Rightarrow> 'a) \<Rightarrow> ('a \<Rightarrow> real) \<Rightarrow> bool"
  where "chartwise_C1_scalar_on I C from_chart \<rho> \<longleftrightarrow> (\<forall>j\<in>I. \<forall>x\<in>C j. \<exists>U F.
      Ck_on 1 F U \<and> x \<in> U \<and> (\<forall>y\<in>U \<inter> C j. F y = \<rho> (from_chart j y)))"

lemma chartwise_C1_scalar_on_binary:
  fixes C :: "'i \<Rightarrow> 'e::euclidean_space set"
    and from_chart :: "'i \<Rightarrow> 'e \<Rightarrow> 'a"
    and h :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes a: "chartwise_C1_scalar_on I C from_chart a"
    and b: "chartwise_C1_scalar_on I C from_chart b"
    and closure: "\<And>U (F :: 'e \<Rightarrow> real) G. Ck_on 1 F U \<Longrightarrow>
        Ck_on 1 G U \<Longrightarrow> Ck_on 1 (\<lambda>y. h (F y) (G y)) U"
  shows "chartwise_C1_scalar_on I C from_chart (\<lambda>p. h (a p) (b p))"
proof (unfold chartwise_C1_scalar_on_def, intro ballI)
  fix j x
  assume "j \<in> I" and "x \<in> C j"
  have "\<exists>U F. Ck_on 1 F U \<and> x \<in> U \<and> (\<forall>y\<in>U \<inter> C j. F y = a (from_chart j y))"
    using a \<open>j \<in> I\<close> \<open>x \<in> C j\<close>
    by (auto simp: chartwise_C1_scalar_on_def)
  then obtain U F where smooth_F: "Ck_on 1 F U" and "x \<in> U"
    and F_eq: "\<forall>y\<in>U \<inter> C j. F y = a (from_chart j y)"
    by blast
  have "\<exists>V G. Ck_on 1 G V \<and> x \<in> V \<and> (\<forall>y\<in>V \<inter> C j. G y = b (from_chart j y))"
    using b \<open>j \<in> I\<close> \<open>x \<in> C j\<close>
    by (auto simp: chartwise_C1_scalar_on_def)
  then obtain V G where smooth_G: "Ck_on 1 G V" and "x \<in> V"
    and G_eq: "\<forall>y\<in>V \<inter> C j. G y = b (from_chart j y)"
    by blast
  let ?W = "U \<inter> V"
  have "open ?W"
    by (rule open_Int)
       (use Ck_on_open[OF smooth_F]
         Ck_on_open[OF smooth_G] in auto)
  have FW: "Ck_on 1 F ?W"
    by (rule Ck_on_subset[OF smooth_F \<open>open ?W\<close>]) auto
  have "Ck_on 1 G ?W"
    by (rule Ck_on_subset[OF smooth_G \<open>open ?W\<close>]) auto
  with FW have hW: "Ck_on 1 (\<lambda>y. h (F y) (G y)) ?W"
    by (rule closure)
  have eq: "h (F y) (G y) = h (a (from_chart j y)) (b (from_chart j y))"
    if "y \<in> ?W \<inter> C j" for y
    using F_eq G_eq that by auto
  show "\<exists>U H. Ck_on 1 H U \<and> x \<in> U \<and>
      (\<forall>y\<in>U \<inter> C j. H y = h (a (from_chart j y)) (b (from_chart j y)))"
    by (rule exI[where x="?W"], rule exI[where x="\<lambda>y. h (F y) (G y)"])
       (use hW \<open>x \<in> U\<close> \<open>x \<in> V\<close> eq in auto)
qed

locale scalar_partition_algebra =
  fixes smooth :: "('a::topological_space \<Rightarrow> real) \<Rightarrow> bool"
  assumes smooth_const: "\<And>c. smooth (\<lambda>_. c)"
    and smooth_sub: "\<And>f g. smooth f \<Longrightarrow> smooth g \<Longrightarrow> smooth (\<lambda>p. f p - g p)"
    and smooth_mult: "\<And>f g. smooth f \<Longrightarrow> smooth g \<Longrightarrow> smooth (\<lambda>p. f p * g p)"
begin

lemma finite_C1_partition_from_cutoffs:
  fixes r :: "'i \<Rightarrow> 'a \<Rightarrow> real"
    and X :: "'a set"
  assumes "finite F"
    and "\<And>i. i \<in> F \<Longrightarrow> smooth (r i)"
    and "\<And>i p. i \<in> F \<Longrightarrow> 0 \<le> r i p \<and> r i p \<le> 1"
    and "\<And>i. i \<in> F \<Longrightarrow> continuous_on X (r i)"
  shows "\<exists>\<phi>. (\<forall>i\<in>F. smooth (\<phi> i)) \<and> (\<forall>i\<in>F. continuous_on X (\<phi> i)) \<and>
    (\<forall>i\<in>F. \<forall>p. \<phi> i p \<noteq> 0 \<longrightarrow> r i p \<noteq> 0) \<and> (\<forall>i\<in>F. \<forall>p. 0 \<le> \<phi> i p \<and> \<phi> i p \<le> 1) \<and>
    (\<forall>p. (\<Sum>i\<in>F. \<phi> i p) = 1 - (\<Prod>i\<in>F. (1 - r i p)))"
  using assms
proof (induction F rule: finite_induct)
  case empty
  show ?case
    by (rule exI[where x="\<lambda>i p. 0::real"]) simp
next
  case (insert i F)
  have "smooth (r i)"
    using insert.prems by auto
  have C1F: "\<And>j. j \<in> F \<Longrightarrow> smooth (r j)"
    using insert.prems by auto
  have boundsi: "\<And>p. 0 \<le> r i p \<and> r i p \<le> 1"
    using insert.prems by auto
  have boundsF: "\<And>j p. j \<in> F \<Longrightarrow> 0 \<le> r j p \<and> r j p \<le> 1"
    using insert.prems by auto
  have conti: "continuous_on X (r i)"
    using insert.prems by auto
  have contF: "\<And>j. j \<in> F \<Longrightarrow> continuous_on X (r j)"
    using insert.prems by auto
  obtain \<psi> where \<psi>_smooth: "\<forall>j\<in>F. smooth (\<psi> j)"
    and \<psi>_cont: "\<forall>j\<in>F. continuous_on X (\<psi> j)"
    and \<psi>_support: "\<forall>j\<in>F. \<forall>p. \<psi> j p \<noteq> 0 \<longrightarrow> r j p \<noteq> 0"
    and \<psi>_bounds: "\<forall>j\<in>F. \<forall>p. 0 \<le> \<psi> j p \<and> \<psi> j p \<le> 1"
    and \<psi>_sum: "\<forall>p. (\<Sum>j\<in>F. \<psi> j p) = 1 - (\<Prod>j\<in>F. (1 - r j p))"
    using insert.IH[OF C1F boundsF contF] by blast
  let ?\<phi> = "\<lambda>j p. if j = i then r i p else (1 - r i p) * \<psi> j p"
  have one_minus: "smooth (\<lambda>p. 1 - r i p)"
    by (rule smooth_sub[OF smooth_const \<open>smooth (r i)\<close>])
  have C1_\<phi>: "smooth (?\<phi> j)" if "j \<in> insert i F" for j
  proof (cases "j = i")
    case True
    then show ?thesis using \<open>smooth (r i)\<close> by simp
  next
    case False
    have "j \<in> F" using that False by auto
    with \<psi>_smooth have "smooth (\<psi> j)"
      by auto
    show ?thesis
      using False
      by (simp add: smooth_mult[OF one_minus \<open>smooth (\<psi> j)\<close>])
  qed
  have cont_\<phi>: "continuous_on X (?\<phi> j)" if "j \<in> insert i F" for j
  proof (cases "j = i")
    case True
    then show ?thesis using conti by simp
  next
    case False
    have "j \<in> F" using that False by auto
    with \<psi>_cont have "continuous_on X (\<psi> j)"
      by auto
    with False conti show ?thesis
      by (auto intro!: continuous_intros)
  qed
  have support: "?\<phi> j p \<noteq> 0 \<Longrightarrow> r j p \<noteq> 0" if "j \<in> insert i F" for j p
  proof -
    assume nz: "?\<phi> j p \<noteq> 0"
    show "r j p \<noteq> 0"
    proof (cases "j = i")
      case True
      then show ?thesis using nz by simp
    next
      case False
      have "j \<in> F" using that False by auto
      with \<psi>_support have "\<psi> j p \<noteq> 0 \<Longrightarrow> r j p \<noteq> 0"
        by auto
      with False nz show ?thesis
        by auto
    qed
  qed
  have bounds_\<phi>: "0 \<le> ?\<phi> j p \<and> ?\<phi> j p \<le> 1" if "j \<in> insert i F" for j p
  proof (cases "j = i")
    case True
    then show ?thesis using boundsi by simp
  next
    case False
    have "j \<in> F" using that False by auto
    with \<psi>_bounds have \<psi>_b: "0 \<le> \<psi> j p \<and> \<psi> j p \<le> 1"
      by auto
    have "0 \<le> r i p \<and> r i p \<le> 1"
      by (rule boundsi)
    with False \<psi>_b show ?thesis
      by (simp add: mult_le_one)
  qed
  have formula: "(\<Sum>j\<in>insert i F. ?\<phi> j p) = 1 - (\<Prod>j\<in>insert i F. (1 - r j p))"
    for p
  proof -
    have eqF: "(\<Sum>j\<in>F. ?\<phi> j p) = (\<Sum>j\<in>F. (1 - r i p) * \<psi> j p)"
      by (rule sum.cong)
         (use \<open>i \<notin> F\<close> in auto)
    have IH_eq: "(\<Sum>j\<in>F. \<psi> j p) = 1 - (\<Prod>j\<in>F. (1 - r j p))"
      using \<psi>_sum by auto
    have "(\<Sum>j\<in>insert i F. ?\<phi> j p) = r i p + (1 - r i p) * (\<Sum>j\<in>F. \<psi> j p)"
      using insert.hyps eqF
      by (simp add: sum_distrib_left)
    also have "\<dots> = 1 - (1 - r i p) * (\<Prod>j\<in>F. (1 - r j p))"
      by (simp add: IH_eq algebra_simps)
    also have "\<dots> = 1 - (\<Prod>j\<in>insert i F. (1 - r j p))"
      using insert.hyps by simp
    finally show ?thesis .
  qed
  show ?case
    by (rule exI[where x="?\<phi>"])
       (use C1_\<phi> cont_\<phi> support bounds_\<phi> formula in auto)
qed

lemma finite_C1_chart_partition:
  fixes X :: "'a set" and E :: "'i \<Rightarrow> 'a set"
  assumes "finite F"
    and cover: "K \<subseteq> (\<Union>i\<in>F. Q i)"
    and cutoff: "\<And>i. i \<in> F \<Longrightarrow> \<exists>r L. continuous_on X r \<and>
        smooth r \<and> closed L \<and> {p\<in>X. r p \<noteq> (0::real)} \<subseteq> L \<and>
        L \<subseteq> E i \<and> (\<forall>p\<in>Q i. r p = 1) \<and> (\<forall>p. 0 \<le> r p \<and> r p \<le> 1)"
  obtains \<phi> :: "'i \<Rightarrow> 'a \<Rightarrow> real" where
    "\<And>p. p \<in> K \<Longrightarrow> (\<Sum>i\<in>F. \<phi> i p) = 1"
    "\<And>i. i \<in> F \<Longrightarrow> continuous_on X (\<phi> i)"
    "\<And>i. i \<in> F \<Longrightarrow> smooth (\<phi> i)"
    "\<And>i. i \<in> F \<Longrightarrow> \<exists>L. closed L \<and> {p\<in>X. \<phi> i p \<noteq> 0} \<subseteq> L \<and> L \<subseteq> E i"
    "\<And>i p. i \<in> F \<Longrightarrow> 0 \<le> \<phi> i p \<and> \<phi> i p \<le> 1"
proof -
  let ?P = "\<lambda>i z. continuous_on X (fst z) \<and>
    smooth (fst z) \<and> closed (snd z) \<and> {p\<in>X. fst z p \<noteq> (0::real)} \<subseteq> snd z \<and>
    snd z \<subseteq> E i \<and> (\<forall>p\<in>Q i. fst z p = 1) \<and> (\<forall>p. 0 \<le> fst z p \<and> fst z p \<le> 1)"
  let ?h = "\<lambda>i. SOME z. ?P i z"
  let ?r = "\<lambda>i. fst (?h i)"
  let ?L = "\<lambda>i. snd (?h i)"
  have data: "?P i (?h i)" if "i \<in> F" for i
  proof -
    have "\<exists>z. ?P i z"
      using cutoff[OF that] by auto
    then show ?thesis by (rule someI_ex)
  qed
  have C1r: "smooth (?r i)" if "i \<in> F" for i
    using data[OF that] by simp
  have contr: "continuous_on X (?r i)" if "i \<in> F" for i
    using data[OF that] by simp
  have boundsr: "0 \<le> ?r i p \<and> ?r i p \<le> 1" if "i \<in> F" for i p
    using data[OF that] by simp
  obtain \<phi> where
      \<phi>_smooth: "\<forall>i\<in>F. smooth (\<phi> i)"
    and \<phi>_cont: "\<forall>i\<in>F. continuous_on X (\<phi> i)"
    and \<phi>_support: "\<forall>i\<in>F. \<forall>p. \<phi> i p \<noteq> 0 \<longrightarrow> ?r i p \<noteq> 0"
    and \<phi>_bounds: "\<forall>i\<in>F. \<forall>p. 0 \<le> \<phi> i p \<and> \<phi> i p \<le> 1"
    and \<phi>_sum: "\<forall>p. (\<Sum>i\<in>F. \<phi> i p) = 1 - (\<Prod>i\<in>F. (1 - ?r i p))"
    by (rule exE[OF finite_C1_partition_from_cutoffs
      [where F=F and r="?r" and X=X, OF \<open>finite F\<close> C1r boundsr contr]])
       auto
  have unity: "(\<Sum>i\<in>F. \<phi> i p) = 1" if "p \<in> K" for p
  proof -
    obtain i where "i \<in> F" "p \<in> Q i"
      using cover \<open>p \<in> K\<close> by auto
    have "?r i p = 1"
      using data[OF \<open>i \<in> F\<close>] \<open>p \<in> Q i\<close> by auto
    have "(\<Prod>j\<in>F. (1 - ?r j p)) = 0"
      by (rule prod_zero[OF \<open>finite F\<close>])
         (use \<open>i \<in> F\<close> \<open>?r i p = 1\<close> in auto)
    with \<phi>_sum show ?thesis by auto
  qed
  have local: "\<exists>L. closed L \<and> {p\<in>X. \<phi> i p \<noteq> 0} \<subseteq> L \<and> L \<subseteq> E i"
    if "i \<in> F" for i
  proof -
    have "\<phi> i p \<noteq> 0 \<Longrightarrow> ?r i p \<noteq> 0" for p
      using \<phi>_support that by auto
    moreover have "{p\<in>X. ?r i p \<noteq> 0} \<subseteq> ?L i"
      using data[OF that] by simp
    ultimately have "{p\<in>X. \<phi> i p \<noteq> 0} \<subseteq> ?L i"
      by auto
    then show ?thesis
      using data[OF that] by blast
  qed
  show thesis
    by (rule that[where \<phi>="\<phi>"])
       (use \<phi>_smooth \<phi>_cont \<phi>_bounds unity local in auto)
qed

end

end
