theory Stokes_Local
  imports "HOL-Analysis.Interval_Integral"
    "HOL-Analysis.Topology_Euclidean_Space"
    "HOL-Analysis.Higher_Differentiability_Multi"
begin

text \<open>
  The normal-coordinate fundamental theorem of calculus is the analytic
  starting point for the local half-space Stokes theorem.  The first lemma
  records its slice form without choosing a tangential coordinate type.
\<close>

lemma normal_slice_FTC:
  fixes F f :: "real \<Rightarrow> 'a \<Rightarrow> real"
  assumes ab: "a \<le> b"
    and deriv: "\<And>y t. y \<in> C \<Longrightarrow> t \<in> {a..b} \<Longrightarrow>
      ((\<lambda>s. F s y) has_vector_derivative f t y) (at t within {a..b})"
    and cont: "\<And>y. y \<in> C \<Longrightarrow> continuous_on {a..b} (\<lambda>t. f t y)"
  shows "\<And>y. y \<in> C \<Longrightarrow> (LINT t : {a..b} | lborel. f t y) = F b y - F a y"
proof -
  fix y assume y: "y \<in> C"
  show "(LINT t : {a..b} | lborel. f t y) = F b y - F a y"
    unfolding set_lebesgue_integral_def
    by (rule integral_FTC_atLeastAtMost[OF ab]) (use deriv[OF y] cont[OF y] in auto)
qed

text \<open>
  Fubini integrates the one-dimensional identity over tangential
  coordinates.  The integrability premise is separate from the slice
  regularity premises, so this lemma applies beyond rectangular boxes.
\<close>

lemma normal_slice_FTC_integral:
  fixes F f :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
  assumes ab: "a \<le> b"
    and deriv: "\<And>y t. y \<in> C \<Longrightarrow> t \<in> {a..b} \<Longrightarrow>
      ((\<lambda>s. F s y) has_vector_derivative f t y) (at t within {a..b})"
    and cont: "\<And>y. y \<in> C \<Longrightarrow> continuous_on {a..b} (\<lambda>t. f t y)"
    and int: "set_integrable lborel ({a..b} \<times> C) (case_prod f)"
  shows "(LINT p : {a..b} \<times> C | lborel. case_prod f p) =
         (LINT y : C | lborel. F b y - F a y)"
proof -
  let ?h = "\<lambda>(t,y). indicator ({a..b} \<times> C) (t,y) *\<^sub>R f t y"
  have intp: "integrable (lborel \<Otimes>\<^sub>M lborel) ?h"
    using int unfolding set_integrable_def by (simp add: lborel_prod split_def)
  have inner: "\<And>y. (\<integral>t. ?h (t,y) \<partial>lborel) = indicator C y *\<^sub>R (F b y - F a y)"
  proof -
    fix y
    show "(\<integral>t. ?h (t,y) \<partial>lborel) = indicator C y *\<^sub>R (F b y - F a y)"
    proof (cases "y \<in> C")
      case True
      have "(\<integral>t. ?h (t,y) \<partial>lborel) = (LINT t : {a..b} | lborel. f t y)"
        unfolding set_lebesgue_integral_def
        by (rule Bochner_Integration.integral_cong)
           (auto simp: indicator_def True)
      also have "\<dots> = F b y - F a y"
        by (rule normal_slice_FTC[OF ab deriv cont True])
      finally show ?thesis using True by simp
    qed (simp add: indicator_def)
  qed
  have "(LINT p : {a..b} \<times> C | lborel. case_prod f p) =
      (\<integral>y. \<integral>t. ?h (t,y) \<partial>lborel \<partial>lborel)"
    using lborel_pair.integral_snd[OF intp]
    by (simp add: set_lebesgue_integral_def lborel_prod split_def)
  also have "\<dots> = (LINT y : C | lborel. F b y - F a y)"
    unfolding set_lebesgue_integral_def
    by (rule Bochner_Integration.integral_cong) (use inner in auto)
  finally show ?thesis .
qed

text \<open>
  The same argument can integrate in the second coordinate.  This
  version will make tangential derivatives disappear when both
  tangential face values vanish.
\<close>

lemma second_slice_FTC_integral:
  fixes F f :: "'a::euclidean_space \<Rightarrow> real \<Rightarrow> real"
  assumes ab: "a \<le> b"
    and deriv: "\<And>x t. x \<in> C \<Longrightarrow> t \<in> {a..b} \<Longrightarrow>
      ((\<lambda>s. F x s) has_vector_derivative f x t) (at t within {a..b})"
    and cont: "\<And>x. x \<in> C \<Longrightarrow> continuous_on {a..b} (f x)"
    and int: "set_integrable lborel (C \<times> {a..b}) (case_prod f)"
  shows "(LINT p : C \<times> {a..b} | lborel. case_prod f p) =
    (LINT x : C | lborel. F x b - F x a)"
proof -
  let ?h = "\<lambda>(x,t). indicator (C \<times> {a..b}) (x,t) *\<^sub>R f x t"
  have intp: "integrable (lborel \<Otimes>\<^sub>M lborel) ?h"
    using int unfolding set_integrable_def by (simp add: lborel_prod split_def)
  have inner: "\<And>x. (\<integral>t. ?h (x,t) \<partial>lborel) = indicator C x *\<^sub>R (F x b - F x a)"
  proof -
    fix x
    show "(\<integral>t. ?h (x,t) \<partial>lborel) = indicator C x *\<^sub>R (F x b - F x a)"
    proof (cases "x \<in> C")
      case True
      have "(\<integral>t. ?h (x,t) \<partial>lborel) = (LINT t : {a..b} | lborel. f x t)"
        unfolding set_lebesgue_integral_def
        by (rule Bochner_Integration.integral_cong)
           (auto simp: indicator_def True)
      also have "\<dots> = F x b - F x a"
        unfolding set_lebesgue_integral_def
        by (rule integral_FTC_atLeastAtMost[OF ab])
           (use deriv[OF True] cont[OF True] in auto)
      finally show ?thesis using True by simp
    qed (simp add: indicator_def)
  qed
  have "(LINT p : C \<times> {a..b} | lborel. case_prod f p) =
      (\<integral>x. \<integral>t. ?h (x,t) \<partial>lborel \<partial>lborel)"
    using lborel_pair.integral_fst[OF intp]
    by (simp add: set_lebesgue_integral_def lborel_prod split_def)
  also have "\<dots> = (LINT x : C | lborel. F x b - F x a)"
    unfolding set_lebesgue_integral_def
    by (rule Bochner_Integration.integral_cong) (use inner in auto)
  finally show ?thesis .
qed

lemma second_slice_FTC_zero:
  fixes F f :: "'a::euclidean_space \<Rightarrow> real \<Rightarrow> real"
  assumes ab: "a \<le> b"
    and deriv: "\<And>x t. x \<in> C \<Longrightarrow> t \<in> {a..b} \<Longrightarrow>
      ((\<lambda>s. F x s) has_vector_derivative f x t) (at t within {a..b})"
    and cont: "\<And>x. x \<in> C \<Longrightarrow> continuous_on {a..b} (f x)"
    and int: "set_integrable lborel (C \<times> {a..b}) (case_prod f)"
    and faces_zero: "\<And>x. x \<in> C \<Longrightarrow> F x a = 0 \<and> F x b = 0"
  shows "(LINT p : C \<times> {a..b} | lborel. case_prod f p) = 0" (is "?LINT = 0")
proof -
  have "?LINT = (LINT x : C | lborel. F x b - F x a)"
    by (rule second_slice_FTC_integral[OF ab deriv cont int])
  also have "\<dots> = 0"
  proof -
    have "(\<lambda>x. indicator C x *\<^sub>R (F x b - F x a)) = (\<lambda>x. 0)"
      by (auto simp: indicator_def faces_zero)
    then show ?thesis by (simp add: set_lebesgue_integral_def)
  qed
  finally show ?thesis .
qed

text \<open>
  For the orientation dt \<and> dy, a one-form P dt + Q dy would
  need a different coefficient order.  Here P multiplies dy and Q
  multiplies dt, so d(P dy + Q dt) has coefficient
  partial_t P - partial_y Q.
\<close>

theorem Stokes_box_2D:
  fixes P Q P_t Q_y :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes ab: "a \<le> b" and cd: "c \<le> d"
    and deriv_P: "\<And>y t. y \<in> {c..d} \<Longrightarrow> t \<in> {a..b} \<Longrightarrow>
      ((\<lambda>s. P s y) has_vector_derivative P_t t y) (at t within {a..b})"
    and cont_P: "\<And>y. y \<in> {c..d} \<Longrightarrow> continuous_on {a..b} (\<lambda>t. P_t t y)"
    and int_P: "set_integrable lborel ({a..b} \<times> {c..d}) (case_prod P_t)"
    and deriv_Q: "\<And>t y. t \<in> {a..b} \<Longrightarrow> y \<in> {c..d} \<Longrightarrow>
      ((\<lambda>s. Q t s) has_vector_derivative Q_y t y) (at y within {c..d})"
    and cont_Q: "\<And>t. t \<in> {a..b} \<Longrightarrow> continuous_on {c..d} (Q_y t)"
    and int_Q: "set_integrable lborel ({a..b} \<times> {c..d}) (case_prod Q_y)"
  shows "(LINT p : {a..b} \<times> {c..d} | lborel.
      case_prod (\<lambda>t y. P_t t y - Q_y t y) p) =
    (LINT y : {c..d} | lborel. P b y - P a y) -
    (LINT t : {a..b} | lborel. Q t d - Q t c)"
proof -
  have split: "(LINT p : {a..b} \<times> {c..d} | lborel.
      case_prod (\<lambda>t y. P_t t y - Q_y t y) p) =
    (LINT p : {a..b} \<times> {c..d} | lborel. case_prod P_t p) -
    (LINT p : {a..b} \<times> {c..d} | lborel. case_prod Q_y p)"
    using int_P int_Q
    by (simp add: set_lebesgue_integral_def set_integrable_def algebra_simps split_def)
  have normal: "(LINT p : {a..b} \<times> {c..d} | lborel. case_prod P_t p) =
      (LINT y : {c..d} | lborel. P b y - P a y)"
    by (rule normal_slice_FTC_integral[OF ab deriv_P cont_P int_P])
  have tangential: "(LINT p : {a..b} \<times> {c..d} | lborel. case_prod Q_y p) =
      (LINT t : {a..b} | lborel. Q t d - Q t c)"
    by (rule second_slice_FTC_integral[OF cd deriv_Q cont_Q int_Q])
  show ?thesis using split normal tangential by simp
qed

lemma frechet_derivative_along_line:
  fixes F :: "'a::real_normed_vector \<Rightarrow> 'b::real_normed_vector"
    and l :: "real \<Rightarrow> 'a"
  assumes dF: "F differentiable (at (l s))"
    and dl: "(l has_vector_derivative v) (at s)"
  shows "((\<lambda>u. F (l u)) has_vector_derivative
      frechet_derivative F (at (l s)) v) (at s)"
proof -
  let ?D = "frechet_derivative F (at (l s))"
  have comp: "((F \<circ> l) has_derivative (?D \<circ> (\<lambda>r. r *\<^sub>R v))) (at s)"
    using dl dF diff_chain_at frechet_derivative_works has_vector_derivative_def by blast
  have eq: "(?D \<circ> (\<lambda>r. r *\<^sub>R v)) = (\<lambda>r. r *\<^sub>R ?D v)"
    by (force simp: linear.scaleR[OF linear_frechet_derivative[OF dF]])
  show ?thesis
    using comp unfolding eq by (simp add: comp_def has_vector_derivative_def)
qed

text \<open>The counterclockwise Green formula on a rectangle.  Its
  coefficient field is \<open>P dx + Q dy\<close>; the four terms below
  traverse the bottom, right, top, and left edges in that order.\<close>

theorem Green_rectangle_four_edges:
  fixes P Q P_y Q_x :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes ab: "a \<le> b" and cd: "c \<le> d"
    and deriv_Q: "\<And>y x. y \<in> {c..d} \<Longrightarrow> x \<in> {a..b} \<Longrightarrow>
      ((\<lambda>s. Q s y) has_vector_derivative Q_x x y) (at x within {a..b})"
    and cont_Q_x: "\<And>y. y \<in> {c..d} \<Longrightarrow>
      continuous_on {a..b} (\<lambda>x. Q_x x y)"
    and int_Q_x: "set_integrable lborel ({a..b} \<times> {c..d}) (case_prod Q_x)"
    and deriv_P: "\<And>x y. x \<in> {a..b} \<Longrightarrow> y \<in> {c..d} \<Longrightarrow>
      ((\<lambda>s. P x s) has_vector_derivative P_y x y) (at y within {c..d})"
    and cont_P_y: "\<And>x. x \<in> {a..b} \<Longrightarrow> continuous_on {c..d} (P_y x)"
    and int_P_y: "set_integrable lborel ({a..b} \<times> {c..d}) (case_prod P_y)"
    and int_P_bottom: "set_integrable lborel {a..b} (\<lambda>x. P x c)"
    and int_P_top: "set_integrable lborel {a..b} (\<lambda>x. P x d)"
    and int_Q_right: "set_integrable lborel {c..d} (\<lambda>y. Q b y)"
    and int_Q_left: "set_integrable lborel {c..d} (\<lambda>y. Q a y)"
  shows "(LINT p : {a..b} \<times> {c..d} | lborel.
      case_prod (\<lambda>x y. Q_x x y - P_y x y) p) =
    (LINT x : {a..b} | lborel. P x c) +
    (LINT y : {c..d} | lborel. Q b y) -
    (LINT x : {a..b} | lborel. P x d) -
    (LINT y : {c..d} | lborel. Q a y)"
proof -
  have box: "(LINT p : {a..b} \<times> {c..d} | lborel.
      case_prod (\<lambda>x y. Q_x x y - P_y x y) p) =
    (LINT y : {c..d} | lborel. Q b y - Q a y) - (LINT x : {a..b} | lborel. P x d - P x c)"
    by (rule Stokes_box_2D[OF ab cd deriv_Q cont_Q_x int_Q_x
      deriv_P cont_P_y int_P_y])
  have Q_edges: "(LINT y : {c..d} | lborel. Q b y - Q a y) =
      (LINT y : {c..d} | lborel. Q b y) - (LINT y : {c..d} | lborel. Q a y)"
    using int_Q_right int_Q_left
    by (simp add: set_lebesgue_integral_def set_integrable_def algebra_simps)
  have P_edges: "(LINT x : {a..b} | lborel. P x d - P x c) =
      (LINT x : {a..b} | lborel. P x d) - (LINT x : {a..b} | lborel. P x c)"
    using int_P_top int_P_bottom
    by (simp add: set_lebesgue_integral_def set_integrable_def algebra_simps)
  show ?thesis using box Q_edges P_edges by (simp add: algebra_simps)
qed


text \<open>\<open>Ck_on 1\<close> supplies the multivariable \<open>C\<^sup>1\<close> condition
  for both scalar coefficients on one neighbourhood of the rectangle.\<close>

definition green_rectangle_C1 ::
    "(real \<times> real \<Rightarrow> real) \<Rightarrow>
      (real \<times> real \<Rightarrow> real) \<Rightarrow>
      real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow> bool" where
  "green_rectangle_C1 P Q a b c d \<equiv>
    (\<exists>U. {a..b} \<times> {c..d} \<subseteq> U \<and> Ck_on 1 P U \<and> Ck_on 1 Q U)"

lemma green_rectangle_C1_continuous_on:
  fixes P Q :: "real \<times> real \<Rightarrow> real"
  assumes "green_rectangle_C1 P Q a b c d"
  shows "continuous_on ({a..b} \<times> {c..d}) P"
    and "continuous_on ({a..b} \<times> {c..d}) Q"
proof -
  obtain U where RU: "{a..b} \<times> {c..d} \<subseteq> U"
    and PC1: "Ck_on 1 P U" and QC1: "Ck_on 1 Q U"
    using assms by (auto simp: green_rectangle_C1_def)
  show "continuous_on ({a..b} \<times> {c..d}) P" "continuous_on ({a..b} \<times> {c..d}) Q"
    using continuous_on_subset[OF Ck_on_imp_continuous_on] PC1 QC1 RU 
    by blast+
qed

theorem Green_rectangle_four_edges_C1:
  fixes P Q :: "real \<times> real \<Rightarrow> real"
  assumes ab: "a \<le> b" and cd: "c \<le> d"
    and C1: "green_rectangle_C1 P Q a b c d"
  shows "(LINT p : {a..b} \<times> {c..d} | lborel.
      frechet_derivative Q (at p) (1,0) -
      frechet_derivative P (at p) (0,1)) =
    (LINT x : {a..b} | lborel. P (x,c)) +
    (LINT y : {c..d} | lborel. Q (b,y)) -
    (LINT x : {a..b} | lborel. P (x,d)) -
    (LINT y : {c..d} | lborel. Q (a,y))"
proof -
  let ?R = "{a..b} \<times> {c..d}"
  obtain U where RU: "?R \<subseteq> U"
    and PC1: "Ck_on 1 P U" and QC1: "Ck_on 1 Q U"
    using C1 by (auto simp: green_rectangle_C1_def)
  have compact_R: "compact ?R"
    by (intro compact_Times compact_Icc)
  have dP: "P differentiable (at p)" if "p \<in> ?R" for p
    using PC1 RU that by (auto simp: One_nat_def Ck_on_Suc_iff)
  have dQ: "Q differentiable (at p)" if "p \<in> ?R" for p
    using QC1 RU that by (auto simp: One_nat_def Ck_on_Suc_iff)
  have P_cont: "continuous_on ?R P"
    by (rule green_rectangle_C1_continuous_on(1)[OF C1])
  have Q_cont: "continuous_on ?R Q"
    by (rule green_rectangle_C1_continuous_on(2)[OF C1])
  (*FIXME consolidate repetitive proofs*)
  have P_y_cont_U: "continuous_on U (\<lambda>p. frechet_derivative P (at p) (0,1))"
    using PC1 by (auto simp: One_nat_def Ck_on_Suc_iff Ck_on_0_iff)
  have Q_x_cont_U: "continuous_on U (\<lambda>p. frechet_derivative Q (at p) (1,0))"
    using QC1 by (auto simp: One_nat_def Ck_on_Suc_iff Ck_on_0_iff)
  have P_y_cont: "continuous_on ?R (\<lambda>p. frechet_derivative P (at p) (0,1))"
    by (rule continuous_on_subset[OF P_y_cont_U RU])
  have Q_x_cont: "continuous_on ?R (\<lambda>p. frechet_derivative Q (at p) (1,0))"
    by (rule continuous_on_subset[OF Q_x_cont_U RU])
  have P_y_int: "set_integrable lborel ?R (\<lambda>p. frechet_derivative P (at p) (0,1))"
    unfolding set_integrable_def
    by (rule borel_integrable_compact[OF compact_R P_y_cont])
  have Q_x_int: "set_integrable lborel ?R (\<lambda>p. frechet_derivative Q (at p) (1,0))"
    unfolding set_integrable_def
    by (rule borel_integrable_compact[OF compact_R Q_x_cont])
  have xline: "((\<lambda>s::real. (s,y)) has_vector_derivative (1,0)) (at x)" for x y
    by (intro derivative_eq_intros) simp_all
  have yline: "((\<lambda>s::real. (x,s)) has_vector_derivative (0,1)) (at y)" for x y
    by (intro derivative_eq_intros) simp_all
  (*FIXME consolidate repetitive proofs*)
  have Q_x_deriv: "((\<lambda>s. Q (s,y)) has_vector_derivative
      frechet_derivative Q (at (x,y)) (1,0)) (at x within {a..b})"
    if x: "x \<in> {a..b}" and y: "y \<in> {c..d}" for x y
    by (rule has_vector_derivative_at_within)
      (rule frechet_derivative_along_line[OF dQ[of "(x,y)"] xline]; use x y in auto)
  have P_y_deriv: "((\<lambda>s. P (x,s)) has_vector_derivative
      frechet_derivative P (at (x,y)) (0,1)) (at y within {c..d})"
    if x: "x \<in> {a..b}" and y: "y \<in> {c..d}" for x y
    by (rule has_vector_derivative_at_within)
      (rule frechet_derivative_along_line[OF dP[of "(x,y)"] yline]; use x y in auto)
  have Q_x_slice_cont: "continuous_on {a..b}
      (\<lambda>x. frechet_derivative Q (at (x,y)) (1,0))"
    if y: "y \<in> {c..d}" for y
    by (rule continuous_on_compose2[OF Q_x_cont])
      (use y in \<open>auto intro!: continuous_intros\<close>)
  have P_y_slice_cont: "continuous_on {c..d}
      (\<lambda>y. frechet_derivative P (at (x,y)) (0,1))"
    if x: "x \<in> {a..b}" for x
    by (rule continuous_on_compose2[OF P_y_cont])
      (use x in \<open>auto intro!: continuous_intros\<close>)
  have P_horizontal_cont: "continuous_on {a..b} (\<lambda>x. P (x,y))"
    if "y \<in> {c..d}" for y
    by (rule continuous_on_compose2[OF P_cont])
      (use that in \<open>auto intro!: continuous_intros\<close>)
  have Q_vertical_cont: "continuous_on {c..d} (\<lambda>y. Q (x,y))"
    if "x \<in> {a..b}" for x
    by (rule continuous_on_compose2[OF Q_cont])
      (use that in \<open>auto intro!: continuous_intros\<close>)
  have P_bottom_int: "set_integrable lborel {a..b} (\<lambda>x. P (x,c))"
    by (rule borel_integrable_atLeastAtMost'[OF P_horizontal_cont])
      (use cd in simp)
  have P_top_int: "set_integrable lborel {a..b} (\<lambda>x. P (x,d))"
    by (rule borel_integrable_atLeastAtMost'[OF P_horizontal_cont])
      (use cd in simp)
  have Q_right_int: "set_integrable lborel {c..d} (\<lambda>y. Q (b,y))"
    by (rule borel_integrable_atLeastAtMost'[OF Q_vertical_cont])
      (use ab in simp)
  have Q_left_int: "set_integrable lborel {c..d} (\<lambda>y. Q (a,y))"
    by (rule borel_integrable_atLeastAtMost'[OF Q_vertical_cont])
      (use ab in simp)
  have box: "(LINT p : ?R | lborel.
      case_prod (\<lambda>x y.
        frechet_derivative Q (at (x,y)) (1,0) -
        frechet_derivative P (at (x,y)) (0,1)) p) =
    (LINT x : {a..b} | lborel. P (x,c)) +
    (LINT y : {c..d} | lborel. Q (b,y)) -
    (LINT x : {a..b} | lborel. P (x,d)) -
    (LINT y : {c..d} | lborel. Q (a,y))"
    apply (rule Green_rectangle_four_edges
      [where P="\<lambda>x y. P (x,y)" and Q="\<lambda>x y. Q (x,y)"
        and P_y="\<lambda>x y. frechet_derivative P (at (x,y)) (0,1)"
        and Q_x="\<lambda>x y. frechet_derivative Q (at (x,y)) (1,0)"])
    using ab cd Q_x_deriv Q_x_slice_cont Q_x_int
      P_y_deriv P_y_slice_cont P_y_int
      P_bottom_int P_top_int Q_right_int Q_left_int
    by (auto simp: split_def)
  show ?thesis using box by (simp add: split_def)
qed


theorem Stokes_halfspace_2D:
  fixes P Q P_t Q_y :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes R: "0 \<le> R" and cd: "c \<le> d"
    and deriv_P: "\<And>y t. y \<in> {c..d} \<Longrightarrow> t \<in> {0..R} \<Longrightarrow>
      ((\<lambda>s. P s y) has_vector_derivative P_t t y) (at t within {0..R})"
    and cont_P: "\<And>y. y \<in> {c..d} \<Longrightarrow> continuous_on {0..R} (\<lambda>t. P_t t y)"
    and int_P: "set_integrable lborel ({0..R} \<times> {c..d}) (case_prod P_t)"
    and deriv_Q: "\<And>t y. t \<in> {0..R} \<Longrightarrow> y \<in> {c..d} \<Longrightarrow>
      ((\<lambda>s. Q t s) has_vector_derivative Q_y t y) (at y within {c..d})"
    and cont_Q: "\<And>t. t \<in> {0..R} \<Longrightarrow> continuous_on {c..d} (Q_y t)"
    and int_Q: "set_integrable lborel ({0..R} \<times> {c..d}) (case_prod Q_y)"
    and upper_zero: "\<And>y. y \<in> {c..d} \<Longrightarrow> P R y = 0"
    and sides_zero: "\<And>t. t \<in> {0..R} \<Longrightarrow> Q t c = 0 \<and> Q t d = 0"
    and bulk_zero: "\<And>t y. 0 \<le> t \<Longrightarrow>
      (t,y) \<notin> {0..R} \<times> {c..d} \<Longrightarrow> P_t t y - Q_y t y = 0"
    and boundary_zero: "\<And>y. y \<notin> {c..d} \<Longrightarrow> P 0 y = 0"
  shows "(LINT p : {0..} \<times> UNIV | lborel. case_prod (\<lambda>t y. P_t t y - Q_y t y) p) =
    - (\<integral>y. P 0 y \<partial>lborel)"
proof -
  let ?g = "case_prod (\<lambda>t y. P_t t y - Q_y t y)"
  let ?H = "{0..} \<times> UNIV"
  let ?D = "{0..R} \<times> {c..d}"
  have DH: "?D \<subseteq> ?H" by auto
  have restrict: "(LINT p : {0..} \<times> UNIV | lborel. ?g p) =
      (LINT p : {0..R} \<times> {c..d} | lborel. ?g p)"
    unfolding set_lebesgue_integral_def
  proof (rule Bochner_Integration.integral_cong)
    fix p :: "real \<times> real" assume "p \<in> space lborel"
    show "indicator ?H p *\<^sub>R ?g p = indicator ?D p *\<^sub>R ?g p"
      using bulk_zero by (force simp: indicator_def)
  qed auto
  have box: "(LINT p : {0..R} \<times> {c..d} | lborel. ?g p) =
      (LINT y : {c..d} | lborel. P R y - P 0 y) - (LINT t : {0..R} | lborel. Q t d - Q t c)"
    by (rule Stokes_box_2D[OF R cd deriv_P cont_P int_P deriv_Q cont_Q int_Q])
  have normal: "(LINT y : {c..d} | lborel. P R y - P 0 y) =
      - (LINT y : {c..d} | lborel. P 0 y)"
  proof -
    have "(LINT y : {c..d} | lborel. P R y - P 0 y) =
        (LINT y : {c..d} | lborel. - P 0 y)"
      by (rule set_lebesgue_integral_cong) (auto simp: upper_zero)
    also have "\<dots> = - (LINT y : {c..d} | lborel. P 0 y)"
      by (simp add: set_lebesgue_integral_def algebra_simps)
    finally show ?thesis .
  qed
  have "(LINT t : {0..R} | lborel. Q t d - Q t c) =
        (LINT t : {0..R} | lborel. 0)"
    by (rule set_lebesgue_integral_cong) (auto simp: sides_zero)
  then  have sides: "(LINT t : {0..R} | lborel. Q t d - Q t c) = 0"
    by simp
  have boundary: "(LINT y : {c..d} | lborel. P 0 y) = (\<integral>y. P 0 y \<partial>lborel)"
    unfolding set_lebesgue_integral_def
    by (rule Bochner_Integration.integral_cong)
       (auto simp: indicator_def intro: boundary_zero)
  show ?thesis using restrict box normal sides boundary by simp
qed

text \<open>
  A rectangular support bound removes the upper normal face.  This is
  the normal-coordinate contribution to half-space Stokes; the
  tangential derivative contributions require a separate whole-space
  vanishing lemma.
\<close>

lemma normal_halfspace_FTC:
  fixes F f :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
  assumes R: "0 \<le> R"
    and deriv: "\<And>y t. y \<in> C \<Longrightarrow> t \<in> {0..R} \<Longrightarrow>
      ((\<lambda>s. F s y) has_vector_derivative f t y) (at t within {0..R})"
    and cont: "\<And>y. y \<in> C \<Longrightarrow> continuous_on {0..R} (\<lambda>t. f t y)"
    and int: "set_integrable lborel ({0..R} \<times> C) (case_prod f)"
    and end_zero: "\<And>y. y \<in> C \<Longrightarrow> F R y = 0"
    and tail_zero: "\<And>t y. R < t \<Longrightarrow> y \<in> C \<Longrightarrow> f t y = 0"
  shows "(LINT p : {0..} \<times> C | lborel. case_prod f p) =
       - (LINT y : C | lborel. F 0 y)"
proof -
  have restrict: "(LINT p : {0..} \<times> C | lborel. case_prod f p) =
      (LINT p : {0..R} \<times> C | lborel. case_prod f p)"
    unfolding set_lebesgue_integral_def
    by (rule Bochner_Integration.integral_cong)
       (auto simp: indicator_def tail_zero split: prod.splits if_splits)
  also have "\<dots> = (LINT y : C | lborel. F R y - F 0 y)"
    by (rule normal_slice_FTC_integral[OF R deriv cont int])
  also have "\<dots> = - (LINT y : C | lborel. F 0 y)"
    unfolding set_lebesgue_integral_def
    by (subst Bochner_Integration.integral_minus[symmetric])
      (rule Bochner_Integration.integral_cong;
        auto simp: indicator_def end_zero)
  finally show ?thesis .
qed

lemma compact_halfspace_support_bound:
  fixes F :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
  assumes support: "compact (closure {p. 0 \<le> fst p \<and> case_prod F p \<noteq> 0})"
  obtains R where "0 < R"
    and "\<And>t y. R \<le> t \<Longrightarrow> F t y = 0"
    and "\<And>t y. 0 \<le> t \<Longrightarrow> y \<notin> ball 0 R \<Longrightarrow> F t y = 0"
proof -
  let ?S = "{p::real \<times> 'a. 0 \<le> fst p \<and> case_prod F p \<noteq> 0}"
  have bounded: "bounded (closure ?S)"
    by (rule compact_imp_bounded[OF support])
  obtain R where R: "0 < R" and bound: "closure ?S \<subseteq> ball 0 R"
    using bounded_subset_ballD[OF bounded, of 0] by auto
  have inside: "norm (t,y) < R" if t: "0 \<le> t" and nz: "F t y \<noteq> 0" for t y
    using closure_subset[of ?S] bound nz subsetD t by fastforce 
  have upper: "\<And>t y. R \<le> t \<Longrightarrow> F t y = 0"
    using R inside by (smt (cvc5, best) norm_fst_le real_norm_def)
  have side: "\<And>t y. 0 \<le> t \<Longrightarrow> y \<notin> ball 0 R \<Longrightarrow> F t y = 0"
    using inside by (smt (cvc5, no_ematching) mem_ball_0 norm_snd_le)
  show thesis by (rule that[OF R upper side])
qed

text \<open>
  In dimension one the lower half-space face has sign minus.  The
  derivative is assumed to vanish past the right end of a box, as it
  will when the original coefficient has compact support there.
\<close>

lemma halfline_FTC_compact:
  fixes F f :: "real \<Rightarrow> real"
  assumes R: "0 \<le> R"
    and deriv: "\<And>t. t \<in> {0..R} \<Longrightarrow>
      (F has_vector_derivative f t) (at t within {0..R})"
    and cont: "continuous_on {0..R} f"
    and end_zero: "F R = 0"
    and tail_zero: "\<And>t. R < t \<Longrightarrow> f t = 0"
  shows "(LINT t : {0..} | lborel. f t) = - F 0"
proof -
  have restrict: "(LINT t : {0..} | lborel. f t) =
      (LINT t : {0..R} | lborel. f t)"
    unfolding set_lebesgue_integral_def
    by (rule Bochner_Integration.integral_cong)
       (auto simp: indicator_def tail_zero split: if_splits)
  also have "\<dots> = F R - F 0"
    unfolding set_lebesgue_integral_def
    by (rule integral_FTC_atLeastAtMost[OF R])
       (use deriv cont in auto)
  also have "\<dots> = - F 0"
    by (simp add: end_zero)
  finally show ?thesis .
qed

lemma vector_derivative_zero_on_open:
  fixes F :: "real \<Rightarrow> real"
  assumes deriv: "(F has_vector_derivative f) (at t)"
    and op: "open U"
    and t: "t \<in> U"
    and zero: "\<And>s. s \<in> U \<Longrightarrow> F s = 0"
  shows "f = 0"
proof -
  have zero_deriv: "(F has_vector_derivative 0) (at t)"
    using assms by (metis has_vector_derivative_const 
          has_vector_derivative_transform_within_open)
  show ?thesis
    by (rule vector_derivative_unique_at[OF deriv zero_deriv])
qed

lemma vector_derivative_zero_on_real_tail:
  fixes F :: "real \<Rightarrow> real"
  assumes deriv: "(F has_vector_derivative f) (at t)"
    and rt: "R < t"
    and zero: "\<And>s. R < s \<Longrightarrow> F s = 0"
  shows "f = 0"
  using assms
  by (intro vector_derivative_zero_on_open [where U="{R<..}", OF deriv]) auto

lemma vector_derivative_zero_off_closed_interval:
  fixes F :: "real \<Rightarrow> real"
  assumes deriv: "(F has_vector_derivative f) (at t)"
    and "t \<notin> {a..b}"
    and "\<And>s. s \<notin> {a..b} \<Longrightarrow> F s = 0"
  shows "f = 0"
  using assms
  by (intro vector_derivative_zero_on_open [where U="- {a..b}", OF deriv]) auto

lemma vector_derivative_zero_on_nonnegative:
  fixes F :: "real \<Rightarrow> real"
  assumes deriv: "(F has_vector_derivative f) (at t)"
    and t: "0 \<le> t"
    and zero: "\<And>s. 0 \<le> s \<Longrightarrow> F s = 0"
  shows "f = 0"
proof (cases "t = 0")
  case False
  then have "0 < t" using t by simp
  with zero show ?thesis
    by (intro vector_derivative_zero_on_real_tail[OF deriv]) auto
next
  case True
  have D: "(F has_vector_derivative f) (at 0 within {0..})"
    using True deriv has_vector_derivative_at_within by blast
  have D0: "((\<lambda>s::real. 0::real) has_vector_derivative 0) (at 0 within {0..})"
    by (metis has_vector_derivative_at_within has_vector_derivative_const)
  have Z: "(F has_vector_derivative 0) (at 0 within {0..})"
    by (rule has_vector_derivative_transform
        [where f="\<lambda>s::real. 0" and g=F and S="{0..}" and x=0,
         OF _ _ D0])
       (use zero in auto)
  have eq: "{0..} - {0::real} = {0<..}" by auto
  then have ne: "at (0::real) within {0..} \<noteq> bot"
    by (simp add: at_within_eq_bot_iff eq)
  show ?thesis
    by (rule vector_derivative_unique_within[OF ne D Z])
qed

lemma vector_derivative_zero_if_function_zero:
  fixes F :: "real \<Rightarrow> real"
  assumes deriv: "(F has_vector_derivative f) (at t)"
    and zero: "\<And>s. F s = 0"
  shows "f = 0"
using deriv zero by (meson lt_ex vector_derivative_zero_on_real_tail)

corollary halfline_FTC_from_coefficient_support:
  fixes F f :: "real \<Rightarrow> real"
  assumes R: "0 \<le> R"
    and deriv_box: "\<And>t. t \<in> {0..R} \<Longrightarrow>
      (F has_vector_derivative f t) (at t within {0..R})"
    and cont: "continuous_on {0..R} f"
    and coeff_zero: "\<And>t. R \<le> t \<Longrightarrow> F t = 0"
    and deriv_tail: "\<And>t. R < t \<Longrightarrow> (F has_vector_derivative f t) (at t)"
  shows "(LINT t : {0..} | lborel. f t) = - F 0"
proof (rule halfline_FTC_compact[OF R deriv_box cont])
  show "F R = 0" using coeff_zero by simp
  show "f t = 0" if "R < t" for t
    by (rule vector_derivative_zero_on_real_tail[OF deriv_tail[OF that] that])
       (use coeff_zero in auto)
qed

corollary halfline_FTC_compact_support:
  fixes F f :: "real \<Rightarrow> real"
  assumes deriv: "\<And>t. 0 \<le> t \<Longrightarrow> (F has_vector_derivative f t) (at t)"
    and cont: "continuous_on {0..} f"
    and support: "compact (closure {t. 0 \<le> t \<and> F t \<noteq> 0})"
  shows "(LINT t : {0..} | lborel. f t) = - F 0"
proof -
  let ?S = "{t. 0 \<le> t \<and> F t \<noteq> 0}"
  have bounded: "bounded (closure ?S)"
    by (rule compact_imp_bounded[OF support])
  obtain R where R: "0 < R" and bound: "closure ?S \<subseteq> ball 0 R"
    using bounded bounded_subset_ballD by blast
  have coeff_zero: "F t = 0" if "R \<le> t" for t
    proof (rule ccontr)
      assume "F t \<noteq> 0"
      then have "t \<in> closure ?S"
        using R closure_subset that by fastforce
      with that bound show False by (force simp: dist_real_def)
  qed
  have deriv_box: "\<And>t. t \<in> {0..R} \<Longrightarrow>
      (F has_vector_derivative f t) (at t within {0..R})"
    using deriv by (auto intro: has_vector_derivative_at_within)
  have cont_box: "continuous_on {0..R} f"
    by (rule continuous_on_subset[OF cont]) auto
  show ?thesis
    using deriv R
    by (intro halfline_FTC_from_coefficient_support
        [OF less_imp_le[OF R] deriv_box cont_box coeff_zero]) auto
qed

theorem normal_halfspace_FTC_compact_support:
  fixes F f :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
  assumes support: "compact (closure
    {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod F p \<noteq> 0})"
    and deriv: "\<And>t y. 0 \<le> t \<Longrightarrow>
      ((\<lambda>s. F s y) has_vector_derivative f t y) (at t)"
    and cont: "\<And>y. continuous_on {0..} (\<lambda>t. f t y)"
    and int: "set_integrable lborel ({0..} \<times> UNIV) (case_prod f)"
  shows "(LINT p : {0..} \<times> UNIV | lborel. case_prod f p) =
    - (\<integral>y. F 0 y \<partial>lborel)"
proof -
  obtain R where R: "0 < R" and upper: "\<And>t y. R \<le> t \<Longrightarrow> F t y = 0"
    using compact_halfspace_support_bound[OF support] by metis 
  have deriv_box: "\<And>y t. y \<in> UNIV \<Longrightarrow> t \<in> {0..R} \<Longrightarrow>
      ((\<lambda>s. F s y) has_vector_derivative f t y) (at t within {0..R})"
    using deriv by (auto intro: has_vector_derivative_at_within)
  have cont_box: "\<And>y. y \<in> UNIV \<Longrightarrow> continuous_on {0..R} (\<lambda>t. f t y)"
    by (rule continuous_on_subset[OF cont]) auto
  have int_box: "set_integrable lborel ({0..R} \<times> UNIV) (case_prod f)"
    by (rule set_integrable_subset[OF int]) (auto intro: borel_Times)
  have tail_zero: "f t y = 0" if rt: "R < t" for t y
  proof -
    have D: "((\<lambda>s. F s y) has_vector_derivative f t y) (at t)"
      by (rule deriv) (use R rt in auto)
    show "f t y = 0"
      by (rule vector_derivative_zero_on_real_tail[OF D rt])
         (use upper in auto)
  qed    
  have "(LINT p : {0..} \<times> UNIV | lborel. case_prod f p) =
      - (LINT y : UNIV | lborel. F 0 y)"
    using upper
    by (intro normal_halfspace_FTC[OF less_imp_le[OF R]
              deriv_box cont_box int_box] tail_zero) auto
  then show ?thesis by (simp add: set_lebesgue_integral_def)
qed

lemma set_lebesgue_integral_restrict_support:
  fixes f :: "'a \<Rightarrow> real"
  assumes subset: "S \<subseteq> T"
    and zero: "\<And>x. x \<in> T \<Longrightarrow> x \<notin> S \<Longrightarrow> f x = 0"
  shows "(LINT x : T | M. f x) = (LINT x : S | M. f x)"
    unfolding set_lebesgue_integral_def
    using subset zero[of x] 
    by (intro Bochner_Integration.integral_cong) (auto simp: zero indicator_def)

lemma set_integrable_continuous_compact_support:
  fixes f :: "'a::euclidean_space \<Rightarrow> real"
  assumes compact: "compact D"
    and sub: "D \<subseteq> H"
    and cont: "continuous_on D f"
    and zero: "\<And>x. x \<in> H \<Longrightarrow> x \<notin> D \<Longrightarrow> f x = 0"
  shows "set_integrable lborel H f"
proof -
  have intD: "set_integrable lborel D f"
    using borel_integrable_compact[OF compact cont]
    by (simp add: set_integrable_def)
  have eq: "(\<lambda>x. indicator H x *\<^sub>R f x) = (\<lambda>x. indicator D x *\<^sub>R f x)"
    using zero sub by (force simp add: indicator_def)
  show ?thesis using intD eq by (simp add: set_integrable_def)
qed

lemma normal_halfspace_derivative_integrable:
  fixes F f :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
  assumes support: "compact (closure
    {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod F p \<noteq> 0})"
    and deriv: "\<And>t y. 0 \<le> t \<Longrightarrow>
      ((\<lambda>s. F s y) has_vector_derivative f t y) (at t)"
    and cont: "continuous_on ({0..} \<times> UNIV) (case_prod f)"
  shows "set_integrable lborel ({0..} \<times> UNIV) (case_prod f)"
proof -
 obtain R where R: "0 < R"
    and upper: "\<And>t y. R \<le> t \<Longrightarrow> F t y = 0"
    and side: "\<And>t y. 0 \<le> t \<Longrightarrow> y \<notin> ball 0 R \<Longrightarrow> F t y = 0"
   using compact_halfspace_support_bound[OF support] by blast
  let ?D = "{0..R} \<times> cball (0::'a) R"
  let ?H = "({0..}::real set) \<times> (UNIV::'a set)"
  have compactD: "compact ?D"
    by (intro compact_Times compact_Icc compact_cball)
  have DH: "?D \<subseteq> ?H" by auto
  have contD: "continuous_on ?D (case_prod f)"
    by (rule continuous_on_subset[OF cont DH])
  have zero: "case_prod f p = 0" if H: "p \<in> ?H" and out: "p \<notin> ?D" for p
  proof -
    obtain t y where p: "p = (t,y)" by (cases p) auto
    have t: "0 \<le> t" using H p by auto
    show "case_prod f p = 0"
    proof (cases "R < t")
      case True
      have "f t y = 0"
        by (rule vector_derivative_zero_on_real_tail[OF deriv[OF t] True])
           (use upper in auto)
      then show ?thesis by (simp add: p)
    next
      case False
      then have zeroF: "\<And>s. 0 \<le> s \<Longrightarrow> F s y = 0"
        using side out p t by auto
      then show ?thesis 
        using vector_derivative_zero_on_nonnegative[OF deriv[OF t] t zeroF]
        by (simp add: p)
    qed
  qed
  show ?thesis
    by (rule set_integrable_continuous_compact_support [OF compactD DH contD zero])
qed

theorem normal_halfspace_FTC_C1:
  fixes F f :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
  assumes support: "compact (closure {p. 0 \<le> fst p \<and> case_prod F p \<noteq> 0})"
    and deriv: "\<And>t y. 0 \<le> t \<Longrightarrow> ((\<lambda>s. F s y) has_vector_derivative f t y) (at t)"
    and cont: "continuous_on ({0..} \<times> UNIV) (case_prod f)"
  shows "(LINT p : {0..} \<times> UNIV | lborel. case_prod f p) =
    - (\<integral>y. F 0 y \<partial>lborel)"
proof -
  have slice: "continuous_on {0..} (\<lambda>t. f t y)" for y
  proof -
    have pair_cont: "continuous_on {0..} (\<lambda>t. (t,y))"
      by (intro continuous_intros)
    have image: "(\<lambda>t. (t,y)) ` {0..} \<subseteq> ({0..}::real set) \<times> (UNIV::'a set)"
      by auto
    show "continuous_on {0..} (\<lambda>t. f t y)" 
      using continuous_on_compose2[OF cont pair_cont image] by auto
  qed
  have int: "set_integrable lborel ({0..} \<times> UNIV) (case_prod f)"
    by (rule normal_halfspace_derivative_integrable[OF support deriv cont])
  show ?thesis
    by (rule normal_halfspace_FTC_compact_support
        [OF support deriv slice int])
qed

lemma tangential_halfspace_derivative_integrable_2D:
  fixes Q g :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes support: "compact (closure {p::real \<times> real. 0 \<le> fst p \<and> case_prod Q p \<noteq> 0})"
    and deriv: "\<And>t y. 0 \<le> t \<Longrightarrow> ((\<lambda>s. Q t s) has_vector_derivative g t y) (at y)"
    and cont: "continuous_on ({0..} \<times> UNIV) (case_prod g)"
  shows "set_integrable lborel ({0..} \<times> UNIV) (case_prod g)"
proof -
 obtain R where R: "0 < R"
    and upper: "\<And>t y. R \<le> t \<Longrightarrow> Q t y = 0"
    and side: "\<And>t y. 0 \<le> t \<Longrightarrow> y \<notin> ball 0 R \<Longrightarrow> Q t y = 0"
    using compact_halfspace_support_bound[OF support] by metis
  have coeff_out: "\<And>t y. 0 \<le> t \<Longrightarrow> y \<notin> {-R..R} \<Longrightarrow> Q t y = 0"
    using side R by (auto simp: ball_def dist_real_def)
  let ?D = "{0..R} \<times> {-R..R}"
  let ?H = "{0..} \<times> UNIV"
  have compactD: "compact ?D"
    by (intro compact_Times compact_Icc)
  have DH: "?D \<subseteq> ?H" by auto
  have contD: "continuous_on ?D (case_prod g)"
    by (rule continuous_on_subset[OF cont DH])
  have zero: "case_prod g p = 0"
    if H: "p \<in> ?H" and out: "p \<notin> ?D" for p
  proof -
    obtain t y where p: "p = (t,y)" by (cases p) auto
    have t: "0 \<le> t" using H p by auto
    show "case_prod g p = 0"
    proof (cases "R < t")
      case True
      have zeroQ: "\<And>s. Q t s = 0"
        using upper R True by auto
      then have "g t y = 0"
        using deriv[OF t] vector_derivative_zero_if_function_zero by blast
      then show ?thesis by (simp add: p)
    next
      case False
      then have "y \<notin> {-R..R}" using out p t by auto
      then have "g t y = 0"
        using coeff_out[OF t] deriv[OF t] 
        by (force intro: vector_derivative_zero_off_closed_interval)
      then show ?thesis by (simp add: p)
    qed
  qed
  show ?thesis
    by (rule set_integrable_continuous_compact_support
        [OF compactD DH contD zero])
qed

theorem tangential_halfspace_integral_zero_2D:
  fixes Q g :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes support: "compact (closure
    {p::real \<times> real. 0 \<le> fst p \<and> case_prod Q p \<noteq> 0})"
    and deriv: "\<And>t y. 0 \<le> t \<Longrightarrow>
      ((\<lambda>s. Q t s) has_vector_derivative g t y) (at y)"
    and cont: "\<And>t. 0 \<le> t \<Longrightarrow> continuous_on UNIV (g t)"
    and int: "set_integrable lborel ({0..} \<times> UNIV) (case_prod g)"
  shows "(LINT p : {0..} \<times> UNIV | lborel. case_prod g p) = 0"
proof -
  obtain R where R: "0 < R"
    and side: "\<And>t y. 0 \<le> t \<Longrightarrow> y \<notin> ball 0 R \<Longrightarrow> Q t y = 0"
    using compact_halfspace_support_bound[OF support]
    by metis
  have coeff_out: "\<And>t y. 0 \<le> t \<Longrightarrow> y \<notin> {-R..R} \<Longrightarrow> Q t y = 0"
    using side R by (auto simp: ball_def dist_real_def)
  have faces: "\<And>t. 0 \<le> t \<Longrightarrow> Q t (-R) = 0 \<and> Q t R = 0"
    using side R by (auto simp: ball_def dist_real_def)
  have deriv_box: "\<And>t y. t \<in> {0..} \<Longrightarrow> y \<in> {-R..R} \<Longrightarrow>
      ((\<lambda>s. Q t s) has_vector_derivative g t y) (at y within {-R..R})"
    using deriv by (auto intro: has_vector_derivative_at_within)
  have cont_box: "\<And>t. t \<in> {0..} \<Longrightarrow> continuous_on {-R..R} (g t)"
    by (rule continuous_on_subset[OF cont]) auto
  have int_box: "set_integrable lborel ({0..} \<times> {-R..R}) (case_prod g)"
    by (rule set_integrable_subset[OF int]) (auto intro: borel_Times)
  have box_zero: "(LINT p : {0..} \<times> {-R..R} | lborel. case_prod g p) = 0"
    by (intro second_slice_FTC_zero[OF _ deriv_box cont_box int_box])
       (use R faces in auto)
  have deriv_out: "\<And>t y. 0 \<le> t \<Longrightarrow> y \<notin> {-R..R} \<Longrightarrow> g t y = 0"
   using deriv coeff_out by (meson vector_derivative_zero_off_closed_interval)
  have DH: "{0..} \<times> {-R..R} \<subseteq> {0..} \<times> UNIV" by auto
  have zero_out: "case_prod g p = 0" 
    if "p \<in> {0..} \<times> UNIV" and "p \<notin> {0..} \<times> {-R..R}" for p
  proof -
    obtain t y where p: "p = (t,y)" by (cases p) auto
    then have t: "0 \<le> t" and y: "y \<notin> {-R..R}" using that by auto
    then show ?thesis
      using deriv_out p by force
  qed
  show ?thesis
    using set_lebesgue_integral_restrict_support[OF DH zero_out] box_zero
    by force
qed

theorem Stokes_halfspace_2D_compact_support:
  fixes P Q P_t Q_y :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes support_P: "compact (closure
      {p::real \<times> real. 0 \<le> fst p \<and> case_prod P p \<noteq> 0})"
    and support_Q: "compact (closure
      {p::real \<times> real. 0 \<le> fst p \<and> case_prod Q p \<noteq> 0})"
    and deriv_P: "\<And>t y. 0 \<le> t \<Longrightarrow>
      ((\<lambda>s. P s y) has_vector_derivative P_t t y) (at t)"
    and cont_P: "\<And>y. continuous_on {0..} (\<lambda>t. P_t t y)"
    and int_P: "set_integrable lborel ({0..} \<times> UNIV) (case_prod P_t)"
    and deriv_Q: "\<And>t y. 0 \<le> t \<Longrightarrow>
      ((\<lambda>s. Q t s) has_vector_derivative Q_y t y) (at y)"
    and cont_Q: "\<And>t. 0 \<le> t \<Longrightarrow> continuous_on UNIV (Q_y t)"
    and int_Q: "set_integrable lborel ({0..} \<times> UNIV) (case_prod Q_y)"
  shows "(LINT p : {0..} \<times> UNIV | lborel. case_prod (\<lambda>t y. P_t t y - Q_y t y) p) = 
            - (\<integral>y. P 0 y \<partial>lborel)"
proof -
  let ?H = "{0..} \<times> UNIV"
  have split: "(LINT p : ?H | lborel. case_prod (\<lambda>t y. P_t t y - Q_y t y) p) =
    (LINT p : ?H | lborel. case_prod P_t p) - (LINT p : ?H | lborel. case_prod Q_y p)"
    using int_P int_Q
    by (simp add: set_lebesgue_integral_def set_integrable_def
      algebra_simps split_def)
  have normal: "(LINT p : ?H | lborel. case_prod P_t p) = - (\<integral>y. P 0 y \<partial>lborel)"
    by (rule normal_halfspace_FTC_compact_support
        [OF support_P deriv_P cont_P int_P])
  have tangential: "(LINT p : ?H | lborel. case_prod Q_y p) = 0"
    by (rule tangential_halfspace_integral_zero_2D
        [OF support_Q deriv_Q cont_Q int_Q])
  show ?thesis using split normal tangential by simp
qed

theorem Stokes_halfspace_2D_C1:
  fixes P Q P_t Q_y :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes support_P: "compact (closure
      {p::real \<times> real. 0 \<le> fst p \<and> case_prod P p \<noteq> 0})"
    and support_Q: "compact (closure
      {p::real \<times> real. 0 \<le> fst p \<and> case_prod Q p \<noteq> 0})"
    and deriv_P: "\<And>t y. 0 \<le> t \<Longrightarrow>
      ((\<lambda>s. P s y) has_vector_derivative P_t t y) (at t)"
    and deriv_Q: "\<And>t y. 0 \<le> t \<Longrightarrow>
      ((\<lambda>s. Q t s) has_vector_derivative Q_y t y) (at y)"
    and cont_P: "continuous_on ({0..} \<times> UNIV) (case_prod P_t)"
    and cont_Q: "continuous_on ({0..} \<times> UNIV) (case_prod Q_y)"
  shows "(LINT p : {0..} \<times> UNIV | lborel.
      case_prod (\<lambda>t y. P_t t y - Q_y t y) p) = - (\<integral>y. P 0 y \<partial>lborel)"
proof -
  have slice_P: "continuous_on {0..} (\<lambda>t. P_t t y)" for y
  proof -
    have pair_cont: "continuous_on {0..} (\<lambda>t. (t,y))"
      by (intro continuous_intros)
    have image: "(\<lambda>t. (t,y)) ` {0..} \<subseteq> {0..} \<times> UNIV"
      by auto
    show ?thesis
      using continuous_on_compose2[OF cont_P pair_cont image]
      by simp
  qed
  have slice_Q: "continuous_on UNIV (Q_y t)" if t: "0 \<le> t" for t
  proof -
    have pair_cont: "continuous_on UNIV (\<lambda>y. (t,y))"
      by (intro continuous_intros)
    have image: "(\<lambda>y. (t,y)) ` UNIV \<subseteq> {0..} \<times> UNIV"
      using t by auto
   show ?thesis
     using continuous_on_compose2[OF cont_Q pair_cont image] by simp
  qed
  have int_P: "set_integrable lborel ({0..} \<times> UNIV) (case_prod P_t)"
    by (rule normal_halfspace_derivative_integrable
        [OF support_P deriv_P cont_P])
  have int_Q: "set_integrable lborel ({0..} \<times> UNIV) (case_prod Q_y)"
    by (rule tangential_halfspace_derivative_integrable_2D
        [OF support_Q deriv_Q cont_Q])
  show ?thesis
    by (rule Stokes_halfspace_2D_compact_support
        [OF support_P support_Q deriv_P slice_P int_P
            deriv_Q slice_Q int_Q])
qed

end
