theory Basis_Fubini
  imports Stokes_Local
begin

text \<open>
  Isolate any chosen Euclidean basis coordinate in a Lebesgue integral.
  The outer integral is over the remaining coordinates of the finite
  product measure.
\<close>

lemma lborel_integral_basis_slice:
  fixes h :: "'a::euclidean_space \<Rightarrow> real"
    and b :: 'a
  assumes b: "b \<in> Basis"
    and h_int: "integrable lborel h"
    and h_borel: "h \<in> borel_measurable borel"
  shows "(\<integral>x. h x \<partial>lborel) =
    (\<integral>v. \<integral>t.
      h (\<Sum>j\<in>Basis. (v(b:=t)) j *\<^sub>R j) \<partial>lborel
      \<partial>Pi\<^sub>M (Basis - {b}) (\<lambda>_. lborel))"
proof -
  let ?B = "Basis :: 'a set"
  let ?M = "Pi\<^sub>M ?B (\<lambda>_. lborel)"
  let ?T = "\<lambda>v. \<Sum>j\<in>?B. v j *\<^sub>R j"
  interpret P: product_sigma_finite "\<lambda>_::'a. lborel"
    by standard
  have T_meas: "?T \<in> measurable ?M borel"
    by measurable
  have intT: "integrable ?M (\<lambda>v. h (?T v))"
    using integrable_distr[OF T_meas] h_int 
    by (metis (mono_tags) lborel_eq)
  have insert_B: "insert b (?B - {b}) = ?B"
    using b by auto
  have int_insert: "integrable (Pi\<^sub>M (insert b (?B - {b})) (\<lambda>_. lborel))
      (\<lambda>v. h (?T v))"
    using insert_B intT by presburger
  have "(\<integral>x. h x \<partial>lborel) = (\<integral>v. h (?T v) \<partial>?M)"
    using integral_distr[OF T_meas h_borel]
    by (metis (mono_tags) lborel_eq)
  also have "\<dots> = (\<integral>v. \<integral>t. h (?T (v(b:=t))) \<partial>lborel \<partial>Pi\<^sub>M (?B - {b}) (\<lambda>_. lborel))"
    using P.product_integral_insert[OF _ _ int_insert] insert_B by simp
  finally show ?thesis .
qed

text \<open>
  A directional derivative integrates to zero when its primitive
  vanishes at both ends of every line parallel to a basis vector.
  The assumptions give an explicit common strip containing the
  derivative, so the inner integral can be evaluated by FTC.
\<close>

lemma lborel_integral_basis_derivative_zero:
  fixes F g :: "'a::euclidean_space \<Rightarrow> real"
    and b :: 'a
  assumes b: "b \<in> Basis"
    and R: "0 \<le> R"
    and g_int: "integrable lborel g"
    and g_borel: "g \<in> borel_measurable borel"
    and deriv: "\<And>v t. t \<in> {-R..R} \<Longrightarrow>
      ((\<lambda>s. F (\<Sum>j\<in>Basis. (v(b:=s)) j *\<^sub>R j))
        has_vector_derivative
          g (\<Sum>j\<in>Basis. (v(b:=t)) j *\<^sub>R j))
        (at t within {-R..R})"
    and cont: "\<And>v. continuous_on {-R..R}
      (\<lambda>t. g (\<Sum>j\<in>Basis. (v(b:=t)) j *\<^sub>R j))"
    and faces: "\<And>v. F (\<Sum>j\<in>Basis. (v(b:= -R)) j *\<^sub>R j) = 0 \<and>
      F (\<Sum>j\<in>Basis. (v(b:=R)) j *\<^sub>R j) = 0"
    and outside: "\<And>v t. t \<notin> {-R..R} \<Longrightarrow>
      g (\<Sum>j\<in>Basis. (v(b:=t)) j *\<^sub>R j) = 0"
  shows "(\<integral>x. g x \<partial>lborel) = 0"
proof -
  let ?T = "\<lambda>v. \<Sum>j\<in>Basis. v j *\<^sub>R j"
  have inner: "(\<integral>t. g (?T (v(b:=t))) \<partial>lborel) = 0" for v
  proof -
    have "(\<integral>t. g (?T (v(b:=t))) \<partial>lborel) =
      (LINT t : {-R..R} | lborel. g (?T (v(b:=t))))"
      unfolding set_lebesgue_integral_def
      using local.outside by (metis (lifting) indicator_simps(1) pth_1 scaleR_eq_0_iff)
    also have "\<dots> = F (?T (v(b:=R))) - F (?T (v(b:= -R)))"
      unfolding set_lebesgue_integral_def
      using R deriv cont by (intro integral_FTC_atLeastAtMost) auto
    also have "\<dots> = 0"
      using faces[of v] by simp
    finally show "(\<integral>t. g (?T (v(b:=t))) \<partial>lborel) = 0" .
  qed
  show ?thesis
    using lborel_integral_basis_slice[OF b g_int g_borel] inner by simp
qed

lemma basis_slice_coordinate:
  fixes b :: "'a::euclidean_space"
  assumes b: "b \<in> Basis"
  shows "(\<Sum>j\<in>Basis. (v(b:=t)) j *\<^sub>R j) \<bullet> b = t"
  using b by (simp add: sum_if_inner)

lemma basis_slice_continuous:
  assumes b: "b \<in> Basis"
  shows "continuous_on UNIV (\<lambda>s. \<Sum>j\<in>Basis. (v(b:=s)) j *\<^sub>R j)"
proof -
  have "continuous_on UNIV (\<lambda>s. (\<Sum>j\<in>Basis - {b}. v j *\<^sub>R j) + s *\<^sub>R b)"
    by (simp add: continuous_on_add continuous_on_scaleR)
  then show ?thesis
    using b by (simp add: sum.remove[OF finite_Basis b] ac_simps)
qed

theorem lborel_integral_basis_derivative_zero_compact:
  fixes F g :: "'a::euclidean_space \<Rightarrow> real"
    and b :: 'a
  assumes b: "b \<in> Basis"
    and support: "compact (closure {x. F x \<noteq> 0})"
    and g_int: "integrable lborel g"
    and deriv: "\<And>v t.
      ((\<lambda>s. F (\<Sum>j\<in>Basis. (v(b:=s)) j *\<^sub>R j))
        has_vector_derivative
          g (\<Sum>j\<in>Basis. (v(b:=t)) j *\<^sub>R j)) (at t)"
    and cont: "\<And>v. continuous_on UNIV
      (\<lambda>t. g (\<Sum>j\<in>Basis. (v(b:=t)) j *\<^sub>R j))"
  shows "(\<integral>x. g x \<partial>lborel) = 0"
proof -
  let ?S = "{x::'a. F x \<noteq> 0}"
  let ?T = "\<lambda>v. \<Sum>j\<in>Basis. v j *\<^sub>R j"
  have bounded: "bounded (closure ?S)"
    by (rule compact_imp_bounded[OF support])
  obtain R where R: "0 < R" and bound: "closure ?S \<subseteq> ball 0 R"
    using bounded_subset_ballD[OF bounded, of 0] by auto
  have zero_norm: "\<And>x. R \<le> norm x \<Longrightarrow> F x = 0"
    using closure_subset[of ?S] bound by force 
  have zero_line: "F (?T (v(b:=t))) = 0" if large: "R \<le> \<bar>t\<bar>" for v t
  proof -
    have "\<bar>t\<bar> \<le> norm (?T (v(b:=t)))"
      using b by (metis (mono_tags) Basis_le_norm basis_slice_coordinate)
    then have "R \<le> norm (?T (v(b:=t)))"
      using large by linarith
    then show ?thesis 
      by (rule zero_norm)
  qed
  have faces: "\<And>v. F (?T (v(b:= -R))) = 0 \<and> F (?T (v(b:=R))) = 0"
    using zero_line R by auto
  have g_borel: "g \<in> borel_measurable borel"
    using g_int measurable_lborel2 by blast
  have outside: "g (?T (v(b:=t))) = 0" if out: "t \<notin> {-R..R}" for v t
  proof -
    have zero: "\<And>s. s \<notin> {-R..R} \<Longrightarrow> F (?T (v(b:=s))) = 0"
      using zero_line by auto
    show ?thesis
      by (rule vector_derivative_zero_off_closed_interval[OF deriv out zero])
  qed
  have deriv_box: "\<And>v t. t \<in> {-R..R} \<Longrightarrow>
      ((\<lambda>s. F (?T (v(b:=s)))) has_vector_derivative
        g (?T (v(b:=t)))) (at t within {-R..R})"
    using deriv by (auto intro: has_vector_derivative_at_within)
  have cont_box: "\<And>v. continuous_on {-R..R} (\<lambda>t. g (?T (v(b:=t))))"
    by (rule continuous_on_subset[OF cont]) auto
  show ?thesis
    by (rule lborel_integral_basis_derivative_zero
        [OF b less_imp_le[OF R] g_int g_borel
            deriv_box cont_box faces outside])
qed

lemma lborel_halfspace_integral_fst:
  fixes g :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
  assumes int: "set_integrable lborel ({0..} \<times> UNIV) (case_prod g)"
  shows "(LINT p : {0..} \<times> UNIV | lborel. case_prod g p) =
    (LINT t : {0..} | lborel. \<integral>y. g t y \<partial>lborel)"
proof -
  let ?h = "\<lambda>(t,y). indicator ({0..} \<times> UNIV) (t,y) *\<^sub>R g t y"
  have intp: "integrable (lborel \<Otimes>\<^sub>M lborel) ?h"
    using int unfolding set_integrable_def
    by (simp add: lborel_prod split_def)
  have inner: "(\<integral>y. ?h (t,y) \<partial>lborel) =
      indicator {0..} t *\<^sub>R (\<integral>y. g t y \<partial>lborel)" for t
    by (cases "t \<in> {0..}") (simp_all add: indicator_def)
  have "(LINT p : {0..} \<times> UNIV | lborel. case_prod g p) =
      (\<integral>t. \<integral>y. ?h (t,y) \<partial>lborel \<partial>lborel)"
    using lborel_pair.integral_fst[OF intp]
    by (simp add: set_lebesgue_integral_def lborel_prod split_def)
  also have "\<dots> = (LINT t : {0..} | lborel. \<integral>y. g t y \<partial>lborel)"
    unfolding set_lebesgue_integral_def
    by (rule Bochner_Integration.integral_cong) (use inner in auto)
  finally show ?thesis .
qed

lemma compact_halfspace_support_slice:
  fixes F :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
  assumes support: "compact (closure
    {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod F p \<noteq> 0})"
    and t: "0 \<le> t"
  shows "compact (closure {y. F t y \<noteq> 0})"
proof -
  obtain R where side: "\<And>u y. 0 \<le> u \<Longrightarrow>
      y \<notin> ball 0 R \<Longrightarrow> F u y = 0"
    using compact_halfspace_support_bound[OF support] by meson
  have sub: "{y. F t y \<noteq> 0} \<subseteq> ball 0 R"
    using side t by fastforce
  then show ?thesis
    using bounded_subset by auto
qed

theorem tangential_halfspace_integral_zero_basis:
  fixes F g :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
    and b :: 'a
  assumes b: "b \<in> Basis"
    and int: "set_integrable lborel ({0..} \<times> UNIV) (case_prod g)"
    and support: "compact (closure
      {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod F p \<noteq> 0})"
    and slice_int: "\<And>t. 0 \<le> t \<Longrightarrow> integrable lborel (g t)"
    and deriv: "\<And>t v s. 0 \<le> t \<Longrightarrow>
      ((\<lambda>u. F t (\<Sum>j\<in>Basis. (v(b:=u)) j *\<^sub>R j))
        has_vector_derivative
          g t (\<Sum>j\<in>Basis. (v(b:=s)) j *\<^sub>R j)) (at s)"
    and cont: "\<And>t v. 0 \<le> t \<Longrightarrow> continuous_on UNIV
      (\<lambda>s. g t (\<Sum>j\<in>Basis. (v(b:=s)) j *\<^sub>R j))"
  shows "(LINT p : {0..} \<times> UNIV | lborel. case_prod g p) = 0"
proof -
  have slice_zero: "(\<integral>y. g t y \<partial>lborel) = 0" if t: "0 \<le> t" for t
    using compact_halfspace_support_slice[OF _ t] 
    using lborel_integral_basis_derivative_zero_compact that assms by fastforce
  have "(\<lambda>t. indicator {0..} t *\<^sub>R (\<integral>y. g t y \<partial>lborel)) = (\<lambda>t. 0)"
    using slice_zero by  (force simp: indicator_def)
  with lborel_halfspace_integral_fst[OF int] 
  show ?thesis by (simp add: set_lebesgue_integral_def)
qed

lemma integrable_lborel_continuous_compact_support:
  fixes f :: "'a::euclidean_space \<Rightarrow> real"
  assumes support: "compact (closure {x. f x \<noteq> 0})"
    and cont: "continuous_on UNIV f"
  shows "integrable lborel f"
proof -
  let ?S = "{x. f x \<noteq> 0}"
  let ?D = "closure ?S"
  have contD: "continuous_on ?D f"
    by (rule continuous_on_subset[OF cont]) auto
  have zero: "\<And>x. x \<notin> ?D \<Longrightarrow> f x = 0"
    using closure_subset[of ?S] by force
  have "set_integrable lborel UNIV f"
    using support contD set_integrable_continuous_compact_support zero by blast
  then show ?thesis by (simp add: set_integrable_def)
qed

theorem tangential_halfspace_integral_zero_basis_with_derivative_support:
  fixes F g :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
    and b :: 'a
  assumes b: "b \<in> Basis"
    and support_F: "compact (closure
      {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod F p \<noteq> 0})"
    and support_g: "compact (closure
      {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod g p \<noteq> 0})"
    and deriv: "\<And>t v s. 0 \<le> t \<Longrightarrow>
      ((\<lambda>u. F t (\<Sum>j\<in>Basis. (v(b:=u)) j *\<^sub>R j))
        has_vector_derivative
          g t (\<Sum>j\<in>Basis. (v(b:=s)) j *\<^sub>R j)) (at s)"
    and cont: "continuous_on ({0..} \<times> UNIV) (case_prod g)"
  shows "(LINT p : {0..} \<times> UNIV | lborel. case_prod g p) = 0"
proof -
  let ?H = "{0..} \<times> UNIV :: (real \<times> 'a) set"
  let ?S = "{p::real \<times> 'a. 0 \<le> fst p \<and> case_prod g p \<noteq> 0}"
  let ?D = "closure ?S"
  have closedH: "closed ?H"
    by (intro closed_Times) auto
  have DH: "?D \<subseteq> ?H"
    by (rule closure_minimal) (use closedH in auto)
  have contD: "continuous_on ?D (case_prod g)"
    by (rule continuous_on_subset[OF cont DH])
  have zeroD: "\<And>p. p \<in> ?H \<Longrightarrow> p \<notin> ?D \<Longrightarrow>
      case_prod g p = 0"
     using closure_subset[of ?S] subsetD by fastforce 
  have int: "set_integrable lborel ?H (case_prod g)"
    by (rule set_integrable_continuous_compact_support
        [OF support_g DH contD zeroD])
  have slice_cont: "continuous_on UNIV (g t)" if t: "0 \<le> t" for t
  proof -
    have pair_cont: "continuous_on UNIV (\<lambda>y::'a. (t,y))"
      by (intro continuous_intros)
    have image: "(\<lambda>y::'a. (t,y)) ` UNIV \<subseteq> ?H"
      using t by auto
    have "continuous_on UNIV (\<lambda>y. case_prod g (t,y))"
      by (rule continuous_on_compose2[OF cont pair_cont image])
    then show "continuous_on UNIV (g t)" by simp
  qed
  have slice_int: "\<And>t. 0 \<le> t \<Longrightarrow> integrable lborel (g t)"
    using support_g compact_halfspace_support_slice integrable_lborel_continuous_compact_support slice_cont by blast
  have line_cont: "\<And>t v. 0 \<le> t \<Longrightarrow> continuous_on UNIV
              (\<lambda>s. g t (\<Sum>j\<in>Basis. (v(b:=s)) j *\<^sub>R j))"
      by (rule continuous_on_compose2
          [OF slice_cont basis_slice_continuous[OF b]]) auto
  show ?thesis
    by (rule tangential_halfspace_integral_zero_basis
        [OF b int support_F slice_int deriv line_cont])
qed

lemma tangential_halfspace_derivative_support_basis:
  fixes F g :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
    and b :: 'a
  assumes b: "b \<in> Basis"
    and support_F: "compact (closure
      {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod F p \<noteq> 0})"
    and deriv: "\<And>t v s. 0 \<le> t \<Longrightarrow>
      ((\<lambda>u. F t (\<Sum>j\<in>Basis. (v(b:=u)) j *\<^sub>R j))
        has_vector_derivative
          g t (\<Sum>j\<in>Basis. (v(b:=s)) j *\<^sub>R j)) (at s)"
  shows "compact (closure
    {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod g p \<noteq> 0})"
proof -
   obtain R where R: "0 < R"
    and upper: "\<And>t y. R \<le> t \<Longrightarrow> F t y = 0"
    and side: "\<And>t y. 0 \<le> t \<Longrightarrow>
      y \<notin> ball 0 R \<Longrightarrow> F t y = 0"
    using compact_halfspace_support_bound[OF support_F] by metis
  let ?T = "\<lambda>v. \<Sum>j\<in>Basis. v j *\<^sub>R j"
  have g_tail: "g t y = 0" if rt: "R < t" for t :: real and y :: 'a
  proof -
    let ?v = "\<lambda>j. y \<bullet> j"
    let ?s = "y \<bullet> b"
    have point: "?T (?v(b:=?s)) = y"
      by (simp add: euclidean_representation)
    have D: "((\<lambda>u. F t (?T (?v(b:=u)))) has_vector_derivative g t y) (at ?s)"
      using deriv[of t ?v ?s] R rt
      by (simp add: euclidean_representation)
    have zero: "\<And>u. F t (?T (?v(b:=u))) = 0"
      using upper R rt by auto
    show "g t y = 0"
      by (rule vector_derivative_zero_if_function_zero[OF D zero])
  qed
  have g_side: "\<And>t y. 0 \<le> t \<Longrightarrow>
      y \<notin> cball 0 R \<Longrightarrow> g t y = 0"
  proof -
    fix t :: real and y :: 'a
    assume t: "0 \<le> t" and out: "y \<notin> cball 0 R"
    let ?v = "\<lambda>j. y \<bullet> j"
    let ?s = "y \<bullet> b"
    let ?line = "\<lambda>u. ?T (?v(b:=u))"
    let ?U = "?line -` (- cball 0 R)"
    have update: "(?v(b:=?s)) = ?v" by auto
    have point: "?line ?s = y"
      by (simp add: update euclidean_representation)
    have rep: "(\<Sum>j\<in>Basis.
        (if j = b then y \<bullet> b else y \<bullet> j) *\<^sub>R j) = y"
      by (smt (verit) euclidean_representation sum.cong)
    have op: "open ?U"
      using b basis_slice_continuous open_vimage by blast
    have sin: "?s \<in> ?U"
      using out rep by simp
    have zero: "\<And>u. u \<in> ?U \<Longrightarrow> F t (?line u) = 0"
      by (simp add: side t)
    have D: "((\<lambda>u. F t (?line u)) has_vector_derivative
      g t y) (at ?s)"
      using deriv[OF t, of ?v ?s]
      by (simp add: euclidean_representation)
    show "g t y = 0"
      by (rule vector_derivative_zero_on_open[OF D op sin zero])
  qed
  let ?D = "{0..R} \<times> cball 0 R :: (real \<times> 'a) set"
  let ?S = "{p::real \<times> 'a. 0 \<le> fst p \<and> case_prod g p \<noteq> 0}"
  have compactD: "compact ?D"
    by (intro compact_Times compact_Icc compact_cball)
  have sub: "?S \<subseteq> ?D"
  proof
    fix p :: "real \<times> 'a"
    assume S: "p \<in> ?S"
    obtain t y where p: "p = (t,y)" by (cases p) auto
    have t: "0 \<le> t" and nz: "g t y \<noteq> 0"
      using S p by auto
    have "t \<le> R" using g_tail[of t y] nz by force
    have yr: "y \<in> cball 0 R"
      using g_side[OF t, of y] nz by blast
    show "p \<in> ?D" using p t \<open>t \<le> R\<close> yr by auto
  qed
  have "bounded ?S"
    by (rule bounded_subset[OF compact_imp_bounded[OF compactD] sub])
  then show ?thesis by simp
qed

theorem tangential_halfspace_integral_zero_basis_C1:
  fixes F g :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
    and b :: 'a
  assumes b: "b \<in> Basis"
    and support_F: "compact (closure
      {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod F p \<noteq> 0})"
    and deriv: "\<And>t v s. 0 \<le> t \<Longrightarrow>
      ((\<lambda>u. F t (\<Sum>j\<in>Basis. (v(b:=u)) j *\<^sub>R j))
        has_vector_derivative
          g t (\<Sum>j\<in>Basis. (v(b:=s)) j *\<^sub>R j)) (at s)"
    and cont: "continuous_on ({0..} \<times> UNIV) (case_prod g)"
  shows "(LINT p : {0..} \<times> UNIV | lborel. case_prod g p) = 0"
proof -
  have support_g: "compact (closure
      {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod g p \<noteq> 0})"
    by (rule tangential_halfspace_derivative_support_basis
        [OF b support_F deriv])
  show ?thesis
    by (rule tangential_halfspace_integral_zero_basis_with_derivative_support
        [OF b support_F support_g deriv cont])
qed

lemma set_integrable_halfspace_continuous_compact_support:
  fixes f :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
  assumes support: "compact (closure
    {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod f p \<noteq> 0})"
    and cont: "continuous_on ({0..} \<times> UNIV) (case_prod f)"
  shows "set_integrable lborel ({0..} \<times> UNIV) (case_prod f)"
proof -
  let ?H = "{0..} \<times> UNIV :: (real \<times> 'a) set"
  let ?S = "{p::real \<times> 'a. 0 \<le> fst p \<and> case_prod f p \<noteq> 0}"
  let ?D = "closure ?S"
  have closedH: "closed ?H"
    by (intro closed_Times) auto
  have DH: "?D \<subseteq> ?H"
    by (rule closure_minimal) (use closedH in auto)
  have contD: "continuous_on ?D (case_prod f)"
    by (rule continuous_on_subset[OF cont DH])
  have zeroD: "\<And>p. p \<in> ?H \<Longrightarrow> p \<notin> ?D \<Longrightarrow> case_prod f p = 0"
        using closure_subset[of ?S] subsetD by fastforce
  show ?thesis
    by (rule set_integrable_continuous_compact_support
        [OF support DH contD zeroD])
qed

lemma tangential_halfspace_derivative_integrable_basis:
  fixes F g :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
    and b :: 'a
  assumes b: "b \<in> Basis"
    and support_F: "compact (closure
      {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod F p \<noteq> 0})"
    and deriv: "\<And>t v s. 0 \<le> t \<Longrightarrow>
      ((\<lambda>u. F t (\<Sum>j\<in>Basis. (v(b:=u)) j *\<^sub>R j))
        has_vector_derivative
          g t (\<Sum>j\<in>Basis. (v(b:=s)) j *\<^sub>R j)) (at s)"
    and cont: "continuous_on ({0..} \<times> UNIV) (case_prod g)"
  shows "set_integrable lborel ({0..} \<times> UNIV) (case_prod g)"
proof -
  have support_g: "compact (closure
      {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod g p \<noteq> 0})"
    by (rule tangential_halfspace_derivative_support_basis
        [OF b support_F deriv])
  show ?thesis
    by (rule set_integrable_halfspace_continuous_compact_support
        [OF support_g cont])
qed

theorem Stokes_halfspace_one_tangential_basis_C1:
  fixes P P_t Q Q_b :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
    and b :: 'a
  assumes b: "b \<in> Basis"
    and support_P: "compact (closure
      {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod P p \<noteq> 0})"
    and deriv_P: "\<And>t y. 0 \<le> t \<Longrightarrow>
      ((\<lambda>s. P s y) has_vector_derivative P_t t y) (at t)"
    and cont_P: "continuous_on ({0..} \<times> UNIV) (case_prod P_t)"
    and support_Q: "compact (closure
      {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod Q p \<noteq> 0})"
    and deriv_Q: "\<And>t v s. 0 \<le> t \<Longrightarrow>
      ((\<lambda>u. Q t (\<Sum>j\<in>Basis. (v(b:=u)) j *\<^sub>R j))
        has_vector_derivative
          Q_b t (\<Sum>j\<in>Basis. (v(b:=s)) j *\<^sub>R j)) (at s)"
    and cont_Q: "continuous_on ({0..} \<times> UNIV) (case_prod Q_b)"
  shows "(LINT p : {0..} \<times> UNIV | lborel.
    case_prod (\<lambda>t y. P_t t y - Q_b t y) p) =
    - (\<integral>y. P 0 y \<partial>lborel)"
proof -
  let ?H = "{0..} \<times> UNIV"
  have int_P: "set_integrable lborel ?H (case_prod P_t)"
    by (rule normal_halfspace_derivative_integrable
        [OF support_P deriv_P cont_P])
  have int_Q: "set_integrable lborel ?H (case_prod Q_b)"
    by (rule tangential_halfspace_derivative_integrable_basis
        [OF b support_Q deriv_Q cont_Q])
  have split: "(LINT p : ?H | lborel.
      case_prod (\<lambda>t y. P_t t y - Q_b t y) p) =
    (LINT p : ?H | lborel. case_prod P_t p) -
    (LINT p : ?H | lborel. case_prod Q_b p)"
    using int_P int_Q
    by (simp add: set_lebesgue_integral_def set_integrable_def
      algebra_simps split_def)
  have normal: "(LINT p : ?H | lborel. case_prod P_t p) =
      - (\<integral>y. P 0 y \<partial>lborel)"
    by (rule normal_halfspace_FTC_C1[OF support_P deriv_P cont_P])
  have tangent: "(LINT p : ?H | lborel. case_prod Q_b p) = 0"
    by (rule tangential_halfspace_integral_zero_basis_C1
        [OF b support_Q deriv_Q cont_Q])
  show ?thesis using split normal tangent by simp
qed

theorem Stokes_halfspace_basis_sum_C1:
  fixes P P_t :: "real \<Rightarrow> 'a::euclidean_space \<Rightarrow> real"
    and Q Q_b :: "'a \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> real"
  assumes B: "B \<subseteq> Basis"
    and support_P: "compact (closure
      {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod P p \<noteq> 0})"
    and deriv_P: "\<And>t y. 0 \<le> t \<Longrightarrow>
      ((\<lambda>s. P s y) has_vector_derivative P_t t y) (at t)"
    and cont_P: "continuous_on ({0..} \<times> UNIV) (case_prod P_t)"
    and support_Q: "\<And>b. b \<in> B \<Longrightarrow> compact (closure
      {p::real \<times> 'a. 0 \<le> fst p \<and> case_prod (Q b) p \<noteq> 0})"
    and deriv_Q: "\<And>b t v s. b \<in> B \<Longrightarrow> 0 \<le> t \<Longrightarrow>
      ((\<lambda>u. Q b t (\<Sum>j\<in>Basis. (v(b:=u)) j *\<^sub>R j))
        has_vector_derivative
          Q_b b t (\<Sum>j\<in>Basis. (v(b:=s)) j *\<^sub>R j)) (at s)"
    and cont_Q: "\<And>b. b \<in> B \<Longrightarrow>
      continuous_on ({0..} \<times> UNIV) (case_prod (Q_b b))"
  shows "(LINT p : {0..} \<times> UNIV | lborel.
    case_prod (\<lambda>t y. P_t t y - (\<Sum>b\<in>B. Q_b b t y)) p) =
    - (\<integral>y. P 0 y \<partial>lborel)"
proof -
  let ?H = "{0..} \<times> UNIV"
  let ?S = "\<lambda>t y. \<Sum>b\<in>B. Q_b b t y"
  let ?h = "\<lambda>b p. indicator ?H p *\<^sub>R case_prod (Q_b b) p"
  have basis: "\<And>b. b \<in> B \<Longrightarrow> b \<in> Basis"
    using B by auto
  have int_P: "set_integrable lborel ?H (case_prod P_t)"
    by (rule normal_halfspace_derivative_integrable
        [OF support_P deriv_P cont_P])
  have int_Q: "\<And>b. b \<in> B \<Longrightarrow>
      set_integrable lborel ?H (case_prod (Q_b b))"
    using deriv_Q cont_Q basis support_Q tangential_halfspace_derivative_integrable_basis 
    by fastforce
  have h_int: "\<And>b. b \<in> B \<Longrightarrow> integrable lborel (?h b)"
    using int_Q by (simp add: set_integrable_def)
  have fun_eq: "(\<lambda>p. indicator ?H p *\<^sub>R case_prod ?S p) =
      (\<lambda>p. \<Sum>b\<in>B. ?h b p)"
    by (auto simp: split_def sum_distrib_left)
  have int_S: "set_integrable lborel ?H (case_prod ?S)"
    unfolding set_integrable_def fun_eq
    by (rule Bochner_Integration.integrable_sum[OF h_int])
  have sum_zero: "(LINT p : ?H | lborel. case_prod ?S p) = 0"
  proof -
    have "(LINT p : ?H | lborel. case_prod ?S p) =
        (\<Sum>b\<in>B. \<integral>p. ?h b p \<partial>lborel)"
      unfolding set_lebesgue_integral_def fun_eq
      by (rule Bochner_Integration.integral_sum[OF h_int])
    also have "\<dots> = 0"
    proof (intro sum.neutral strip)
      show "\<And>b. b \<in> B \<Longrightarrow> (\<integral>p. ?h b p \<partial>lborel) = 0"
        using tangential_halfspace_integral_zero_basis_C1[OF basis support_Q]
          deriv_Q cont_Q
        by (simp add: set_lebesgue_integral_def)
    qed
    finally show ?thesis .
  qed
  have split: "(LINT p : ?H | lborel.
      case_prod (\<lambda>t y. P_t t y - ?S t y) p) =
    (LINT p : ?H | lborel. case_prod P_t p) -
    (LINT p : ?H | lborel. case_prod ?S p)"
    using int_P int_S
    by (simp add: set_lebesgue_integral_def set_integrable_def
      algebra_simps split_def)
  have normal: "(LINT p : ?H | lborel. case_prod P_t p) =
      - (\<integral>y. P 0 y \<partial>lborel)"
    by (rule normal_halfspace_FTC_C1[OF support_P deriv_P cont_P])
  show ?thesis using split normal sum_zero by simp
qed

end
