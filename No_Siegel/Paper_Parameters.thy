theory Paper_Parameters
  imports Row_Independence Quadratic_Character
begin

text \<open>Green, Section 3: instantiate the row lemma on the diagonal
  lattice used in the determinant construction.\<close>

abbreviation green_lattice_grid :: "int \<Rightarrow> nat \<Rightarrow> (complex \<times> complex) set" where
  "green_lattice_grid d N \<equiv> diagonal_grid (cpx_sqrt d) (natural_grid N)"

lemma green_lattice_dimension_bound:
  fixes R S J N :: nat
  assumes size: "4 * R \<le> N * N"
    and "S = J"
    and "0 < J"
    and "J < R"
  shows "2 * R * S + J * (R + S) < J * (N * N)"
proof -
  have three: "3 * R = R + R + R"
    by (simp add: numeral_3_eq_3)
  have middle: "2 * R * S + J * (R + S) = J * (3 * R + J)"
    by (simp add: \<open>S = J\<close> mult_2 three distrib_left ac_simps)
  have "3 * R + J < 4 * R"
    using \<open>J < R\<close> by simp
  then have "J * (3 * R + J) < J * (4 * R)"
    using \<open>0 < J\<close> by (simp add: mult_strict_left_mono)
  also have "... \<le> J * (N * N)"
    using size by (simp add: mult_left_mono)
  finally show ?thesis by (simp add: middle)
qed

lemma natural_diagonal_grid_card:
  assumes "a \<notin> Rats"
  shows "card (diagonal_grid a (natural_grid N)) = N * N" (is "?lhs = _")
proof -
  have inj: "inj_on (diagonal_point a) (natural_grid N \<times> natural_grid N)"
    using natural_diagonal_second_distinct[OF assms] by (auto simp: inj_on_def)
  have "?lhs = card (natural_grid N \<times> natural_grid N)"
    unfolding diagonal_grid_def by (rule card_image[OF inj])
  also have "... = N * N"
    by (simp add: card_cartesian_product natural_grid_card natural_grid_finite)
  finally show ?thesis .
qed

lemma natural_diagonal_rows_independent:
  assumes "0 < N" and "N \<le> J" and irrational: "a \<notin> Rats"
    and dimension: "J * (N * N) > 2 * R * S + J * (R + S)"
    and relation:
      "green_row_relation (diagonal_grid a (natural_grid N)) J R S c"
  shows "\<And>k. k \<in> green_row_indices R S \<Longrightarrow> c k = 0"
proof -
  let ?I = "diagonal_grid a (natural_grid N)"
  interpret grid: green_point_configuration ?I id J
  proof
    show "finite ?I"
      by (simp add: diagonal_grid_def natural_grid_finite)
    show "inj_on (snd \<circ> id) ?I"
      using natural_diagonal_grid_second_distinct[OF irrational] by simp
    fix F :: "complex mpoly"
    assume "F \<noteq> 0" and "bivariate F"
    have "a \<noteq> 0" using irrational by auto
    have vars: "vars F \<subseteq> {0,1}"
      using \<open>bivariate F\<close> by (simp add: bivariate_def)
    show "card {p \<in> ?I. pair_eval F (id p) = 0} \<le> J * total_degree F"
      using natural_diagonal_grid_bound[OF \<open>0 < N\<close> \<open>N \<le> J\<close> \<open>a \<noteq> 0\<close> \<open>F \<noteq> 0\<close> vars] by simp
  qed
  have card: "card ?I = N * N"
    by (rule natural_diagonal_grid_card[OF irrational])
  have bound: "J * card ?I > 2 * R * S + J * (R + S)"
    using dimension by (simp add: card)
  fix k assume k: "k \<in> green_row_indices R S"
  show "c k = 0"
    by (rule grid.green_rows_independent[OF bound _ k])
      (use relation in auto)
qed

text \<open>Green, equations (2.1) and (3.2): the row-independence
  conditions for a square scale t and a sufficiently large conductor.\<close>

lemma green_square_scale_parameters:
  fixes C t :: nat
  assumes "2 \<le> C" and "2 * C \<le> t"
  defines "R \<equiv> t * t"
    and "N \<equiv> 2 * t"
    and "J \<equiv> (t * t) div C"
    and "S \<equiv> (t * t) div C"
  shows "N \<le> J"
    and "2 * R * S + J * (R + S) < J * (N * N)"
proof -
  have "0 < C" using \<open>2 \<le> C\<close> by simp
  have "0 < t" using assms by simp
  have "N * C \<le> R"
  proof -
    have "2 * C * t \<le> t * t"
      using \<open>2 * C \<le> t\<close> by (rule mult_right_mono) simp
    then show ?thesis by (simp add: N_def R_def ac_simps)
  qed
  then have "N \<le> J"
    by (simp add: J_def R_def less_eq_div_iff_mult_less_eq[OF \<open>0 < C\<close>])
  show "N \<le> J" by (fact \<open>N \<le> J\<close>)
  have "0 < J"
    using \<open>N \<le> J\<close> \<open>0 < t\<close> by (simp add: N_def)
  have "0 < R"
    using \<open>0 < t\<close> by (simp add: R_def)
  have "J < R"
    using \<open>2 \<le> C\<close> \<open>0 < R\<close> by (simp add: J_def R_def)
  have size: "4 * R \<le> N * N"
    by (simp add: R_def N_def ac_simps)
  have "S = J" by (simp add: S_def J_def)
  show "2 * R * S + J * (R + S) < J * (N * N)"
    by (rule green_lattice_dimension_bound[OF size \<open>S = J\<close> \<open>0 < J\<close> \<open>J < R\<close>])
qed

text \<open>Green, Section 2, parameter choice: the even exponent makes
  X a square, so N is twice its square root.\<close>

definition green_X :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "green_X q cparam = q ^ cparam"

definition green_N :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "green_N q cparam = 2 * q ^ (cparam div 2)"

definition green_J :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "green_J q cparam = green_X q cparam div cparam"

lemma green_X_positive:
  assumes "1 < q"
  shows "0 < green_X q cparam"
  using assms by (simp add: green_X_def)

lemma green_N_positive:
  assumes "1 < q"
  shows "0 < green_N q cparam"
  using assms by (simp add: green_N_def)

lemma green_even_exponent_square:
  assumes "even cparam"
  shows "green_X q cparam = q ^ (cparam div 2) * q ^ (cparam div 2)"
  using assms by (auto simp: mult_2 green_X_def power_add)

lemma green_paper_row_parameters:
  assumes "even cparam"
    and "2 \<le> cparam"
    and large: "2 * cparam \<le> q ^ (cparam div 2)"
  shows "green_N q cparam \<le> green_J q cparam"
    and "2 * green_X q cparam * green_J q cparam +
      green_J q cparam * (green_X q cparam + green_J q cparam) <
      green_J q cparam * (green_N q cparam * green_N q cparam)"
proof -
  let ?t = "q ^ (cparam div 2)"
  have square: "green_X q cparam = ?t * ?t"
    by (rule green_even_exponent_square[OF \<open>even cparam\<close>])
  have size: "2 * ?t \<le> (?t * ?t) div cparam"
    and dimension: "2 * (?t * ?t) * ((?t * ?t) div cparam) +
      ((?t * ?t) div cparam) * ((?t * ?t) + ((?t * ?t) div cparam)) <
      ((?t * ?t) div cparam) * ((2 * ?t) * (2 * ?t))"
    by (rule green_square_scale_parameters[OF \<open>2 \<le> cparam\<close> large]; simp)+
  show "green_N q cparam \<le> green_J q cparam"
    using size by (simp add: green_N_def green_J_def square)
  show "2 * green_X q cparam * green_J q cparam +
      green_J q cparam * (green_X q cparam + green_J q cparam) <
      green_J q cparam * (green_N q cparam * green_N q cparam)"
    using dimension by (simp add: green_N_def green_J_def square)
qed

lemma green_paper_J_positive:
  assumes "even cparam" "2 \<le> cparam" "2 * cparam \<le> q ^ (cparam div 2)"
  shows "0 < green_J q cparam"
  using green_paper_row_parameters(1)[OF assms] assms
  by (simp add: green_N_def; linarith)

lemma green_paper_X_lower_bound:
  assumes "even cparam" "2 \<le> cparam" "2 * cparam \<le> q ^ (cparam div 2)"
  shows "16 \<le> green_X q cparam"
proof -
  have "4 \<le> q ^ (cparam div 2)" using assms by linarith
  then have "4 * 4 \<le> q ^ (cparam div 2) * q ^ (cparam div 2)"
    by (intro mult_mono) simp_all
  then show ?thesis by (simp add: green_even_exponent_square[OF \<open>even cparam\<close>])
qed

lemma (in green_quadratic_character) green_paper_rows_independent:
  assumes "even cparam"
    and "2 \<le> cparam"
    and large: "2 * cparam \<le> q ^ (cparam div 2)"
    and relation:
      "green_row_relation
        (green_lattice_grid d (green_N q cparam))
        (green_J q cparam) (green_X q cparam) (green_J q cparam) c"
  shows "\<And>k. k \<in> green_row_indices (green_X q cparam) (green_J q cparam) \<Longrightarrow> c k =
    0"
proof -
  have "0 < q ^ (cparam div 2)"
    using \<open>2 \<le> cparam\<close> large by linarith
  then have "0 < green_N q cparam"
    by (simp add: green_N_def)
  have Jbound: "green_N q cparam \<le> green_J q cparam"
    and dimension: "2 * green_X q cparam * green_J q cparam +
      green_J q cparam * (green_X q cparam + green_J q cparam) <
      green_J q cparam * (green_N q cparam * green_N q cparam)"
    by (rule green_paper_row_parameters[OF \<open>even cparam\<close> \<open>2 \<le> cparam\<close> large])+
  fix k
  assume k: "k \<in> green_row_indices (green_X q cparam) (green_J q cparam)"
  show "c k = 0"
    by (rule natural_diagonal_rows_independent[OF \<open>0 < green_N q cparam\<close> Jbound
      lattice_slope_irrational dimension relation k])
qed

end
