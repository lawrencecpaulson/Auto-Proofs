(*  Title:      Gelfond_Schneider/Integer_Kernels/Integer_Kernel_Bounds.thy
    Author:     OpenAI Codex
*)

section \<open>Quantitative nonzero integer kernel vectors for underdetermined matrices\<close>

theory Integer_Kernel_Bounds
  imports
    "Jordan_Normal_Form.Determinant"
    "Linear_Inequalities.Mixed_Integer_Solutions"
begin

lemma det_zero_of_zero_row:
  fixes A :: "'a :: comm_ring_1 mat"
  assumes A: "A \<in> carrier_mat n n"
  assumes "k < n"
  assumes "Matrix.row A k = 0\<^sub>v n"
  shows "det A = 0"
proof -
  have rows: "(\<lambda>i. Matrix.row A i) \<in> {0..<n} \<rightarrow> carrier_vec n"
    using A by auto
  have "A = mat\<^sub>r n n (\<lambda>i. if i = k then 0\<^sub>v n else Matrix.row A i)"
    by (rule eq_rowI) (use assms in auto)
  then show ?thesis
    using det_row_0[OF \<open>k < n\<close> rows] by presburger
qed

lemma exists_nonzero_int_kernel_vec_rectangular:
  fixes A :: "int mat"
  assumes A: "A \<in> carrier_mat p q"
  assumes hpq: "p < q"
  shows "\<exists>x. x \<in> carrier_vec q \<and> x \<noteq> 0\<^sub>v q \<and> A *\<^sub>v x = 0\<^sub>v p"
proof -
  define B where "B \<equiv> A @\<^sub>r 0\<^sub>m (q - p) q"
  have B: "B \<in> carrier_mat q q"
    unfolding B_def using A
    by (metis add_diff_cancel_left' carrier_append_rows hpq less_imp_add_positive zero_carrier_mat)
  with A hpq have "Matrix.row B p = 0\<^sub>v q"
    by (intro eq_vecI) (auto simp: B_def append_rows_def)
  with B hpq have "det B = 0"
    by (rule det_zero_of_zero_row)
  from det_0_iff_vec_prod_zero[OF B] \<open>det B = 0\<close>
  obtain x where x_carrier: "x \<in> carrier_vec q" and "x \<noteq> 0\<^sub>v q"
    and Bx: "B *\<^sub>v x = 0\<^sub>v q"
    by auto
  have "A *\<^sub>v x = 0\<^sub>v p"
  proof -
    have "A *\<^sub>v x = vec_first (A *\<^sub>v x @\<^sub>v (0\<^sub>m (q - p) q *\<^sub>v x)) p"
      using A x_carrier by (force simp: vec_first_def)
    also have "\<dots> = vec_first (B *\<^sub>v x) p"
      unfolding B_def by (simp add: mat_mult_append[OF A zero_carrier_mat x_carrier])
    also have "\<dots> = 0\<^sub>v p"
      using Bx by (simp add: hpq order_less_imp_le)
    finally show ?thesis .
  qed
  with x_carrier \<open>x \<noteq> 0\<^sub>v q\<close> show ?thesis by blast
qed

lemma le_zero_and_neg_le_zero_imp_zero:
  fixes v :: "int vec"
  assumes "v \<in> carrier_vec n"
  assumes "v \<le> 0\<^sub>v n"
  assumes "- v \<le> 0\<^sub>v n"
  shows "v = 0\<^sub>v n"
  using assms by (intro eq_vecI; force simp add: less_eq_vec_def)

theorem exists_ne_zero_int_vec_bounded_kernel:
  fixes A :: "int mat"
  assumes A: "A \<in> carrier_mat p q"
  assumes "p < q"
  assumes ABnd: "A \<in> Bounded_mat Bnd"
  shows "\<exists>x. x \<in> carrier_vec q \<and> x \<noteq> 0\<^sub>v q \<and> A *\<^sub>v x = 0\<^sub>v p \<and>
             x \<in> Bounded_vec (int (q + 1) * det_bound_hadamard q (max 1 Bnd))"
proof -
  obtain w i where w_carrier: "w \<in> carrier_vec q" and Aw: "A *\<^sub>v w = 0\<^sub>v p"
    and i: "i < q" "w $ i \<noteq> 0"
    using exists_nonzero_int_kernel_vec_rectangular[OF A \<open>p < q\<close>] by force
  have ABnd': "A \<in> Bounded_mat (max 1 Bnd)"
    using ABnd Bounded_mat_mono max.cobounded2 by blast
  have negA: "- A \<in> carrier_mat p q"
    using A by auto
  have A1Bnd: "A @\<^sub>r - A \<in> Bounded_mat (max 1 Bnd)"
    using A ABnd'
    by (auto simp: Bounded_mat_elements_mat elements_mat_append_rows)
  have b1Bnd: "(0\<^sub>v p @\<^sub>v 0\<^sub>v p :: int vec) \<in> Bounded_vec (max 1 Bnd)"
    by (auto simp: Bounded_vec_def)
  have A1: "A @\<^sub>r - A \<in> carrier_mat (p + p) q"
    using A negA by auto
  have b1: "(0\<^sub>v p @\<^sub>v 0\<^sub>v p :: int vec) \<in> carrier_vec (p + p)"
    by auto
  have sol_nonstrict: "(A @\<^sub>r - A) *\<^sub>v w \<le> (0\<^sub>v p @\<^sub>v 0\<^sub>v p :: int vec)"
    using w_carrier Aw A by (simp add: mat_mult_append[OF A negA])
  let ?row = "if 0 < w $ i then - unit_vec q i else unit_vec q i :: int vec"
  have A2: "mat_of_row ?row \<in> carrier_mat 1 q" by simp
  have A2Bnd: "mat_of_row ?row \<in> Bounded_mat (max 1 Bnd)"
    using i by (auto simp: Bounded_mat_def mat_of_row_def)
  have b2: "(0\<^sub>v 1 :: int vec) \<in> carrier_vec 1" by simp
  have b2Bnd: "(0\<^sub>v 1 :: int vec) \<in> Bounded_vec (max 1 Bnd)"
    by (simp add: Bounded_vec_def)
  have "mat_of_row ?row *\<^sub>v w <\<^sub>v 0\<^sub>v 1"
    using i w_carrier by (simp add: less_vec_def)
  then obtain x where x_carrier: "x \<in> carrier_vec q"
    and nonstrict: "(A @\<^sub>r - A) *\<^sub>v x \<le> 0\<^sub>v p @\<^sub>v 0\<^sub>v p"
    and strict: "mat_of_row ?row *\<^sub>v x <\<^sub>v 0\<^sub>v 1"
    and bounded: "x \<in> Bounded_vec (int (q + 1) * det_bound_hadamard q (max 1 Bnd))"
    using small_integer_solution[OF det_bound_hadamard A1 A2 b1 b2 A1Bnd b1Bnd A2Bnd b2Bnd
      w_carrier sol_nonstrict] by blast
  have "A *\<^sub>v x \<le> 0\<^sub>v p" and "- A *\<^sub>v x \<le> 0\<^sub>v p"
    using x_carrier nonstrict A negA by (auto simp: append_rows_le)
  then have "A *\<^sub>v x = 0\<^sub>v p"
    using A x_carrier le_zero_and_neg_le_zero_imp_zero by force
  moreover have "x \<noteq> 0\<^sub>v q"
    using less_vecD[OF strict b2, of 0] A2 by auto
  ultimately show ?thesis using x_carrier bounded by blast
qed

text \<open>A counting form of Siegel's lemma. The bound can be selected to suit
  a particular auxiliary-polynomial construction.\<close>

lemma shifted_product_bounds:
  fixes a x C B :: int
  assumes "\<bar>a\<bar> \<le> B" and "0 \<le> x" and "x \<le> C"
  shows "0 \<le> a * x - min 0 a * C \<and> a * x - min 0 a * C \<le> B * C"
proof (cases "a < 0")
  case True
  then have ident: "a * x - min 0 a * C = (-a) * (C-x)"
    by (simp add: algebra_simps)
  have "0 \<le> (-a) * (C-x)" using True \<open>x \<le> C\<close> by (intro mult_nonneg_nonneg) auto
  moreover have "(-a) * (C-x) \<le> B * C"
    using True assms by (intro mult_mono) auto
  ultimately show ?thesis unfolding ident by blast
next
  case False
  then have ident: "a * x - min 0 a * C = a * x" by simp
  have "0 \<le> a * x" using False \<open>0 \<le> x\<close> by (intro mult_nonneg_nonneg) auto
  moreover have "a * x \<le> B * C"
    using False assms by (intro mult_mono) auto
  ultimately show ?thesis unfolding ident by blast
qed

theorem exists_ne_zero_int_vec_bounded_kernel_card_sharp:
  fixes A :: "int mat"
  assumes A: "A \<in> carrier_mat p q"
  assumes "0 < p"
  assumes "p < q"
  assumes ABnd: "A \<in> Bounded_mat Bnd"
  assumes count: "Suc (q * nat (max 1 Bnd) * C) ^ p < Suc C ^ q"
  shows "\<exists>x. x \<in> carrier_vec q \<and> x \<noteq> 0\<^sub>v q \<and> A *\<^sub>v x = 0\<^sub>v p \<and>
    x \<in> Bounded_vec (int C)"
proof -
  define B where "B \<equiv> nat (max 1 Bnd)"
  define M where "M \<equiv> int q * int B * int C"

  let ?L = "{xs :: int list. set xs \<subseteq> {0..int C} \<and> length xs = q}"
  let ?S = "vec_of_list ` ?L"
  let ?K = "{ys :: int list. set ys \<subseteq> {0..M} \<and> length ys = p}"
  let ?R = "vec_of_list ` ?K"
  let ?f = "\<lambda>x. vec p (\<lambda>u. \<Sum>j<q. A $$ (u,j) * x $ j - min 0 (A $$ (u,j)) * int C)"

  have B_int: "int B = max 1 Bnd"
    unfolding B_def by simp
  have inj: "inj_on vec_of_list X" for X :: "int list set"
    by (meson inj_on_inverseI list_vec)
  have cardS: "card ?S = Suc C ^ q"
    by (simp add: card_image inj card_lists_length_eq nat_add_distrib)

  have "finite ?R"
    using finite_lists_length_eq by blast
  have cardR: "card ?R = Suc (q * B * C) ^ p"
    by (simp add: card_image inj card_lists_length_eq M_def nat_add_distrib nat_mult_distrib)
  have S_props: "x \<in> carrier_vec q \<and> (\<forall>j<q. 0 \<le> x $ j \<and> x $ j \<le> int C)"
    if "x \<in> ?S" for x
    using that by force
  have "?f ` ?S \<subseteq> ?R"
  proof
    fix y
    assume "y \<in> ?f ` ?S"
    then obtain x where "x \<in> ?S" and y_def: "y = ?f x"
      by blast
    then have "x \<in> carrier_vec q" and x_bounds: "\<forall>j<q. 0 \<le> x $ j \<and> x $ j \<le> int C"
      using S_props[OF \<open>x \<in> ?S\<close>] by blast+
    have y_carrier: "y \<in> carrier_vec p"
      unfolding y_def by simp
    have y_bounds: "y $ u \<in> {0..M}" if up: "u < p" for u
    proof -
      have term_bounds: "0 \<le> A $$ (u,j) * x $ j - min 0 (A $$ (u,j)) * int C \<and>
          A $$ (u,j) * x $ j - min 0 (A $$ (u,j)) * int C \<le> int B * int C"
        if "j < q" for j
      proof -
        have ab: "\<bar>A $$ (u,j)\<bar> \<le> int B"
          using ABnd A up that by (force simp: Bounded_mat_def B_int)
        have xb: "0 \<le> x $ j" "x $ j \<le> int C"
          using x_bounds that by auto
        show ?thesis
          using shifted_product_bounds[OF ab xb] by blast
      qed
      have "0 \<le> (\<Sum>j<q. A $$ (u,j) * x $ j - min 0 (A $$ (u,j)) * int C)"
        by (intro sum_nonneg) (use term_bounds in auto)
      with up have "0 \<le> y $ u" by (simp add: y_def)
      have "(\<Sum>j<q. A $$ (u,j) * x $ j - min 0 (A $$ (u,j)) * int C) \<le>
          (\<Sum>j<q. int B * int C)"
        by (intro sum_mono) (use term_bounds in auto)
      with up have "y $ u \<le> M" by (simp add: y_def M_def)
      with \<open>0 \<le> y $ u\<close> show ?thesis by simp
    qed
    define ys where "ys \<equiv> map (\<lambda>u. y $ u) [0..<p]"
    have "ys \<in> ?K"
      unfolding ys_def using y_bounds by auto
    have "vec_of_list ys = y"
      using y_carrier ys_def by auto
    then show "y \<in> ?R"
      using \<open>ys \<in> ?K\<close> by blast
  qed
  have "card ?R < card ?S"
    using count cardR cardS unfolding B_def by simp
  then have "card (?f ` ?S) < card ?S"
    using card_mono dual_order.strict_trans2 \<open>finite ?R\<close> \<open>?f ` ?S \<subseteq> ?R\<close> by blast
  with pigeonhole obtain x y
    where "x \<in> ?S" and "y \<in> ?S" and "x \<noteq> y" and "?f x = ?f y"
    unfolding inj_on_def by blast
  have x_carrier: "x \<in> carrier_vec q"
    and x_bounds: "\<forall>j<q. 0 \<le> x $ j \<and> x $ j \<le> int C"
    and y_carrier: "y \<in> carrier_vec q"
    and y_bounds: "\<forall>j<q. 0 \<le> y $ j \<and> y $ j \<le> int C"
  using S_props \<open>x \<in> ?S\<close> \<open>y \<in> ?S\<close> by blast+
  obtain i where i: "i < q" "x $ i \<noteq> y $ i"
    using x_carrier y_carrier \<open>x \<noteq> y\<close> by force
  define z where "z \<equiv> x - y"
  have z_carrier: "z \<in> carrier_vec q"
    unfolding z_def using x_carrier y_carrier by auto
  have z_nz: "z \<noteq> 0\<^sub>v q"
    using i z_def by (metis index_minus_vec index_zero_vec right_minus_eq)
  have "A *\<^sub>v x = A *\<^sub>v y"
  proof (rule eq_vecI)
    fix u assume "u < dim_vec (A *\<^sub>v y)"
    with A y_carrier have "u < p" by simp
    have "(?f x) $ u = (?f y) $ u" using \<open>?f x = ?f y\<close> by simp
    then show "(A *\<^sub>v x) $ u = (A *\<^sub>v y) $ u"
      using A x_carrier y_carrier \<open>u < p\<close>
      by (simp add: atLeast0LessThan scalar_prod_def sum_subtractf)
  next
    show "dim_vec (A *\<^sub>v x) = dim_vec (A *\<^sub>v y)"
      using A x_carrier y_carrier by simp
  qed
  then have "A *\<^sub>v z = 0\<^sub>v p"
    using mult_mat_vec_carrier[OF A y_carrier]
    by (simp add: z_def mult_minus_distrib_mat_vec[OF A x_carrier y_carrier])
  moreover have "z \<in> Bounded_vec (int C)"
    unfolding Bounded_vec_def z_def using x_bounds y_bounds y_carrier by fastforce
  ultimately show ?thesis
    using z_carrier z_nz by blast
qed

theorem exists_ne_zero_int_vec_bounded_kernel_card:
  fixes A :: "int mat"
  assumes A: "A \<in> carrier_mat p q"
  assumes "0 < p"
  assumes "p < q"
  assumes ABnd: "A \<in> Bounded_mat Bnd"
  assumes count: "Suc (2 * q * nat (max 1 Bnd) * C) ^ p < Suc C ^ q"
  shows "\<exists>x. x \<in> carrier_vec q \<and> x \<noteq> 0\<^sub>v q \<and> A *\<^sub>v x = 0\<^sub>v p \<and>
    x \<in> Bounded_vec (int C)"
proof -
  have "Suc (q * nat (max 1 Bnd) * C) ^ p \<le>
    Suc (2 * q * nat (max 1 Bnd) * C) ^ p"
    by (intro power_mono) simp_all
  with count have "Suc (q * nat (max 1 Bnd) * C) ^ p < Suc C ^ q"
    by linarith
  from exists_ne_zero_int_vec_bounded_kernel_card_sharp[OF A \<open>0 < p\<close> \<open>p < q\<close> ABnd this]
  show ?thesis .
qed

corollary exists_ne_zero_int_vec_bounded_kernel_linear:
  fixes A :: "int mat"
  assumes A: "A \<in> carrier_mat p q"
  assumes ppos: "0 < p"
  assumes hpq: "2 * p \<le> q"
  assumes ABnd: "A \<in> Bounded_mat Bnd"
  shows "\<exists>x. x \<in> carrier_vec q \<and> x \<noteq> 0\<^sub>v q \<and> A *\<^sub>v x = 0\<^sub>v p
    \<and> x \<in> Bounded_vec (2 * int q * max 1 Bnd)"
proof -
  define B where "B \<equiv> nat (max 1 Bnd)"
  define C where "C \<equiv> 2 * q * B"
  have B_int: "int B = max 1 Bnd"
    unfolding B_def by simp
  have "0 < C"
    unfolding C_def B_def using ppos hpq by simp
  then have "Suc (C ^ 2) < Suc C ^ 2"
    by (simp add: power2_eq_square)
  with ppos have "Suc (C ^ 2) ^ p < (Suc C ^ 2) ^ p"
    by (intro power_strict_mono) auto
  also have "\<dots> = Suc C ^ (2 * p)"
    by (simp add: power_mult)
  also have "\<dots> \<le> Suc C ^ q"
    using hpq \<open>0 < C\<close> by (intro power_increasing) auto
  finally have count: "Suc (2 * q * nat (max 1 Bnd) * C) ^ p < Suc C ^ q"
    unfolding C_def B_def by (simp add: power2_eq_square algebra_simps)
  from exists_ne_zero_int_vec_bounded_kernel_card[OF A ppos _ ABnd count] hpq ppos
  show ?thesis
    unfolding C_def using B_int by simp
qed

lemma siegel_exponent_count:
  fixes p q M :: nat
  assumes "0 < p" and "p < q" and Mpos: "0 < M"
  defines "C \<equiv> nat \<lfloor>(real M) powr (p / real (q-p))\<rfloor>"
  shows "(M * C + 1) ^ p < (C + 1) ^ q"
proof -
  let ?r = "real M powr (p / real (q-p))"
  have "0 < q-p" using \<open>p < q\<close> by simp
  have "0 \<le> ?r" using Mpos by simp
  have r_floor: "?r < real (C+1)"
    unfolding C_def using \<open>0 \<le> ?r\<close> floor_correct[of ?r] by linarith
  have r_power: "?r ^ (q-p) = (real M) ^ p"
    using Mpos \<open>0 < q-p\<close> by (simp add: powr_powr flip: powr_realpow)
  have "?r ^ (q-p) < real (C+1) ^ (q-p)"
    using r_floor \<open>0 < q-p\<close> by (intro power_strict_mono) auto
  then have r_strict: "(real M)^p < real (C+1) ^ (q-p)"
    using r_power by simp
  have "M*C+1 \<le> M*(C+1)" using Mpos by simp
  then have le_nat: "(M*C+1)^p \<le> (M*(C+1))^p"
    by (intro power_mono) simp_all
  have "(real (M*C+1))^p \<le> real (M*(C+1))^p"
    using of_nat_mono[OF le_nat] by simp
  also have "... = real M ^ p * real (C+1)^p"
    by (simp only: of_nat_mult power_mult_distrib)
  also have "... < real (C+1) ^ (q-p) * real (C+1)^p"
    using r_strict by auto
  also have "... = real (C+1)^q"
    using \<open>p < q\<close> by (simp flip: power_add)
  finally have "(real (M*C+1))^p < real (C+1)^q" .
  then have "real ((M*C+1)^p) < real ((C+1)^q)"
    by simp
  then show ?thesis by (simp only: of_nat_less_iff)
qed

theorem exists_ne_zero_int_vec_bounded_kernel_exponent:
  fixes A :: "int mat"
  assumes "A \<in> carrier_mat p q"
    and "0 < p" and "p < q"
    and "A \<in> Bounded_mat Bnd"
  shows "\<exists>x. x \<in> carrier_vec q \<and> x \<noteq> 0\<^sub>v q \<and>
    A *\<^sub>v x = 0\<^sub>v p \<and>
    (\<forall>j<q. real_of_int \<bar>x $ j\<bar> \<le> (real q * of_int (max 1 Bnd)) powr (p / real (q-p)))"
proof -
  define M where "M \<equiv> q * nat (max 1 Bnd)"
  define R where "R \<equiv> real M powr (p / real (q-p))"
  define C where "C \<equiv> nat \<lfloor>R\<rfloor>"
  have "0 < M" unfolding M_def using \<open>p < q\<close> \<open>0 < p\<close> by simp
  have "(M * C + 1)^p < (C+1)^q"
    unfolding C_def R_def
    by (rule siegel_exponent_count[OF \<open>0 < p\<close> \<open>p < q\<close> \<open>0 < M\<close>])
  then have "Suc (q * nat (max 1 Bnd) * C)^p < Suc C^q"
    unfolding M_def by simp
  then obtain x where x: "x \<in> carrier_vec q" "x \<noteq> 0\<^sub>v q"
    "A *\<^sub>v x = 0\<^sub>v p" "x \<in> Bounded_vec (int C)"
    using exists_ne_zero_int_vec_bounded_kernel_card_sharp[OF assms]
    by blast
  have "real C \<le> R"
    unfolding C_def using \<open>0 < M\<close> by (simp add: R_def of_nat_floor)
  have R_eq: "R = (real q * real_of_int (max 1 Bnd)) powr (p / real (q-p))"
    unfolding R_def M_def by simp
  show ?thesis
  proof (intro exI conjI allI impI)
    show "x \<in> carrier_vec q" "x \<noteq> 0\<^sub>v q" "A *\<^sub>v x = 0\<^sub>v p"
      using x by auto
    fix j assume "j < q"
    with x have "\<bar>x $ j\<bar> \<le> int C"
      by (simp add: Bounded_vec_def)
    then have "real_of_int \<bar>x $ j\<bar> \<le> C"
      by simp
    also have "... \<le> R" by fact
    finally show "real_of_int \<bar>x $ j\<bar> \<le> (real q * of_int (max 1 Bnd)) powr (p / real (q-p))"
      unfolding R_eq .
  qed
qed

end
