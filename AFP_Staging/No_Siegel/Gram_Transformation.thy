theory Gram_Transformation
  imports Inert_Rows
begin

lemma green_bilinear_double_sum:
  fixes \<alpha> \<beta> :: "nat \<Rightarrow> int"
    and x y :: "nat \<Rightarrow> 'i \<Rightarrow> int"
  shows "(\<Sum>t\<in>I. (\<Sum>c<n. \<alpha> c * x c t) * (\<Sum>e<n. \<beta> e * y e t)) =
    (\<Sum>c<n. \<Sum>e<n. \<alpha> c * \<beta> e * (\<Sum>t\<in>I. x c t * y e t))" (is "?lhs = ?rhs")
proof -
  have point: "(\<Sum>c<n. \<alpha> c * x c t) * (\<Sum>e<n. \<beta> e * y e t) =
    (\<Sum>c<n. \<Sum>e<n. \<alpha> c * \<beta> e * (x c t * y e t))"
    for t
  proof -
    have "(\<Sum>c<n. \<alpha> c * x c t) * (\<Sum>e<n. \<beta> e * y e t) = (\<Sum>c<n. \<Sum>e<n. (\<alpha> c * x c t) * (\<beta> e * y e t))"
      using sum_product by blast
    also have "... = (\<Sum>c<n. \<Sum>e<n. \<alpha> c * \<beta> e * (x c t * y e t))"
      by (auto simp: algebra_simps)
    finally show ?thesis .
  qed
  have "?lhs = (\<Sum>t\<in>I. \<Sum>c<n. \<Sum>e<n. \<alpha> c * \<beta> e * (x c t * y e t))"
    by (rule sum.cong[OF refl]) (rule point)
  also have "... = (\<Sum>c<n. \<Sum>t\<in>I. \<Sum>e<n. \<alpha> c * \<beta> e * (x c t * y e t))"
    by (rule sum.swap)
  also have "... = (\<Sum>c<n. \<Sum>e<n. \<Sum>t\<in>I. \<alpha> c * \<beta> e * (x c t * y e t))"
    by (rule sum.cong[OF refl]) (rule sum.swap)
  also have "... = ?rhs"
    by (auto simp: sum_distrib_left)
  finally show ?thesis .
qed

definition green_row_combination ::
  "int mat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'i \<Rightarrow> int \<times> int) \<Rightarrow> nat \<Rightarrow> 'i \<Rightarrow> int \<times> int" where
  "green_row_combination U n f a t =
    ((\<Sum>c<n. U $$ (a,c) * fst (f c t)), (\<Sum>c<n. U $$ (a,c) * snd (f c t)))"

lemma green_gram_entry_linear_transform:
  fixes U :: "int mat"
    and f f' :: "nat \<Rightarrow> 'i \<Rightarrow> int \<times> int"
  assumes row_a: "\<And>t. t \<in> I \<Longrightarrow> f' a t = green_row_combination U n f a t"
    and row_b: "\<And>t. t \<in> I \<Longrightarrow> f' b t = green_row_combination U n f b t"
  shows "green_gram_entry d I f' a b =
    (\<Sum>c<n. \<Sum>e<n. U $$ (a,c) * U $$ (b,e) * green_gram_entry d I f c e)"
proof -
  have coordinate: "(\<Sum>t\<in>I. q (f' a t) * q (f' b t)) =
    (\<Sum>c<n. \<Sum>e<n. U $$ (a,c) * U $$ (b,e) * (\<Sum>t\<in>I. q (f c t) * q (f e t)))"
    if "q = fst \<or> q = snd" for q :: "int \<times> int \<Rightarrow> int"
    using that by (auto simp: row_a row_b green_row_combination_def green_bilinear_double_sum
        cong: sum.cong)
  have entry: "green_gram_entry d I g i j =
    2 * ((\<Sum>t\<in>I. fst (g i t) * fst (g j t)) + \<bar>d\<bar> * (\<Sum>t\<in>I. snd (g i t) * snd (g j t)))"
    for g :: "nat \<Rightarrow> 'i \<Rightarrow> int \<times> int" and i j
    by (simp add: green_gram_entry_def green_quad_coeff_pair_def sum.distrib sum_distrib_left algebra_simps)
  show ?thesis unfolding entry
    by (simp add: coordinate sum.distrib sum_distrib_left algebra_simps)
qed

lemma green_matrix_mult_entry:
  includes green_gram_vector_syntax
  fixes A B :: "int mat"
  assumes A: "A \<in> carrier_mat m n"
    and B: "B \<in> carrier_mat n r"
    and "i < m" and "j < r"
  shows "(A*B) $$ (i,j) = (\<Sum>k<n. A $$ (i,k) * B $$ (k,j))" (is "_ = ?rhs")
proof -
  note dims = carrier_matD[OF A] carrier_matD[OF B]
  have dot: "(A*B) $$ (i,j) = row A i \<bullet> col B j"
    using dims \<open>i < m\<close> \<open>j < r\<close> by simp
  have cv: "dim_vec (col B j) = n" using dims by simp
  have sum0: "row A i \<bullet> col B j = (\<Sum>k=0..<n. row A i $ k * col B j $ k)"
    unfolding scalar_prod_def cv by simp
  have "row A i \<bullet> col B j = ?rhs"
    unfolding sum0
    using dims \<open>i < m\<close> \<open>j < r\<close> by (simp add: atLeast0LessThan)
  with dot show ?thesis by simp
qed

lemma green_matrix_congruence_entry:
  fixes U G :: "int mat"
  assumes U: "U \<in> carrier_mat n n"
    and G: "G \<in> carrier_mat n n"
    and "a < n" and "b < n"
  shows "(U*G*transpose_mat U) $$ (a,b) =
    (\<Sum>c<n. \<Sum>e<n. U $$ (a,c) * U $$ (b,e) * G $$ (c,e))" (is "?lhs = ?rhs")
proof -
  have UG: "U*G \<in> carrier_mat n n" using U G by simp
  have UT: "transpose_mat U \<in> carrier_mat n n" using U by simp
  have first0: "?lhs = (\<Sum>e<n. (U*G) $$ (a,e) * (transpose_mat U) $$ (e,b))"
    by (rule green_matrix_mult_entry[OF UG UT \<open>a < n\<close> \<open>b < n\<close>])
  have first: "?lhs = (\<Sum>e<n. (U*G) $$ (a,e) * U $$ (b,e))"
    unfolding first0
    by (rule sum.cong[OF refl]) (use U \<open>b < n\<close> in auto)
  have second: "(U*G) $$ (a,e) = (\<Sum>c<n. U $$ (a,c) * G $$ (c,e))"
    if "e < n" for e
    by (rule green_matrix_mult_entry[OF U G \<open>a < n\<close> that])
  have "?lhs = (\<Sum>e<n. (\<Sum>c<n. U $$ (a,c) * G $$ (c,e)) * U $$ (b,e))"
    using first second by force
  also have "... = (\<Sum>e<n. \<Sum>c<n. (U $$ (a,c) * G $$ (c,e)) * U $$ (b,e))"
    by (simp only: sum_distrib_right)
  also have "... = (\<Sum>e<n. \<Sum>c<n. U $$ (a,c) * U $$ (b,e) * G $$ (c,e))"
    by (intro sum.cong) (auto simp: mult_ac)
  also have "... = ?rhs"
    by (rule sum.swap)
  finally show ?thesis .
qed

context
  fixes U :: "int mat" and n :: nat and I :: "'i set"
    and f f' :: "nat \<Rightarrow> 'i \<Rightarrow> int \<times> int"
  assumes U: "U \<in> carrier_mat n n"
    and rows: "\<And>a t. a < n \<Longrightarrow> t \<in> I \<Longrightarrow> f' a t = green_row_combination U n f a t"
begin

lemma green_indexed_gram_matrix_congruence:
  "green_gram_matrix d I f' [0..<n] =
    U * green_gram_matrix d I f [0..<n] * transpose_mat U" (is "?lhs = ?rhs")
proof -
  let ?G = "green_gram_matrix d I f [0..<n]"
  have G: "?G \<in> carrier_mat n n" and G': "?lhs \<in> carrier_mat n n"
    by (simp_all add: green_gram_matrix_def)
  have rhs: "?rhs \<in> carrier_mat n n" using U G by simp
  show ?thesis
  proof (rule eq_matI)
    fix a b
    assume "a < dim_row ?rhs" "b < dim_col ?rhs"
    then have ab: "a < n" "b < n" by (simp_all only: carrier_matD[OF rhs])
    then have "?lhs $$ (a,b) = green_gram_entry d I f' a b"
      by (simp add: green_gram_matrix_entry)
    also have "\<dots> = (\<Sum>c<n. \<Sum>e<n. U $$ (a,c) * U $$ (b,e) * green_gram_entry d I f c e)"
      by (rule green_gram_entry_linear_transform[OF rows[OF ab(1)] rows[OF ab(2)]])
    also have "\<dots> = ?rhs $$ (a,b)"
      unfolding green_matrix_congruence_entry[OF U G ab]
      by (intro sum.cong; simp add: green_gram_matrix_entry)
    finally show "?lhs $$ (a,b) = ?rhs $$ (a,b)" .
  qed (simp_all only: carrier_matD[OF G'] carrier_matD[OF rhs])
qed

lemma green_indexed_gram_determinant_congruence:
  assumes "det U = 1"
  shows "green_gram_determinant d I f' [0..<n] = green_gram_determinant d I f [0..<n]"
proof -
  let ?G = "green_gram_matrix d I f [0..<n]"
  have G: "?G \<in> carrier_mat n n" by (simp add: green_gram_matrix_def)
  have UT: "transpose_mat U \<in> carrier_mat n n" and UG: "U * ?G \<in> carrier_mat n n"
    using U G by simp_all
  show ?thesis
    unfolding green_gram_determinant_def green_indexed_gram_matrix_congruence
    by (simp only: Determinant.det_mult[OF UG UT] Determinant.det_mult[OF U G]
        Determinant.det_transpose[OF U] assms mult_1_left mult_1_right)
qed

end

lemma green_gram_matrix_reindex_nth:
  "green_gram_matrix d I (\<lambda>a t. f (ks ! a) t) [0..<length ks] =
    green_gram_matrix d I f ks"
  by (rule eq_matI) (simp_all add: green_gram_matrix_def green_gram_entry_def)

lemma green_gram_determinant_reindex_nth:
  "green_gram_determinant d I (\<lambda>a t. f (ks ! a) t) [0..<length ks] =
    green_gram_determinant d I f ks"
  by (simp add: green_gram_determinant_def green_gram_matrix_reindex_nth)

end
