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
    have "(\<Sum>c<n. \<alpha> c * x c t) * (\<Sum>e<n. \<beta> e * y e t) =
      (\<Sum>c<n. (\<alpha> c * x c t) * (\<Sum>e<n. \<beta> e * y e t))"
      by (simp only: sum_distrib_right)
    also have "... = (\<Sum>c<n. \<Sum>e<n. (\<alpha> c * x c t) * (\<beta> e * y e t))"
      by (simp only: sum_distrib_left)
    also have "... = (\<Sum>c<n. \<Sum>e<n. \<alpha> c * \<beta> e * (x c t * y e t))"
      by (intro sum.cong) (auto simp: algebra_simps)
    finally show ?thesis .
  qed
  have "?lhs = (\<Sum>t\<in>I. \<Sum>c<n. \<Sum>e<n. \<alpha> c * \<beta> e * (x c t * y e t))"
    by (rule sum.cong[OF refl]) (rule point)
  also have "... = (\<Sum>c<n. \<Sum>t\<in>I. \<Sum>e<n. \<alpha> c * \<beta> e * (x c t * y e t))"
    by (rule sum.swap)
  also have "... = (\<Sum>c<n. \<Sum>e<n. \<Sum>t\<in>I. \<alpha> c * \<beta> e * (x c t * y e t))"
    by (rule sum.cong[OF refl]) (rule sum.swap)
  also have "... = ?rhs"
    by (intro sum.cong) (auto simp: sum_distrib_left)
  finally show ?thesis .
qed

lemma green_gram_entry_linear_transform:
  fixes U :: "int mat"
    and f f' :: "nat \<Rightarrow> 'i \<Rightarrow> int \<times> int"
  assumes fst_a: "\<And>t. t \<in> I \<Longrightarrow> fst (f' a t) = (\<Sum>c<n. U $$ (a,c) * fst (f c t))"
    and snd_a: "\<And>t. t \<in> I \<Longrightarrow> snd (f' a t) = (\<Sum>c<n. U $$ (a,c) * snd (f c t))"
    and fst_b: "\<And>t. t \<in> I \<Longrightarrow> fst (f' b t) = (\<Sum>e<n. U $$ (b,e) * fst (f e t))"
    and snd_b: "\<And>t. t \<in> I \<Longrightarrow> snd (f' b t) = (\<Sum>e<n. U $$ (b,e) * snd (f e t))"
  shows "green_gram_entry d I f' a b =
    (\<Sum>c<n. \<Sum>e<n. U $$ (a,c) * U $$ (b,e) * green_gram_entry d I f c e)" (is "?lhs = _")
proof -
  have coordinate:
    "(\<Sum>t\<in>I. q (f' a t) * q (f' b t)) =
      (\<Sum>c<n. \<Sum>e<n. U $$ (a,c) * U $$ (b,e) * (\<Sum>t\<in>I. q (f c t) * q (f e t)))"
    if "\<And>t. t \<in> I \<Longrightarrow> q (f' a t) = (\<Sum>c<n. U $$ (a,c) * q (f c t))"
      and "\<And>t. t \<in> I \<Longrightarrow> q (f' b t) = (\<Sum>e<n. U $$ (b,e) * q (f e t))"
    for q :: "int \<times> int \<Rightarrow> int"
    using that by (simp add: green_bilinear_double_sum)
  have xx: "(\<Sum>t\<in>I. fst (f' a t) * fst (f' b t)) =
    (\<Sum>c<n. \<Sum>e<n. U $$ (a,c) * U $$ (b,e) * (\<Sum>t\<in>I. fst (f c t) * fst (f e t)))"
    by (rule coordinate[OF fst_a fst_b])
  have yy: "(\<Sum>t\<in>I. snd (f' a t) * snd (f' b t)) =
    (\<Sum>c<n. \<Sum>e<n. U $$ (a,c) * U $$ (b,e) * (\<Sum>t\<in>I. snd (f c t) * snd (f e t)))"
    by (rule coordinate[OF snd_a snd_b])
  have entry: "green_gram_entry d I f c e =
      2 * ((\<Sum>t\<in>I. fst (f c t) * fst (f e t)) +
        \<bar>d\<bar> * (\<Sum>t\<in>I. snd (f c t) * snd (f e t)))"
    for c e
    by (simp add: green_gram_entry_def green_quad_coeff_pair_def
      sum.distrib sum_distrib_left algebra_simps)
  have entry': "?lhs =
      2 * ((\<Sum>t\<in>I. fst (f' a t) * fst (f' b t)) +
        \<bar>d\<bar> * (\<Sum>t\<in>I. snd (f' a t) * snd (f' b t)))"
    by (simp add: green_gram_entry_def green_quad_coeff_pair_def
      sum.distrib sum_distrib_left algebra_simps)
  show ?thesis
    unfolding entry' xx yy
    by (simp add: entry sum.distrib sum_distrib_left algebra_simps)
qed

lemma green_matrix_mult_entry:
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
    unfolding first by (rule sum.cong[OF refl]) (use second in auto)
  also have "... = (\<Sum>e<n. \<Sum>c<n. (U $$ (a,c) * G $$ (c,e)) * U $$ (b,e))"
    by (simp only: sum_distrib_right)
  also have "... = (\<Sum>e<n. \<Sum>c<n. U $$ (a,c) * U $$ (b,e) * G $$ (c,e))"
    by (intro sum.cong) (auto simp: mult_ac)
  also have "... = ?rhs"
    by (rule sum.swap)
  finally show ?thesis .
qed

lemma green_indexed_gram_matrix_congruence:
  fixes U :: "int mat"
    and f f' :: "nat \<Rightarrow> 'i \<Rightarrow> int \<times> int"
  assumes U: "U \<in> carrier_mat n n"
    and fst: "\<And>a t. a < n \<Longrightarrow> t \<in> I \<Longrightarrow>
      fst (f' a t) = (\<Sum>c<n. U $$ (a,c) * fst (f c t))"
    and snd: "\<And>a t. a < n \<Longrightarrow> t \<in> I \<Longrightarrow>
      snd (f' a t) = (\<Sum>c<n. U $$ (a,c) * snd (f c t))"
  shows "green_gram_matrix d I f' [0..<n] =
    U * green_gram_matrix d I f [0..<n] * transpose_mat U" (is "?lhs = _")
proof -
  let ?G = "green_gram_matrix d I f [0..<n]"
  let ?G' = "?lhs"
  have "?G \<in> carrier_mat (length [0..<n]) (length [0..<n])"
    by (rule green_gram_matrix_carrier)
  then have G: "?G \<in> carrier_mat n n"
    by (simp only: length_upt diff_zero)
  have G': "?G' \<in> carrier_mat n n"
    by (metis length_upt diff_zero green_gram_matrix_carrier)
  have "U * ?G \<in> carrier_mat n n" using U G by simp
  moreover have "transpose_mat U \<in> carrier_mat n n" using U by simp
  ultimately have rhs: "U * ?G * transpose_mat U \<in> carrier_mat n n"
    by simp
  show ?thesis
  proof (rule eq_matI)
    fix a b
    assume a: "a < dim_row (U * ?G * transpose_mat U)"
      and b: "b < dim_col (U * ?G * transpose_mat U)"
    have an: "a < n" and bn: "b < n"
      using a b rhs unfolding carrier_mat_def by auto
    have "?G' $$ (a,b) = green_gram_entry d I f' a b"
      using an bn by (simp add: green_gram_matrix_entry)
    also have "... =
      (\<Sum>c<n. \<Sum>e<n. U $$ (a,c) * U $$ (b,e) * green_gram_entry d I f c e)"
      by (rule green_gram_entry_linear_transform)
        (use fst[OF an] snd[OF an] fst[OF bn] snd[OF bn] in auto)
    also have "... = (U * ?G * transpose_mat U) $$ (a,b)"
      unfolding green_matrix_congruence_entry[OF U G an bn]
      by (intro sum.cong; simp add: green_gram_matrix_entry)
    finally show "?G' $$ (a,b) = (U * ?G * transpose_mat U) $$ (a,b)" .
  next
    show "dim_row ?G' = dim_row (U * ?G * transpose_mat U)"
      using G' rhs unfolding carrier_mat_def by auto
  next
    show "dim_col ?G' = dim_col (U * ?G * transpose_mat U)"
      using G' rhs unfolding carrier_mat_def by auto
  qed
qed

lemma green_indexed_gram_determinant_congruence:
  fixes U :: "int mat"
    and f f' :: "nat \<Rightarrow> 'i \<Rightarrow> int \<times> int"
  assumes U: "U \<in> carrier_mat n n"
    and fst: "\<And>a t. a < n \<Longrightarrow> t \<in> I \<Longrightarrow>
      fst (f' a t) = (\<Sum>c<n. U $$ (a,c) * fst (f c t))"
    and snd: "\<And>a t. a < n \<Longrightarrow> t \<in> I \<Longrightarrow>
      snd (f' a t) = (\<Sum>c<n. U $$ (a,c) * snd (f c t))"
    and "det U = 1"
  shows "green_gram_determinant d I f' [0..<n] =
    green_gram_determinant d I f [0..<n]" (is "?lhs = _")
proof -
  let ?G = "green_gram_matrix d I f [0..<n]"
  have "?G \<in> carrier_mat (length [0..<n]) (length [0..<n])"
    by (rule green_gram_matrix_carrier)
  then have G: "?G \<in> carrier_mat n n"
    by (simp only: length_upt diff_zero)
  have UT: "transpose_mat U \<in> carrier_mat n n" using U by simp
  have UG: "U*?G \<in> carrier_mat n n" using U G by simp
  have "?lhs = det (U*?G*transpose_mat U)"
    by (simp add: green_gram_determinant_def
      green_indexed_gram_matrix_congruence[OF U fst snd])
  also have "... = det U * det ?G * det (transpose_mat U)"
    by (simp only: Determinant.det_mult[OF UG UT] Determinant.det_mult[OF U G])
  also have "... = det ?G"
    by (simp add: Determinant.det_transpose[OF U] \<open>det U = 1\<close>)
  finally show ?thesis by (simp add: green_gram_determinant_def)
qed

lemma green_gram_matrix_reindex_nth:
  "green_gram_matrix d I (\<lambda>a t. f (ks ! a) t) [0..<length ks] =
    green_gram_matrix d I f ks"
proof (rule eq_matI)
  fix a b
  assume a: "a < dim_row (green_gram_matrix d I f ks)"
    and b: "b < dim_col (green_gram_matrix d I f ks)"
  have al: "a < length ks" and bl: "b < length ks"
    using a b by (auto simp: green_gram_matrix_def)
  have al': "a < length [0..<length ks]" using al by simp
  have bl': "b < length [0..<length ks]" using bl by simp
  have "green_gram_matrix d I (\<lambda>a t. f (ks ! a) t)
      [0..<length ks] $$ (a,b) =
    green_gram_entry d I f (ks ! a) (ks ! b)"
  proof -
    have "green_gram_matrix d I (\<lambda>a t. f (ks ! a) t)
        [0..<length ks] $$ (a,b) =
      green_gram_entry d I (\<lambda>a t. f (ks ! a) t)
        ([0..<length ks] ! a) ([0..<length ks] ! b)"
      by (rule green_gram_matrix_entry[OF al' bl'])
    with al bl show ?thesis
      by (simp add: green_gram_entry_def)
  qed
  moreover have "green_gram_matrix d I f ks $$ (a,b) =
    green_gram_entry d I f (ks ! a) (ks ! b)"
    by (rule green_gram_matrix_entry[OF al bl])
  ultimately show "green_gram_matrix d I (\<lambda>a t. f (ks ! a) t) [0..<length ks] $$ (a,b) =
    green_gram_matrix d I f ks $$ (a,b)"
    by simp
next
  show "dim_row (green_gram_matrix d I (\<lambda>a t. f (ks ! a) t) [0..<length ks]) =
    dim_row (green_gram_matrix d I f ks)"
    by (simp add: green_gram_matrix_def)
next
  show "dim_col (green_gram_matrix d I (\<lambda>a t. f (ks ! a) t) [0..<length ks]) =
    dim_col (green_gram_matrix d I f ks)"
    by (simp add: green_gram_matrix_def)
qed

lemma green_gram_determinant_reindex_nth:
  "green_gram_determinant d I (\<lambda>a t. f (ks ! a) t) [0..<length ks] =
    green_gram_determinant d I f ks"
  by (simp add: green_gram_determinant_def green_gram_matrix_reindex_nth)

end
