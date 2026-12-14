theory Inert_Determinant_Transfer
  imports Gram_Transformation
begin

section \<open>The triangular row transformation\<close>

lemma green_row_order_nth_index:
  assumes "r < R" and "s < S"
  shows "r*S+s < length (green_row_order R S)"
    and "green_row_order R S ! (r*S+s) = (r,s)"
proof -
  have "0 < S" using \<open>s < S\<close> by linarith
  have lt: "r*S+s < R*S"
  proof -
    have "r*S+s < (r+1)*S" using \<open>s < S\<close> by (simp add: algebra_simps)
    also have "... \<le> R*S" using \<open>r < R\<close> by (intro mult_right_mono; simp)
    finally show ?thesis .
  qed
  then show "r*S+s < length (green_row_order R S)" by simp
  show "green_row_order R S ! (r*S+s) = (r,s)"
    using lt assms \<open>0 < S\<close> by (simp add: green_row_order_def product_nth)
qed

lemma green_row_order_nth_components:
  assumes "a < R*S"
  shows "green_row_order R S ! a = (a div S, a mod S)"
proof -
  have "0 < S" using assms by (cases S) auto
  with assms have "a div S < R" by (simp add: div_less_iff_less_mult)
  have "a mod S < S" using \<open>0 < S\<close> by simp
  show ?thesis using assms \<open>a div S < R\<close> \<open>a mod S < S\<close>
    by (simp add: green_row_order_def product_nth)
qed

lemma green_inert_lower_row_index:
  assumes "0 < p" and "r < R" and "s < S"
    and i: "0 < i" "i \<le> green_inert_h p S (r,s)"
    and b: "b = (r-p*i)*S+(s+i)"
    and a: "a = r*S+s"
  shows "b < a" "green_row_order R S ! b = (r-p*i,s+i)"
proof -
  have rr: "r-p*i < r" and "s+i < S"
    by (rule green_inert_h_lower_row[OF \<open>0 < p\<close> \<open>s < S\<close> i])+
  have rpi: "r-p*i < R" using rr \<open>r < R\<close> by linarith
  show "green_row_order R S ! b = (r-p*i,s+i)"
    unfolding b by (rule green_row_order_nth_index(2)[OF rpi \<open>s+i < S\<close>])
  have "b < (r-p*i+1)*S"
    unfolding b using \<open>s+i < S\<close> by (simp add: algebra_simps)
  also have "... \<le> r*S" using rr by (intro mult_right_mono; simp)
  also have "... \<le> a" unfolding a by simp
  finally show "b < a" .
qed

lemma green_row_order_nth_bounds:
  assumes "a < R*S"
  shows "fst (green_row_order R S ! a) < R"
    and "snd (green_row_order R S ! a) < S"
proof -
  have al: "a < length (green_row_order R S)" using assms by simp
  have "green_row_order R S ! a \<in> green_row_indices R S"
    using nth_mem[OF al] by simp
  then show "fst (green_row_order R S ! a) < R"
    "snd (green_row_order R S ! a) < S"
    by (auto simp: green_row_indices_def)
qed

lemma green_row_order_nth_index_eq:
  assumes "a < R*S"
  shows "a = fst (green_row_order R S ! a)*S + snd (green_row_order R S ! a)"
  using green_row_order_nth_components[OF assms]
    div_mult_mod_eq[of a S]
  by (simp add: mult.commute)

definition green_row_transform_matrix ::
  "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int mat" where
  "green_row_transform_matrix p R S =
    mat (R*S) (R*S) (\<lambda>(a,b).
      let (r,s) = green_row_order R S ! a;
          h = green_inert_h p S (r,s)
      in if a=b then 1 else
        (\<Sum>i\<in>{1..h}. if b=(r-p*i)*S+(s+i)
           then (-1::int)^i * int (h choose i) else 0))"

lemma green_row_transform_matrix_carrier [simp]:
  "green_row_transform_matrix p R S \<in> carrier_mat (R*S) (R*S)"
  by (simp add: green_row_transform_matrix_def)

lemma green_row_transform_matrix_diag:
  assumes "a < R*S"
  shows "green_row_transform_matrix p R S $$ (a,a) = 1"
  using assms by (simp add: green_row_transform_matrix_def Let_def
    split: prod.splits)

lemma green_row_transform_matrix_lower:
  assumes "0 < p" and ab: "a < b" and "b < R*S"
  shows "green_row_transform_matrix p R S $$ (a,b) = 0" (is "?lhs = _")
proof -
  have a: "a < R*S" using ab \<open>b < R*S\<close> by linarith
  let ?r = "fst (green_row_order R S ! a)"
  let ?s = "snd (green_row_order R S ! a)"
  let ?h = "green_inert_h p S (?r,?s)"
  have row_bounds: "?r < R" "?s < S"
    by (rule green_row_order_nth_bounds[OF a])+
  have ae: "a = ?r*S+?s" by (rule green_row_order_nth_index_eq[OF a])
  have neq: "b \<noteq> (?r-p*i)*S+(?s+i)" if "i \<in> {1..?h}" for i
  proof
    assume be: "b = (?r-p*i)*S+(?s+i)"
    have index_bounds: "0 < i" "i \<le> ?h" using that by auto
    have "b < a"
      by (rule green_inert_lower_row_index(1)[OF \<open>0 < p\<close> row_bounds index_bounds be ae])
    with ab show False by linarith
  qed
  have sumzero: "(\<Sum>i\<in>{1..?h}. if b=(?r-p*i)*S+(?s+i)
    then (-1::int)^i * int (?h choose i) else 0) = 0"
    by (rule sum.neutral) (use neq in auto)
  have "a \<noteq> b" using ab by simp
  with a \<open>b < R*S\<close> have "?lhs =
      (\<Sum>i\<in>{1..?h}. if b=(?r-p*i)*S+(?s+i)
        then (-1::int)^i * int (?h choose i) else 0)"
    by (simp only: green_row_transform_matrix_def index_mat
      case_prod_beta Let_def fst_conv snd_conv if_False)
  with sumzero show ?thesis by simp
qed

lemma green_row_transform_matrix_det:
  assumes "0 < p"
  shows "det (green_row_transform_matrix p R S) = 1"
proof -
  let ?U = "green_row_transform_matrix p R S"
  have tri: "det ?U = prod_list (diag_mat ?U)"
    by (rule det_lower_triangular[OF _ green_row_transform_matrix_carrier])
      (use green_row_transform_matrix_lower[OF assms] in auto)
  have diag: "(\<Prod>i=0..<R*S. ?U $$ (i,i)) = (1::int)"
    by (rule trans[OF prod.cong[OF refl]])
      (auto simp: green_row_transform_matrix_diag)
  have dims: "dim_row ?U = R*S"
    by (simp add: green_row_transform_matrix_def)
  show ?thesis
    using tri diag by (simp add: prod_list_diag_prod dims)
qed

lemma green_row_transform_matrix_action:
  fixes f :: "nat \<Rightarrow> int"
  assumes "0 < p" and a: "a < R*S"
    and k: "k = green_row_order R S ! a"
    and h: "h = green_inert_h p S k"
  shows "(\<Sum>b<R*S. green_row_transform_matrix p R S $$ (a,b) * f b) =
    f a + (\<Sum>i\<in>{1..h}.
      ((-1::int)^i * int (h choose i)) *
        f ((fst k-p*i)*S+(snd k+i)))"
proof -
  let ?U = "green_row_transform_matrix p R S"
  let ?r = "fst k"
  let ?s = "snd k"
  let ?c = "\<lambda>i. (-1::int)^i * int (h choose i)"
  let ?b = "\<lambda>i. (?r-p*i)*S+(?s+i)"
  have row_bounds: "?r < R" "?s < S"
    unfolding k by (rule green_row_order_nth_bounds[OF a])+
  have ae: "a = ?r*S+?s"
    unfolding k by (rule green_row_order_nth_index_eq[OF a])
  have lower: "?b i < a" if "i \<in> {1..h}" for i
  proof -
    have "0 < i" using that by simp
    have ih: "i \<le> green_inert_h p S (?r,?s)"
      using that h by simp
    show ?thesis
      by (rule green_inert_lower_row_index(1)[OF \<open>0 < p\<close> row_bounds \<open>0 < i\<close> ih refl ae])
  qed
  have bbound: "?b i < R*S" if "i \<in> {1..h}" for i
    using lower[OF that] a by linarith
  have ne: "a \<noteq> ?b i" if "i \<in> {1..h}" for i
    using lower[OF that] by linarith
  have diagzero: "(\<Sum>i\<in>{1..h}. if a=?b i then ?c i else 0) = 0"
    by (rule sum.neutral; use ne in simp)
  have entry: "?U $$ (a,b) =
    (if b=a then 1 else 0) + (\<Sum>i\<in>{1..h}. if b=?b i then ?c i else 0)"
    if "b < R*S" for b
  proof -
    have "?U $$ (a,b) =
        (if a=b then 1 else (\<Sum>i\<in>{1..h}. if b=?b i then ?c i else 0))"
      using a that by (simp add: green_row_transform_matrix_def case_prod_beta Let_def
        flip: k h cong: if_cong sum.cong)
    with diagzero show ?thesis by (cases "a=b") simp_all
  qed
  have select: "(\<Sum>b<R*S. (if b=t then c else 0) * f b) = c * f t"
    if "t < R*S" for t c
  proof -
    have "(if b=t then c else 0) * f b = (if b=t then c * f t else 0)" for b
      by (cases "b=t") simp_all
    then show ?thesis using that by simp
  qed
  have singled: "(\<Sum>b<R*S. (if b=?b i then ?c i else 0) * f b) = ?c i * f (?b i)"
    if "i \<in> {1..h}" for i
    by (rule select[OF bbound[OF that]])
  have diag: "(\<Sum>b<R*S. (if b=a then 1 else 0) * f b) = f a"
    using select[OF a, of 1] by (simp only: mult_1_left)
  have swap: "(\<Sum>b<R*S. \<Sum>i\<in>{1..h}. (if b=?b i then ?c i else 0) * f b) =
    (\<Sum>i\<in>{1..h}. \<Sum>b<R*S. (if b=?b i then ?c i else 0) * f b)"
    by (rule sum.swap)
  have "(\<Sum>b<R*S. ?U $$ (a,b) * f b) =
      (\<Sum>b<R*S. ((if b=a then 1 else 0) +
        (\<Sum>i\<in>{1..h}. if b=?b i then ?c i else 0)) * f b)"
    by (rule sum.cong[OF refl]) (use entry in auto)
  also have "... =
      (\<Sum>b<R*S. (if b=a then 1 else 0) * f b) +
      (\<Sum>b<R*S. (\<Sum>i\<in>{1..h}.
        (if b=?b i then ?c i else 0) * f b))"
    by (simp only: distrib_right sum_distrib_right sum.distrib)
  also have "... =
    f a + (\<Sum>i\<in>{1..h}. (\<Sum>b<R*S. (if b=?b i then ?c i else 0) * f b))"
    using diag swap by simp
  also have "... = f a + (\<Sum>i\<in>{1..h}. ?c i * f (?b i))"
    by (rule arg_cong[where f="\<lambda>x. f a + x"])
      (rule sum.cong[OF refl], rule singled, assumption)
  finally show ?thesis .
qed

lemma green_row_transform_matrix_action_binomial:
  fixes f :: "nat \<Rightarrow> int"
  assumes "0 < p" and "a < R*S"
    and k: "k = green_row_order R S ! a"
    and "h = green_inert_h p S k"
  shows "(\<Sum>b<R*S. green_row_transform_matrix p R S $$ (a,b) * f b) =
    (\<Sum>i\<le>h. ((-1::int)^i * int (h choose i)) * f ((fst k-p*i)*S+(snd k+i)))"
    (is "?lhs = _")
proof -
  let ?g = "\<lambda>i. ((-1::int)^i * int (h choose i)) * f ((fst k-p*i)*S+(snd k+i))"
  have action: "?lhs = f a + (\<Sum>i\<in>{1..h}. ?g i)"
    by (rule green_row_transform_matrix_action[OF assms])
  have "a = fst k*S+snd k"
    unfolding k by (rule green_row_order_nth_index_eq[OF \<open>a < R*S\<close>])
  then have "?g 0 = f a" by simp
  have "(\<Sum>i\<le>h. ?g i) = ?g 0 + (\<Sum>i\<in>{1..h}. ?g i)"
  proof -
    have eq: "{..h} - {0} = {1..h}" by auto
    have "(\<Sum>i\<le>h. ?g i) = ?g 0 + (\<Sum>i\<in>{..h}-{0}. ?g i)"
      by (rule sum.remove) simp_all
    then show ?thesis by (simp only: eq)
  qed
  with action \<open>?g 0 = f a\<close> show ?thesis by simp
qed

section \<open>Determinant transfer and valuation\<close>

lemma green_quad_coeff_int_linear:
  assumes "cpx_sqrt d \<notin> Rats"
  shows "green_quad_coeff d (\<Sum>i\<in>I. of_int (c i) * green_quad_embed d (f i)) =
    ((\<Sum>i\<in>I. c i * fst (f i)), (\<Sum>i\<in>I. c i * snd (f i)))"
proof -
  have embed:
    "(\<Sum>i\<in>I. of_int (c i) * green_quad_embed d (f i)) =
      green_quad_embed d ((\<Sum>i\<in>I. c i * fst (f i)), (\<Sum>i\<in>I. c i * snd (f i)))"
    by (simp add: green_quad_embed_def sum.distrib sum_distrib_left
      algebra_simps)
  show ?thesis by (simp add: embed green_quad_coeff_embed[OF assms])
qed

lemma (in green_quadratic_character) green_transformed_row_coeff_binomial:
  assumes "0 < p"
    and grid: "P \<in> green_lattice_grid d N"
    and h: "h = green_inert_h p S (r,s)"
  shows "green_transformed_row_coeff d p S (r,s) (P,j) =
    ((\<Sum>i\<le>h. ((-1::int)^i * int (h choose i)) *
       fst (green_row_gram_coeff d (r-p*i,s+i) (P,j))),
     (\<Sum>i\<le>h. ((-1::int)^i * int (h choose i)) *
       snd (green_row_gram_coeff d (r-p*i,s+i) (P,j))))"
proof -
  have "p*h \<le> r"
  proof -
    have "p*h \<le> p*(r div p)" using h by (simp add: green_inert_h_def)
    also have "... \<le> r"
      using div_mult_mod_eq[of r p] by (simp add: mult.commute)
    finally show ?thesis .
  qed
  have row: "green_quad_embed d (green_row_gram_coeff d (r-p*i,s+i) (P,j)) =
    green_row_value (r-p*i,s+i) j P" for i
    by (simp add: green_row_gram_coeff_def
      green_quad_embed_coeff[OF green_lattice_grid_row_quadratic_integer[OF grid]])
  have "poly ((pderiv ^^ j)
      (green_transformed_row_poly p h r s (snd P))) (fst P) =
    (\<Sum>i\<le>h. of_int ((-1::int)^i * int (h choose i)) *
      green_quad_embed d (green_row_gram_coeff d (r-p*i,s+i) (P,j)))"
    using green_transformed_row_value_expand[OF \<open>p*h \<le> r\<close>, where j=j and s=s and P=P]
    by (simp add: row)
  moreover have "green_quad_coeff d
      (\<Sum>i\<le>h. of_int ((-1::int)^i * int (h choose i)) *
        green_quad_embed d (green_row_gram_coeff d (r-p*i,s+i) (P,j))) =
    ((\<Sum>i\<le>h. ((-1::int)^i * int (h choose i)) *
        fst (green_row_gram_coeff d (r-p*i,s+i) (P,j))),
     (\<Sum>i\<le>h. ((-1::int)^i * int (h choose i)) *
        snd (green_row_gram_coeff d (r-p*i,s+i) (P,j))))"
    by (rule green_quad_coeff_int_linear[OF lattice_slope_irrational])
  ultimately show ?thesis
    using h by (simp add: green_transformed_row_coeff_def)
qed

lemma green_inert_row_shift_nth:
  assumes "0 < p" and a: "a < R*S"
    and k: "k = green_row_order R S ! a"
    and h: "h = green_inert_h p S k"
    and "i \<le> h"
  shows "green_row_order R S ! ((fst k-p*i)*S+(snd k+i)) = (fst k-p*i,snd k+i)"
proof (cases "i=0")
  case True
  have "a = fst k*S+snd k"
    unfolding k by (rule green_row_order_nth_index_eq[OF a])
  with k True show ?thesis by simp
next
  case False
  have row_bounds: "fst k < R" "snd k < S"
    unfolding k by (rule green_row_order_nth_bounds[OF a])+
  have ae: "a = fst k*S+snd k"
    unfolding k by (rule green_row_order_nth_index_eq[OF a])
  have "0 < i" using False by simp
  have ih: "i \<le> green_inert_h p S (fst k,snd k)"
    using \<open>i \<le> h\<close> h by simp
  show ?thesis
    by (rule green_inert_lower_row_index(2)[OF \<open>0 < p\<close> row_bounds \<open>0 < i\<close> ih refl ae])
qed

lemma (in green_quadratic_character) green_transformed_coeff_matrix_row:
  assumes p: "0 < p"
    and grid: "P \<in> green_lattice_grid d N"
    and "a < R*S"
  shows "green_transformed_row_coeff d p S
      (green_row_order R S ! a) (P,j) =
    ((\<Sum>b<R*S. green_row_transform_matrix p R S $$ (a,b) *
        fst (green_row_gram_coeff d (green_row_order R S ! b) (P,j))),
     (\<Sum>b<R*S. green_row_transform_matrix p R S $$ (a,b) *
        snd (green_row_gram_coeff d (green_row_order R S ! b) (P,j))))"
proof -
  let ?k = "green_row_order R S ! a"
  let ?h = "green_inert_h p S ?k"
  let ?U = "green_row_transform_matrix p R S"
  let ?b = "\<lambda>i. (fst ?k-p*i)*S+(snd ?k+i)"
  let ?c = "\<lambda>i. (-1::int)^i * int (?h choose i)"
  have index: "green_row_order R S ! ?b i = (fst ?k-p*i,snd ?k+i)"
    if "i \<le> ?h" for i
    by (rule green_inert_row_shift_nth[OF p \<open>a < R*S\<close> refl refl that])
  have linear: "(\<Sum>b<R*S. ?U $$ (a,b) *
      q (green_row_gram_coeff d (green_row_order R S ! b) (P,j))) =
    (\<Sum>i\<le>?h. ?c i *
      q (green_row_gram_coeff d (fst ?k-p*i,snd ?k+i) (P,j)))"
    for q :: "int \<times> int \<Rightarrow> int"
  proof -
    have action: "(\<Sum>b<R*S. ?U $$ (a,b) *
        q (green_row_gram_coeff d (green_row_order R S ! b) (P,j))) =
      (\<Sum>i\<le>?h. ?c i *
        q (green_row_gram_coeff d (green_row_order R S ! ?b i) (P,j)))"
      by (rule green_row_transform_matrix_action_binomial[OF p \<open>a < R*S\<close> refl refl])
    show ?thesis
      unfolding action
      by (intro sum.cong; simp add: index)
  qed
  have "green_transformed_row_coeff d p S ?k (P,j) =
      ((\<Sum>i\<le>?h. ?c i *
         fst (green_row_gram_coeff d
           (fst ?k-p*i,snd ?k+i) (P,j))),
       (\<Sum>i\<le>?h. ?c i *
         snd (green_row_gram_coeff d
           (fst ?k-p*i,snd ?k+i) (P,j))))"
  proof -
    have "green_transformed_row_coeff d p S
        (fst ?k,snd ?k) (P,j) =
      ((\<Sum>i\<le>?h. ?c i *
         fst (green_row_gram_coeff d
           (fst ?k-p*i,snd ?k+i) (P,j))),
       (\<Sum>i\<le>?h. ?c i *
         snd (green_row_gram_coeff d
           (fst ?k-p*i,snd ?k+i) (P,j))))"
      by (rule green_transformed_row_coeff_binomial[OF p grid]) simp
    then show ?thesis by simp
  qed
  then show ?thesis using linear[of fst] linear[of snd] by simp
qed

lemma (in green_quadratic_character) green_inert_gram_determinant_eq:
  assumes "0 < p"
    and P: "P \<subseteq> green_lattice_grid d N"
  shows "green_gram_determinant d (P \<times> {..<J})
      (green_transformed_row_coeff d p S) (green_row_order R S) =
    green_row_gram_determinant d P J R S"
proof -
  let ?n = "R*S"
  let ?I = "P \<times> {..<J}"
  let ?ks = "green_row_order R S"
  let ?U = "green_row_transform_matrix p R S"
  let ?f = "\<lambda>a t. green_row_gram_coeff d (?ks ! a) t"
  let ?f' = "\<lambda>a t. green_transformed_row_coeff d p S (?ks ! a) t"
  have U: "?U \<in> carrier_mat ?n ?n"
    by (rule green_row_transform_matrix_carrier)
  have "det ?U = 1" by (rule green_row_transform_matrix_det[OF \<open>0 < p\<close>])
  have linear: "fst (?f' a t) =
      (\<Sum>b<?n. ?U $$ (a,b) * fst (?f b t)) \<and>
    snd (?f' a t) =
      (\<Sum>b<?n. ?U $$ (a,b) * snd (?f b t))"
    if "a < ?n" and "t \<in> ?I" for a t
  proof -
    have grid: "fst t \<in> green_lattice_grid d N"
      using P \<open>t \<in> ?I\<close> by auto
    obtain Q j where tj: "t = (Q,j)" by (cases t) auto
    with grid have Q: "Q \<in> green_lattice_grid d N"
      by simp
    have "?f' a t =
      ((\<Sum>b<?n. ?U $$ (a,b) * fst (?f b t)),
       (\<Sum>b<?n. ?U $$ (a,b) * snd (?f b t)))"
      unfolding tj
      by (rule green_transformed_coeff_matrix_row[OF \<open>0 < p\<close> Q \<open>a < ?n\<close>])
    then show ?thesis by simp
  qed
  have "green_gram_determinant d ?I (green_transformed_row_coeff d p S) ?ks =
    green_gram_determinant d ?I ?f' [0..<?n]"
    using green_gram_determinant_reindex_nth[of d ?I "green_transformed_row_coeff d p S" ?ks]
    by simp
  also have "... = green_gram_determinant d ?I ?f [0..<?n]"
    by (rule green_indexed_gram_determinant_congruence[OF U _ _ \<open>det ?U = 1\<close>])
       (use linear in blast)+
  also have "... = green_row_gram_determinant d P J R S"
    using green_gram_determinant_reindex_nth[of d ?I "green_row_gram_coeff d" ?ks]
    by (simp add: green_row_gram_determinant_def)
  finally show ?thesis .
qed

lemma (in green_quadratic_character) green_inert_original_paper_determinant_divisible:
  assumes "prime p" and "odd p" and "chi p = -1"
    and P: "P \<subseteq> green_lattice_grid d N"
  shows "int p ^ (2 * (\<Sum>r<R. \<Sum>s<S.
      min (r div p) (S-1-s))) dvd
    green_row_gram_determinant d P J R S"
proof -
  have "0 < p" using \<open>prime p\<close> by (simp add: prime_gt_0_nat)
  have eq: "green_gram_determinant d (P \<times> {..<J})
      (green_transformed_row_coeff d p S) (green_row_order R S) =
    green_row_gram_determinant d P J R S"
    by (rule green_inert_gram_determinant_eq[OF \<open>0 < p\<close> P])
  show ?thesis
    using green_inert_transformed_paper_determinant_divisible[
      OF assms, where R=R and S=S and J=J]
    by (simp only: eq)
qed

lemma (in green_quadratic_character) green_inert_original_paper_valuation:
  assumes odd_inert: "prime p" "odd p" "chi p = -1"
    and P: "P \<subseteq> green_lattice_grid d N"
    and nonzero: "green_row_gram_determinant d P J R S \<noteq> 0"
  shows "2 * (\<Sum>r<R. \<Sum>s<S. min (r div p) (S-1-s)) \<le>
    multiplicity (int p) (green_row_gram_determinant d P J R S)"
proof -
  have "1 < p" by (rule prime_gt_1_nat[OF \<open>prime p\<close>])
  hence "p \<noteq> 1" by linarith
  hence "\<not> is_unit (int p)" by simp
  have dvd: "int p ^ (2 * (\<Sum>r<R. \<Sum>s<S.
      min (r div p) (S-1-s))) dvd
    green_row_gram_determinant d P J R S"
    by (rule green_inert_original_paper_determinant_divisible[
      OF odd_inert P])
  show ?thesis by (rule multiplicity_geI[OF nonzero \<open>\<not> is_unit (int p)\<close> dvd])
qed

end
