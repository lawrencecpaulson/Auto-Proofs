theory Roth_Determinant_Bounds
  imports
    Tensor_Determinant
    Roth_Index_Count
begin

lemma roth_exponent_box_add:
  assumes a: "A \<in> pjet_exponent_box m r"
    and b: "B \<in> pjet_exponent_box m s"
  shows "A+B \<in> pjet_exponent_box m (\<lambda>v. r v+s v)"
proof (rule pjet_exponent_boxI)
  show "Poly_Mapping.keys (A+B) \<subseteq> {..<m}"
    by (rule subset_trans[OF Poly_Mapping.keys_add])
      (use pjet_exponent_box_keys[OF a] pjet_exponent_box_keys[OF b] in auto)
  fix v assume "v<m"
  have "Poly_Mapping.lookup A v \<le> r v"
    by (rule pjet_exponent_box_lookup_le[OF a \<open>v<m\<close>])
  moreover have "Poly_Mapping.lookup B v \<le> s v"
    by (rule pjet_exponent_box_lookup_le[OF b \<open>v<m\<close>])
  ultimately show "Poly_Mapping.lookup (A+B) v \<le> r v+s v"
    by (simp add: lookup_add)
qed

lemma roth_box_mult:
  fixes P Q :: "rat mpoly"
  assumes pb: "pjet_poly_in_box m r P"
    and qb: "pjet_poly_in_box m s Q"
  shows "pjet_poly_in_box m (\<lambda>v. r v+s v) (P*Q)"
proof -
  have "\<forall>I\<in>Poly_Mapping.keys (mapping_of (P*Q)).
      I\<in>pjet_exponent_box m (\<lambda>v. r v+s v)"
  proof (intro ballI)
    fix I
    assume "I\<in>Poly_Mapping.keys (mapping_of (P*Q))"
    then have "I\<in>Poly_Mapping.keys (mapping_of P * mapping_of Q)"
      by (simp add: times_mpoly.rep_eq)
    with keys_mult obtain A B where "I=A+B"
      and ak: "A\<in>Poly_Mapping.keys (mapping_of P)"
      and bk: "B\<in>Poly_Mapping.keys (mapping_of Q)"
      by blast
    have a: "A\<in>pjet_exponent_box m r"
      using pb ak by (auto simp: pjet_poly_in_box_def)
    have b: "B\<in>pjet_exponent_box m s"
      using qb bk by (auto simp: pjet_poly_in_box_def)
    show "I\<in>pjet_exponent_box m (\<lambda>v. r v+s v)"
      using roth_exponent_box_add[OF a b] \<open>I=A+B\<close> by simp
  qed
  then show ?thesis by (auto simp: pjet_poly_in_box_def)
qed

lemma roth_box_one:
  "pjet_poly_in_box m (\<lambda>_. 0) (1::rat mpoly)"
  by (simp add: pjet_poly_in_box_iff_degree)

lemma roth_box_prod:
  fixes P :: "'a \<Rightarrow> rat mpoly"
  assumes "finite S"
    and "\<And>x. x\<in>S \<Longrightarrow> pjet_poly_in_box m r (P x)"
  shows "pjet_poly_in_box m (\<lambda>v. card S * r v) (\<Prod>x\<in>S. P x)"
  using assms
proof (induction S rule: finite_induct)
  case empty
  then show ?case by (simp add: roth_box_one)
next
  case (insert x S)
  have "pjet_poly_in_box m (\<lambda>v. r v + card S * r v) (P x * (\<Prod>x\<in>S. P x))"
    using insert.IH insert.prems roth_box_mult by simp
  then show ?case using insert.hyps by (simp add: algebra_simps)
qed

lemma roth_box_uminus:
  fixes P :: "rat mpoly"
  assumes "pjet_poly_in_box m r P"
  shows "pjet_poly_in_box m r (-P)"
  using assms by (simp add: pjet_poly_in_box_def MPoly_Type.uminus_mpoly.rep_eq)

lemma roth_box_sign_mult:
  fixes P :: "rat mpoly"
  assumes "pjet_poly_in_box m r P"
  shows "pjet_poly_in_box m r (signof q * P)"
  using assms by (simp add: sign_def roth_box_uminus)

lemma roth_box_det:
  fixes A :: "nat \<Rightarrow> nat \<Rightarrow> rat mpoly"
  assumes "\<forall>i<k. \<forall>j<k. pjet_poly_in_box m r (A i j)"
  shows "pjet_poly_in_box m (\<lambda>v. k*r v) (det (mat k k (\<lambda>(i,j). A i j)))"
  unfolding det_mat_expansion
proof (rule pjet_poly_in_box_sum)
  show "finite {q. q permutes {..<k}}"
    by (rule finite_permutations) simp
  fix q assume q: "q \<in> {q. q permutes {..<k}}"
  have "pjet_poly_in_box m (\<lambda>v. card {..<k}*r v) (\<Prod>i<k. A i (q i))"
    by (rule roth_box_prod)
      (use assms q in \<open>auto simp: permutes_bounded\<close>)
  then have "pjet_poly_in_box m (\<lambda>v. k*r v) (\<Prod>i<k. A i (q i))"
    by simp
  then show "pjet_poly_in_box m (\<lambda>v. k*r v) (signof q * (\<Prod>i<k. A i (q i)))"
    by (rule roth_box_sign_mult)
qed

section \<open>Integral representatives of Hasse determinants\<close>

lemma roth_hasse_cast:
  fixes P :: "int mpoly"
  shows "replace_coeff of_int (pjet_hasse J P) =
    (pjet_hasse J (replace_coeff of_int P) :: rat mpoly)"
  by (simp add: coeff_eq[symmetric] fun_eq_iff
    pjet_hasse_coeff_exact coeff_replace_coeff)

lemma roth_hasse_smult:
  fixes P :: "rat mpoly"
  shows "pjet_hasse J (MPoly_Type.smult c P) =
    MPoly_Type.smult c (pjet_hasse J P)"
  by (simp add: coeff_eq[symmetric] fun_eq_iff
    pjet_hasse_coeff_exact pjet_coeff_smult
    mult.assoc mult.left_commute)

lemma roth_det_cast:
  fixes A :: "nat \<Rightarrow> nat \<Rightarrow> int mpoly"
  shows "replace_coeff of_int
    (det (mat k k (\<lambda>(i,j). A i j))) =
    (det (mat k k (\<lambda>(i,j).
      replace_coeff of_int (A i j))) :: rat mpoly)"
proof -
  interpret cast: comm_ring_hom
    "replace_coeff of_int :: int mpoly \<Rightarrow> rat mpoly"
    by (unfold_locales; simp add: pjet_replace_coeff_zero
      pjet_replace_coeff_one replace_coeff_add pjet_replace_coeff_mult)
  have "map_mat (replace_coeff of_int)
      (mat k k (\<lambda>(i,j). A i j)) =
    mat k k (\<lambda>(i,j). replace_coeff of_int (A i j))"
    by (simp add: mat_eq_iff)
  then show ?thesis
    using cast.hom_det[of "mat k k (\<lambda>(i,j). A i j)"] by metis
qed

lemma roth_det_smult:
  fixes A :: "nat \<Rightarrow> nat \<Rightarrow> rat mpoly"
  shows "det (mat k k (\<lambda>(i,j).
      MPoly_Type.smult c (A i j))) =
    MPoly_Type.smult (c^k)
      (det (mat k k (\<lambda>(i,j). A i j)))"
    (is "?lhs = ?rhs")
proof -
  have "mat k k (\<lambda>(i,j). MPoly_Type.smult c (A i j)) =
    (Const c) \<cdot>\<^sub>m (mat k k (\<lambda>(i,j). A i j))"
    by (simp add: mat_eq_iff smult_conv_mult pjet_Const_monom)
  then have "?lhs =
    det ((Const c) \<cdot>\<^sub>m
      (mat k k (\<lambda>(i,j). A i j)))"
    by simp
  also have "det ((Const c) \<cdot>\<^sub>m
      (mat k k (\<lambda>(i,j). A i j))) =
    (Const c)^k * det (mat k k (\<lambda>(i,j). A i j))"
    by simp
  also have "\<dots> = ?rhs"
    by (simp only: pjet_Const_power smult_conv_mult
      pjet_Const_monom[symmetric])
  finally show ?thesis .
qed

lemma roth_hasse_det_rep:
  fixes P :: "rat mpoly" and Q :: "int mpoly"
  assumes "pheight_integral_rep P Q"
  shows "pheight_integral_rep
    (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) P)))
    (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) Q)))"
proof -
  obtain c :: rat where "c \<noteq> 0"
    and eq: "replace_coeff of_int Q = MPoly_Type.smult c P"
    using assms by (auto simp: pheight_integral_rep_def)
  have heq: "replace_coeff of_int
    (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) Q))) =
    MPoly_Type.smult (c^k)
      (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) P)))"
    by (simp add: roth_det_cast roth_hasse_cast eq
      roth_hasse_smult roth_det_smult)
  show ?thesis unfolding pheight_integral_rep_def
    by (rule exI[of _ "c^k"]) (use \<open>c \<noteq> 0\<close> heq in simp)
qed

lemma roth_proj_height_hasse_det_le:
  fixes P :: "rat mpoly" and Q :: "int mpoly"
  assumes "pheight_integral_rep P Q"
  shows "pheight_proj_height
      (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) P))) \<le>
    pheight_int_coeff_sup
      (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) Q)))"
  by (rule pheight_proj_height_le[OF roth_hasse_det_rep[OF assms]])

section \<open>Coefficient bounds for one Hasse derivative\<close>

lemma roth_int_coeff_sup_le:
  fixes P :: "int mpoly"
  assumes "1 \<le> H"
    and "\<And>I. nat \<bar>MPoly_Type.coeff P I\<bar> \<le> H"
  shows "pheight_int_coeff_sup P \<le> H"
  using assms
  by (auto simp: pheight_int_coeff_sup_def pheight_coeffs_eq Max_le_iff)

lemma roth_hasse_coeff_sup:
  fixes P :: "int mpoly"
  assumes "pjet_poly_in_box m r P"
  shows "pheight_int_coeff_sup (pjet_hasse J P) \<le>
    2 ^ (\<Sum>v<m. r v) * pheight_int_coeff_sup P"
proof (rule roth_int_coeff_sup_le)
  show "1 \<le> 2 ^ (\<Sum>v<m. r v) * pheight_int_coeff_sup P"
    using pheight_int_coeff_sup_ge_one[of P] by simp
  fix I
  have b: "\<bar>MPoly_Type.coeff (pjet_hasse J P) I\<bar> \<le>
    int (2 ^ (\<Sum>v<m. r v)) *
      \<bar>MPoly_Type.coeff P (I+J)\<bar>"
    by (rule roth_hasse_coeff_bound[OF assms])
  have "nat \<bar>MPoly_Type.coeff P (I+J)\<bar> \<le> pheight_int_coeff_sup P"
    by (rule pheight_int_coeff_sup_coeff)
  then have "\<bar>MPoly_Type.coeff P (I+J)\<bar> \<le> int (pheight_int_coeff_sup P)"
    by simp
  with b have "\<bar>MPoly_Type.coeff (pjet_hasse J P) I\<bar> \<le>
    int (2 ^ (\<Sum>v<m. r v) * pheight_int_coeff_sup P)"
    by (intro order.trans[OF b] mult_left_mono) auto
  then show "nat \<bar>MPoly_Type.coeff (pjet_hasse J P) I\<bar> \<le>
    2 ^ (\<Sum>v<m. r v) * pheight_int_coeff_sup P"
    by (metis nat_int nat_mono)
qed

section \<open>Boxed primitive representatives\<close>

lemma roth_box_cast_iff:
  fixes Q :: "int mpoly"
  shows "pjet_poly_in_box m r (replace_coeff of_int Q :: rat mpoly)
    \<longleftrightarrow> pjet_poly_in_box m r Q"
proof -
  have key: "I \<in> Poly_Mapping.keys
      (mapping_of (replace_coeff of_int Q :: rat mpoly))
    \<longleftrightarrow> I \<in> Poly_Mapping.keys (mapping_of Q)"
    for I
    by (simp add: in_keys_iff coeff_def[symmetric]
      coeff_replace_coeff)
  show ?thesis by (auto simp: pjet_poly_in_box_def key)
qed

lemma roth_integral_rep_box:
  fixes P :: "rat mpoly" and Q :: "int mpoly"
  assumes box: "pjet_poly_in_box m r P"
    and rep: "pheight_integral_rep P Q"
  shows "pjet_poly_in_box m r Q"
proof -
  obtain c :: rat where
    "replace_coeff of_int Q = MPoly_Type.smult c P"
    using rep by (auto simp: pheight_integral_rep_def)
  with box have "pjet_poly_in_box m r (replace_coeff of_int Q :: rat mpoly)"
    by (simp add: mwr_box_smult)
  then show ?thesis by (simp add: roth_box_cast_iff)
qed

lemma roth_poly_sum_coeff_bound:
  fixes P :: "'x \<Rightarrow> int mpoly"
  assumes "finite S"
    and "\<And>x. x\<in>S \<Longrightarrow> \<bar>MPoly_Type.coeff (P x) I\<bar> \<le> int H"
  shows "\<bar>MPoly_Type.coeff (\<Sum>x\<in>S. P x) I\<bar> \<le> int (card S * H)"
  unfolding pjet_coeff_sum[OF \<open>finite S\<close>] of_nat_mult
  by (rule order_trans[OF sum_abs sum_bounded_above]) (use assms in auto)

lemma roth_prod_monom_general:
  fixes a :: "'x \<Rightarrow> int"
    and E :: "'x \<Rightarrow> (nat,nat) poly_mapping"
  assumes "finite S"
  shows "(\<Prod>x\<in>S. MPoly_Type.monom (E x) (a x)) =
    MPoly_Type.monom (\<Sum>x\<in>S. E x) (\<Prod>x\<in>S. a x)"
  using assms by (induction S rule: finite_induct)
    (simp_all add: MPoly_Type.mult_monom pjet_Const_monom[symmetric])

lemma roth_monom_sum_coeff_bound:
  fixes a :: "'x \<Rightarrow> int"
    and E :: "'x \<Rightarrow> (nat,nat) poly_mapping"
  assumes "finite S"
    and "\<And>x. x\<in>S \<Longrightarrow> \<bar>a x\<bar> \<le> int H"
  shows "\<bar>MPoly_Type.coeff
    (\<Sum>x\<in>S. MPoly_Type.monom (E x) (a x)) I\<bar> \<le>
    int (card S * H)"
  by (rule roth_poly_sum_coeff_bound[OF \<open>finite S\<close>])
     (use assms in \<open>simp add: More_MPoly_Type.coeff_monom when_def\<close>)

lemma roth_prod_monom_sum:
  fixes a :: "'x \<Rightarrow> 'y \<Rightarrow> int"
    and E :: "'x \<Rightarrow> 'y \<Rightarrow> (nat,nat) poly_mapping"
  assumes "finite S" and "finite B"
  shows "(\<Prod>x\<in>S. \<Sum>y\<in>B. MPoly_Type.monom (E x y) (a x y)) =
    (\<Sum>g\<in>PiE S (\<lambda>_. B).
      MPoly_Type.monom (\<Sum>x\<in>S. E x (g x))
        (\<Prod>x\<in>S. a x (g x)))"
  by (subst prod_sum_PiE) (use assms in \<open>simp_all add: roth_prod_monom_general\<close>)

lemma roth_prod_monom_sum_bound:
  fixes a :: "'x \<Rightarrow> 'y \<Rightarrow> int"
    and E :: "'x \<Rightarrow> 'y \<Rightarrow> (nat,nat) poly_mapping"
  assumes "finite S" and "finite B"
    and hb: "\<And>x y. x\<in>S \<Longrightarrow> y\<in>B \<Longrightarrow> \<bar>a x y\<bar> \<le> int H"
  shows "\<bar>MPoly_Type.coeff
    (\<Prod>x\<in>S. \<Sum>y\<in>B. MPoly_Type.monom (E x y) (a x y)) I\<bar> \<le>
    int (card (PiE S (\<lambda>_. B)) * H ^ card S)"
proof -
  have bound: "\<bar>\<Prod>x\<in>S. a x (g x)\<bar> \<le> int (H ^ card S)"
    if "g\<in>PiE S (\<lambda>_. B)" for g
  proof -
    have "\<bar>\<Prod>x\<in>S. a x (g x)\<bar> = (\<Prod>x\<in>S. \<bar>a x (g x)\<bar>)"
      by (simp add: abs_prod)
    also have "... \<le> (\<Prod>x\<in>S. int H)"
      by (rule prod_mono) (use that hb in auto)
    also have "... = int (H ^ card S)" by simp
    finally show ?thesis .
  qed
  show ?thesis unfolding roth_prod_monom_sum[OF \<open>finite S\<close> \<open>finite B\<close>]
    by (rule roth_monom_sum_coeff_bound)
      (use \<open>finite S\<close> \<open>finite B\<close> bound in \<open>auto intro: finite_PiE\<close>)
qed

lemma roth_box_sum_monom:
  fixes P :: "int mpoly"
  assumes "pjet_poly_in_box m r P"
  shows "P = (\<Sum>I\<in>pjet_exponent_box m r.
    MPoly_Type.monom I (MPoly_Type.coeff P I))"
    (is "_ = ?rhs")
proof -
  have "P = (\<Sum>I\<in>Poly_Mapping.keys (mapping_of P).
      MPoly_Type.monom I (MPoly_Type.coeff P I))"
    by (rule pjet_sum_monom)
  also have "... = ?rhs"
  proof (rule sum.mono_neutral_cong_left)
    show "finite (pjet_exponent_box m r)" by simp
    show "Poly_Mapping.keys (mapping_of P) \<subseteq> pjet_exponent_box m r"
      using assms by (simp add: pjet_poly_in_box_def)
    show "\<forall>I\<in>pjet_exponent_box m r -
      Poly_Mapping.keys (mapping_of P).
      MPoly_Type.monom I (MPoly_Type.coeff P I) = 0"
      by (simp add: coeff_keys mapping_of_inject[symmetric] mapping_of_monom zero_mpoly.rep_eq)
  qed simp
  finally show ?thesis .
qed

lemma roth_box_prod_coeff_bound:
  fixes P :: "'x \<Rightarrow> int mpoly"
  assumes "finite S"
    and box: "\<And>x. x\<in>S \<Longrightarrow> pjet_poly_in_box m r (P x)"
    and hb: "\<And>x. x\<in>S \<Longrightarrow> pheight_int_coeff_sup (P x) \<le> H"
  shows "\<bar>MPoly_Type.coeff (\<Prod>x\<in>S. P x) I\<bar> \<le>
    int (card (pjet_exponent_box m r) ^ card S * H ^ card S)"
proof -
  let ?B = "pjet_exponent_box m r"
  have pb: "P x = (\<Sum>y\<in>?B. MPoly_Type.monom y (MPoly_Type.coeff (P x) y))"
    if "x\<in>S" for x
    by (rule roth_box_sum_monom[OF box[OF that]])
  have ab: "\<bar>MPoly_Type.coeff (P x) y\<bar> \<le> int H" if "x\<in>S" for x y
  proof -
    have "nat \<bar>MPoly_Type.coeff (P x) y\<bar> \<le> pheight_int_coeff_sup (P x)"
      by (rule pheight_int_coeff_sup_coeff)
    then have "\<bar>MPoly_Type.coeff (P x) y\<bar> \<le>
      int (pheight_int_coeff_sup (P x))" by simp
    also have "... \<le> int H" using hb[OF that] by simp
    finally show ?thesis .
  qed
  have "(\<Prod>x\<in>S. P x) =
    (\<Prod>x\<in>S. \<Sum>y\<in>?B. MPoly_Type.monom y (MPoly_Type.coeff (P x) y))"
    by (rule prod.cong) (use pb in auto)
  moreover have "\<bar>MPoly_Type.coeff
    (\<Prod>x\<in>S. \<Sum>y\<in>?B. MPoly_Type.monom y (MPoly_Type.coeff (P x) y)) I\<bar> \<le>
    int (card (PiE S (\<lambda>_. ?B)) * H ^ card S)"
    by (rule roth_prod_monom_sum_bound[OF \<open>finite S\<close>]) (use ab in auto)
  ultimately show ?thesis using \<open>finite S\<close> by (simp add: card_PiE)
qed

lemma roth_abs_coeff_signof:
  fixes P :: "int mpoly"
  shows "\<bar>MPoly_Type.coeff (signof q * P) I\<bar> = \<bar>MPoly_Type.coeff P I\<bar>"
  by (simp add: sign_def MPoly_Type.coeff_def
    MPoly_Type.uminus_mpoly.rep_eq)

lemma roth_box_card_pos:
  "0 < card (pjet_exponent_box m r)"
proof -
  have "(0::(nat,nat) poly_mapping) \<in> pjet_exponent_box m r"
    by (rule pjet_exponent_boxI) simp_all
  then show ?thesis by (auto simp: card_gt_0_iff)
qed

lemma roth_hasse_box_int:
  fixes P :: "int mpoly"
  assumes "pjet_poly_in_box m r P"
  shows "pjet_poly_in_box m r (pjet_hasse J P)"
proof -
  have "pjet_poly_in_box m
      (\<lambda>v. r v - Poly_Mapping.lookup J v) (pjet_hasse J P)"
    by (rule pjet_hasse_in_box[OF assms])
  moreover have "pjet_exponent_box m
      (\<lambda>v. r v - Poly_Mapping.lookup J v)
      \<subseteq> pjet_exponent_box m r"
    by (auto simp: pjet_exponent_box_iff)
      (meson le_trans diff_le_self)
  ultimately show ?thesis by (auto simp: pjet_poly_in_box_def)
qed

lemma roth_det_coeff_bound:
  fixes A :: "nat \<Rightarrow> nat \<Rightarrow> int mpoly"
  assumes "\<And>i j. i<k \<Longrightarrow> j<k \<Longrightarrow> pjet_poly_in_box m r (A i j)"
    and "\<And>i j. i<k \<Longrightarrow> j<k \<Longrightarrow> pheight_int_coeff_sup (A i j) \<le> H"
  shows "\<bar>MPoly_Type.coeff (det (mat k k (\<lambda>(i,j). A i j))) I\<bar> \<le>
    int (fact k * (card (pjet_exponent_box m r) * H)^k)"
proof -
  let ?B = "pjet_exponent_box m r"
  let ?Q = "{q. q permutes {..<k}}"
  have "finite ?Q" by (rule finite_permutations) simp
  have cq: "card ?Q = fact k"
    by (rule card_permutations) simp_all
  have "\<bar>MPoly_Type.coeff
    (signof q * (\<Prod>i<k. A i (q i))) I\<bar> \<le>
    int ((card ?B * H)^k)"
    if "q\<in>?Q" for q
  proof -
    have "\<bar>MPoly_Type.coeff (\<Prod>i<k. A i (q i)) I\<bar> \<le>
      int (card ?B ^ card {..<k} * H ^ card {..<k})"
      by (rule roth_box_prod_coeff_bound)
        (use that assms in \<open>auto simp: permutes_bounded\<close>)
    then show ?thesis
      by (simp add: roth_abs_coeff_signof power_mult_distrib)
  qed
  with \<open>finite ?Q\<close> have "\<bar>MPoly_Type.coeff
    (\<Sum>q\<in>?Q. signof q * (\<Prod>i<k. A i (q i))) I\<bar> \<le>
    int (card ?Q * ((card ?B * H)^k))"
    by (rule roth_poly_sum_coeff_bound)
  with cq show ?thesis
    by (simp add: det_mat_expansion)
qed

lemma roth_det_coeff_sup_bound:
  fixes A :: "nat \<Rightarrow> nat \<Rightarrow> int mpoly"
  assumes box: "\<And>i j. i<k \<Longrightarrow> j<k \<Longrightarrow> pjet_poly_in_box m r (A i j)"
    and hb: "\<And>i j. i<k \<Longrightarrow> j<k \<Longrightarrow> pheight_int_coeff_sup (A i j) \<le> H"
    and "1 \<le> H"
  shows "pheight_int_coeff_sup (det (mat k k (\<lambda>(i,j). A i j))) \<le>
    fact k * (card (pjet_exponent_box m r) * H)^k"
proof (rule roth_int_coeff_sup_le)
  show "1 \<le> fact k * (card (pjet_exponent_box m r) * H)^k"
    using \<open>1 \<le> H\<close> roth_box_card_pos[of m r] by simp
  fix I
  have "\<bar>MPoly_Type.coeff (det (mat k k (\<lambda>(i,j). A i j))) I\<bar> \<le>
    int (fact k * (card (pjet_exponent_box m r) * H)^k)"
    by (rule roth_det_coeff_bound[OF box hb])
  then show "nat \<bar>MPoly_Type.coeff (det (mat k k (\<lambda>(i,j). A i j))) I\<bar> \<le>
    fact k * (card (pjet_exponent_box m r) * H)^k"
    by (metis nat_int nat_mono)
qed

lemma roth_hasse_det_coeff_sup:
  fixes Q :: "int mpoly"
  assumes "pjet_poly_in_box m r Q"
  shows "pheight_int_coeff_sup
      (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) Q))) \<le>
    fact k * (card (pjet_exponent_box m r) *
      (2^(\<Sum>v<m. r v) * pheight_int_coeff_sup Q))^k"
  by (rule roth_det_coeff_sup_bound)
    (use assms pheight_int_coeff_sup_ge_one[of Q] in
      \<open>auto intro: roth_hasse_box_int roth_hasse_coeff_sup\<close>)

lemma roth_box_scale_bound:
  assumes "C \<le> (2::nat)^R"
  shows "C * (2^R * H) \<le> 4^R * H"
proof -
  have e: "(4::nat)^R = 2^R * 2^R"
  proof -
    have "(4::nat)^R = (2*2)^R" by simp
    also have "... = 2^R * 2^R" by (rule power_mult_distrib)
    finally show ?thesis .
  qed
  show ?thesis using assms e by simp
qed

lemma roth_hasse_det_bound:
  fixes Q :: "int mpoly"
  assumes "pjet_poly_in_box m r Q"
  shows "pheight_int_coeff_sup
    (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) Q))) \<le>
    fact k * (4^(\<Sum>v<m. r v) * pheight_int_coeff_sup Q)^k"
proof -
  have b: "pheight_int_coeff_sup
    (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) Q))) \<le>
    fact k * (card (pjet_exponent_box m r) *
      (2^(\<Sum>v<m. r v) * pheight_int_coeff_sup Q))^k"
    by (rule roth_hasse_det_coeff_sup[OF assms])
  have "(card (pjet_exponent_box m r) *
      (2^(\<Sum>v<m. r v) * pheight_int_coeff_sup Q))^k \<le>
      (4^(\<Sum>v<m. r v) * pheight_int_coeff_sup Q)^k"
    by (rule power_mono[OF roth_box_scale_bound[OF roth_exponent_box_card_exp_bound]]) auto
  with b show ?thesis by (intro order_trans[OF b] mult_left_mono) auto
qed

theorem roth_hasse_det_projective_bound:
  fixes P :: "rat mpoly"
  assumes "pjet_poly_in_box m r P"
    and "P \<noteq> 0"
  shows "pheight_proj_height
    (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) P))) \<le>
    fact k * (4^(\<Sum>v<m. r v) * pheight_proj_height P)^k"
proof -
  obtain Q :: "int mpoly" where
    rep: "pheight_integral_rep P Q" and
    qb: "pjet_poly_in_box m r Q" and
    hp: "pheight_proj_height P = pheight_int_coeff_sup Q"
    using pheight_primitive_rep_exists[OF \<open>P \<noteq> 0\<close>] assms
    by (auto intro: roth_integral_rep_box
        pheight_proj_height_primitive_rep)
  have "pheight_proj_height
    (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) P))) \<le>
    pheight_int_coeff_sup
    (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) Q)))"
    by (rule roth_proj_height_hasse_det_le[OF rep])
  moreover have "pheight_int_coeff_sup
    (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) Q))) \<le>
    fact k * (4^(\<Sum>v<m. r v) * pheight_int_coeff_sup Q)^k"
    by (rule roth_hasse_det_bound[OF qb])
  ultimately show ?thesis using hp by simp
qed

section \<open>Logarithmic determinant height\<close>

lemma roth_log_det_arith:
  fixes A B :: nat
  assumes "0<A" and "0<B"
    and hb: "A \<le> fact k * (4^R * B)^k"
  shows "ln (real A) \<le>
    ln (real (fact k)) + real k * (real R * ln 4 + ln (real B))"
proof -
  have "ln (real A) \<le> ln (real (fact k * (4^R * B)^k))"
    by (rule ln_mono) (use \<open>0<A\<close> of_nat_mono[OF hb] in auto)
  moreover have "ln (real (fact k * (4^R * B)^k)) =
    ln (real (fact k)) + real k * (real R * ln 4 + ln (real B))"
    using \<open>0<B\<close> by (simp add: ln_mult ln_realpow algebra_simps)
  ultimately show ?thesis by simp
qed

theorem roth_hasse_det_log_bound:
  fixes P :: "rat mpoly"
  assumes "pjet_poly_in_box m r P"
    and "P \<noteq> 0"
  shows "pheight_proj_log_height
    (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) P))) \<le>
    ln (real (fact k)) + real k *
      (real (\<Sum>v<m. r v) * ln 4 + pheight_proj_log_height P)"
proof -
  let ?V = "det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) P))"
  have vp: "0 < pheight_proj_height ?V"
    using pheight_proj_height_ge_one[of ?V] by linarith
  have pp: "0 < pheight_proj_height P"
    using pheight_proj_height_ge_one[of P] by linarith
  show ?thesis unfolding pheight_proj_log_height_def
    by (rule roth_log_det_arith[OF vp pp roth_hasse_det_projective_bound[OF assms]])
qed

lemma roth_halving_sum:
  fixes r :: "nat \<Rightarrow> nat"
  assumes "\<And>v. Suc v < m \<Longrightarrow> 2 * r (Suc v) \<le> r v"
  shows "(\<Sum>v<m. r v) \<le> 2 * r 0"
  using assms
proof (induction m arbitrary: r)
  case 0
  then show ?case by simp
next
  case (Suc m)
  have "2 * (r \<circ> Suc) (Suc v) \<le> (r \<circ> Suc) v" if "Suc v < m" for v
    using Suc.prems[of "Suc v"] that by simp
  then have tail: "(\<Sum>v<m. r (Suc v)) \<le> 2 * r (Suc 0)"
    using Suc.IH[of "r \<circ> Suc"] by simp
  show ?case
  proof (cases "m=0")
    case True
    then show ?thesis by simp
  next
    case False
    have "2 * r (Suc 0) \<le> r 0"
      using Suc.prems[of 0] False by simp
    with tail show ?thesis
      by (simp only: sum.lessThan_Suc_shift)
  qed
qed

lemma roth_halving_first:
  fixes r :: "nat \<Rightarrow> nat"
  assumes half: "\<And>v. Suc v < m \<Longrightarrow> 2 * r (Suc v) \<le> r v"
    and "v<m"
  shows "r v \<le> r 0"
  using \<open>v<m\<close>
proof (induction v)
  case 0
  then show ?case by simp
next
  case (Suc v)
  have "r v \<le> r 0" using Suc.IH Suc.prems by arith
  have "2 * r (Suc v) \<le> r v"
    by (rule half[OF Suc.prems])
  with \<open>r v \<le> r 0\<close> show ?case by arith
qed

lemma roth_fact_bound:
  assumes "k \<le> Suc n" and "Suc n \<le> (2::nat)^n"
  shows "fact k \<le> (2::nat)^(k*n)"
proof -
  have f: "fact k \<le> k^k"
    using fact_le_power[of k, where ?'a=nat] by simp
  have "k^k \<le> (2^n)^k"
    by (rule power_mono) (use assms in auto)
  also have "(2^n)^k = (2::nat)^(k*n)"
    by (simp add: power_mult[symmetric] mult.commute)
  finally show ?thesis using f by arith
qed

lemma roth_fact_log_bound:
  assumes "fact k \<le> (2::nat)^(k*n)"
  shows "ln (real (fact k)) \<le> real k * real n * ln 2"
proof -
  have "ln (real (fact k)) \<le> ln (real ((2::nat)^(k*n)))"
    by (rule ln_mono) (use of_nat_mono[OF assms] in auto)
  then show ?thesis
    by (simp add: ln_realpow algebra_simps)
qed

lemma roth_ln2_bound: "5 * ln (2::real) < 4"
proof -
  have "(1 + (4/5::real) / 3)^3 \<le> exp (4/5)"
    using exp_ge_one_plus_x_over_n_power_n[of 3 "(4/5::real)"] by simp
  then have e: "2 < exp (4/5::real)"
    by (simp add: power3_eq_cube; linarith)
  have "ln (2::real) < ln (exp (4/5))"
    by (rule ln_less_cancel_iff[THEN iffD2]) (use e in auto)
  then have "ln (2::real) < 4/5"
    by simp
  then show ?thesis by linarith
qed

lemma roth_log_det_sharp_arith:
  fixes A B :: nat
  assumes log_le: "ln (real A) \<le>
      ln (real (fact k)) + real k * (real R * ln 4 + ln (real B))"
    and "R \<le> 2 * r0"
    and fact_le: "fact k \<le> (2::nat)^(k*r0)"
  shows "ln (real A) \<le> real k * (ln (real B) + 4 * real r0)"
proof -
  have factlog: "ln (real (fact k)) \<le> real k * real r0 * ln 2"
    by (rule roth_fact_log_bound[OF fact_le])
  have ln4: "ln (4::real) = 2 * ln 2"
  proof -
    have "ln (4::real) = ln ((2::real)^2)" by simp
    also have "... = 2 * ln 2" by (simp only: ln_realpow)
    finally show ?thesis .
  qed
  have "real R * ln 4 \<le> 4 * real r0 * ln 2"
  proof -
    have "real R * ln 4 \<le> (2 * real r0) * ln 4"
      by (rule mult_right_mono) (use \<open>R \<le> 2 * r0\<close> in auto)
    also have "... = 4 * real r0 * ln 2"
      by (simp add: ln4 algebra_simps)
    finally show ?thesis .
  qed
  moreover have "real r0 * (5 * ln 2) \<le> real r0 * 4"
    by (rule mult_left_mono) (use roth_ln2_bound in auto)
  ultimately have inner: "real r0 * ln 2 + real R * ln 4 \<le> 4 * real r0"
    by (simp add: algebra_simps; linarith)
  have "ln (real A) \<le>
      ln (real (fact k)) + real k * (real R * ln 4 + ln (real B))"
    by (rule log_le)
  also have "... \<le> real k * real r0 * ln 2 +
      real k * (real R * ln 4 + ln (real B))"
    using factlog by simp
  also have "... = real k * (ln (real B) + (real r0 * ln 2 + real R * ln 4))"
    by (simp add: algebra_simps)
  also have "... \<le> real k * (ln (real B) + 4 * real r0)"
    by (intro mult_left_mono add_left_mono inner) simp
  finally show ?thesis .
qed

theorem roth_hasse_det_log_bound_sharp:
  fixes P :: "rat mpoly"
  assumes box: "pjet_poly_in_box m r P"
    and "P \<noteq> 0"
    and half: "\<And>v. Suc v < m \<Longrightarrow> 2 * r (Suc v) \<le> r v"
    and "0<m"
    and kn: "k \<le> Suc (r (m-1))"
  shows "pheight_proj_log_height
    (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) P))) \<le>
    real k * (pheight_proj_log_height P + 4 * real (r 0))"
proof -
  have last: "r (m-1) \<le> r 0"
    by (rule roth_halving_first[where r=r and m=m and v="m-1"])
      (use half \<open>0<m\<close> in auto)
  have fb: "fact k \<le> (2::nat)^(k*r 0)"
    by (rule roth_fact_bound)
      (use kn last roth_suc_le_pow2 in auto)
  have logbd: "pheight_proj_log_height
    (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) P))) \<le>
    ln (real (fact k)) + real k *
      (real (\<Sum>v<m. r v) * ln 4 + pheight_proj_log_height P)"
    by (rule roth_hasse_det_log_bound[OF box \<open>P \<noteq> 0\<close>])
  have sumle: "(\<Sum>v<m. r v) \<le> 2 * r 0"
    by (rule roth_halving_sum[where r=r and m=m]) (rule half)
  show ?thesis unfolding pheight_proj_log_height_def
    by (rule roth_log_det_sharp_arith
      [OF logbd[unfolded pheight_proj_log_height_def] sumle fb])
qed

end
