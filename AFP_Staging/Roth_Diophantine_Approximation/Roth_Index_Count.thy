theory Roth_Index_Count
  imports Disjoint_Index
begin

section \<open>Counting low-weight exponents\<close>

definition roth_box_of ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow>\<^sub>0 nat)" where
  "roth_box_of m f = Abs_poly_mapping (\<lambda>v. if v < m then f v else 0)"

lemma roth_box_of_lookup:
  "Poly_Mapping.lookup (roth_box_of m f) v = (if v < m then f v else 0)"
  by (simp add: roth_box_of_def pjet_lookup_truncated)

lemma roth_box_of_inj:
  "inj_on (roth_box_of m) (\<Pi>\<^sub>E v \<in> {..<m}. {..r v})"
proof (rule inj_onI)
  fix f g
  assume f: "f \<in> (\<Pi>\<^sub>E v \<in> {..<m}. {..r v})"
    and g: "g \<in> (\<Pi>\<^sub>E v \<in> {..<m}. {..r v})"
    and e: "roth_box_of m f = roth_box_of m g"
  show "f = g"
  proof (rule ext)
    fix v
    show "f v = g v"
    proof (cases "v < m")
      case True
      then show ?thesis using e
        by (metis roth_box_of_lookup)
    next
      case False
      then show ?thesis using f g
        by (auto simp: PiE_def extensional_def)
    qed
  qed
qed

lemma roth_exponent_box_image:
  "pjet_exponent_box m r = roth_box_of m ` (\<Pi>\<^sub>E v \<in> {..<m}. {..r v})"
  by (simp add: pjet_exponent_box_def roth_box_of_def)

lemma roth_exponent_box_card:
  "card (pjet_exponent_box m r) = (\<Prod>v<m. Suc (r v))"
  unfolding roth_exponent_box_image
  by (simp add: card_image roth_box_of_inj card_PiE)

lemma roth_suc_le_pow2:
  "Suc n \<le> (2::nat) ^ n"
proof (induction n)
  case 0
  then show ?case by simp
next
  case (Suc n)
  have "Suc (Suc n) \<le> 2 * Suc n"
    by arith
  also have "\<dots> \<le> 2 * (2::nat) ^ n"
    using Suc.IH by simp
  finally show ?case by simp
qed

lemma roth_exponent_box_card_exp_bound:
  "card (pjet_exponent_box m r) \<le> (2::nat) ^ (\<Sum>v<m. r v)"
  by (auto simp: roth_exponent_box_card power_sum intro: prod_mono roth_suc_le_pow2)

lemma roth_exponent_box_card_pos:
  "0 < card (pjet_exponent_box m r)"
  by (simp add: roth_exponent_box_card)

definition roth_center ::
  "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "roth_center r v k = real k / r v - 1/2"

lemma roth_center_sum_zero:
  assumes "0 < r v"
  shows "(\<Sum>k\<le>r v. roth_center r v k) = 0"
proof -
  have eq: "(\<Sum>k\<le>r v. real k) / r v = real (Suc (r v)) / 2"
    using assms by (simp add: atMost_atLeast0 double_gauss_sum field_simps)
  show ?thesis by (simp add: roth_center_def sum_subtractf
      sum_divide_distrib[symmetric] eq)
qed

lemma roth_center_square_bound:
  assumes "0 < r v" and "k \<le> r v"
  shows "(roth_center r v k)\<^sup>2 \<le> 1/4"
proof -
  have "real k / r v \<le> 1"
    using assms by (simp add: divide_le_eq)
  moreover have "0 \<le> real k / r v"
    using \<open>0 < r v\<close> by simp
  ultimately have bounds: "-1/2 \<le> roth_center r v k"
    "roth_center r v k \<le> 1/2"
    unfolding roth_center_def by linarith+
  have "(1/2 - roth_center r v k) * (1/2 + roth_center r v k) \<ge> 0"
    using bounds by (intro mult_nonneg_nonneg) auto
  then show ?thesis by (simp add: power2_eq_square algebra_simps)
qed

lemma roth_grid_center_cross_zero:
  assumes fin: "finite S" and "v \<in> S" and "w \<in> S"
    and "v \<noteq> w" and "0 < r v"
  shows "(\<Sum>f\<in>(\<Pi>\<^sub>E u \<in> S. {..r u}).
    roth_center r v (f v) * roth_center r w (f w)) = 0"
    (is "?lhs = _")
proof -
  let ?g = "\<lambda>u k.
    (if u = v then roth_center r v k else 1) *
    (if u = w then roth_center r w k else 1)"
  have term_eq: "(\<Prod>u\<in>S. ?g u (f u)) =
    roth_center r v (f v) * roth_center r w (f w)"
    for f
    using fin \<open>v \<in> S\<close> \<open>w \<in> S\<close> by (simp add: prod.distrib)
  have e: "?lhs = (\<Prod>u\<in>S. \<Sum>k\<le>r u. ?g u k)"
    using prod_sum_PiE[of S "\<lambda>v. {..r v}" ?g] fin by (simp add: term_eq)
  have "(\<Prod>u\<in>S. \<Sum>k\<le>r u. ?g u k) = 0"
  proof -
    show ?thesis
    proof (rule prod_zero[OF fin], rule bexI[where x=v])
      show "(\<Sum>k\<le>r v. ?g v k) = 0"
        using roth_center_sum_zero[of r v, OF \<open>0 < r v\<close>] \<open>v \<noteq> w\<close> by simp
      show "v \<in> S" by fact
    qed
  qed
  then show ?thesis using e by simp
qed

lemma roth_grid_second_moment:
  assumes fin: "finite S"
    and pos: "\<And>v. v \<in> S \<Longrightarrow> 0 < r v"
  shows "(\<Sum>f\<in>(\<Pi>\<^sub>E v \<in> S. {..r v}).
      (\<Sum>v\<in>S. roth_center r v (f v))\<^sup>2) \<le>
    real (card (\<Pi>\<^sub>E v \<in> S. {..r v})) * real (card S) / 4"
proof -
  let ?F = "(\<Pi>\<^sub>E v \<in> S. {..r v})"
  have "finite ?F"
    by (rule finite_PiE[OF fin]) simp
  have expand_point: "(\<Sum>v\<in>S. roth_center r v (f v))\<^sup>2 =
    (\<Sum>v\<in>S. \<Sum>w\<in>S.
      roth_center r v (f v) * roth_center r w (f w))"
    for f
  proof -
    have "(\<Sum>v\<in>S. roth_center r v (f v))\<^sup>2 =
      (\<Sum>w\<in>S. \<Sum>v\<in>S.
        roth_center r v (f v) * roth_center r w (f w))"
      by (simp add: power2_eq_square
        sum_distrib_left sum_distrib_right)
    also have "\<dots> = (\<Sum>v\<in>S. \<Sum>w\<in>S. roth_center r v (f v) * roth_center r w (f w))"
      by (rule sum.swap)
    finally show ?thesis .
  qed
  have expand: "(\<Sum>f\<in>?F.
      (\<Sum>v\<in>S. roth_center r v (f v))\<^sup>2) =
    (\<Sum>v\<in>S. \<Sum>w\<in>S. \<Sum>f\<in>?F.
      roth_center r v (f v) * roth_center r w (f w))"
  proof -
    have "(\<Sum>f\<in>?F.
        (\<Sum>v\<in>S. roth_center r v (f v))\<^sup>2) =
      (\<Sum>f\<in>?F. \<Sum>v\<in>S. \<Sum>w\<in>S.
        roth_center r v (f v) * roth_center r w (f w))"
      by (simp only: expand_point)
    also have "\<dots> = (\<Sum>v\<in>S. \<Sum>f\<in>?F. \<Sum>w\<in>S.
        roth_center r v (f v) * roth_center r w (f w))"
      by (rule sum.swap)
    also have "\<dots> = (\<Sum>v\<in>S. \<Sum>w\<in>S. \<Sum>f\<in>?F.
        roth_center r v (f v) * roth_center r w (f w))"
      by (intro sum.cong refl, rule sum.swap)
    finally show ?thesis .
  qed
  have off: "(\<Sum>f\<in>?F. roth_center r v (f v) * roth_center r w (f w)) = 0"
    if "v \<in> S" and "w \<in> S" and "v \<noteq> w"
    for v w
    by (rule roth_grid_center_cross_zero
      [where S=S and v=v and w=w and r=r])
      (use fin that pos[OF \<open>v \<in> S\<close>] in auto)
  have inner: "(\<Sum>w\<in>S. \<Sum>f\<in>?F.
      roth_center r v (f v) * roth_center r w (f w)) =
    (\<Sum>f\<in>?F. (roth_center r v (f v))\<^sup>2)"
    if "v \<in> S" for v
    using that off fin by (simp add: sum.remove power2_eq_square)
  have diag: "(\<Sum>f\<in>?F. (roth_center r v (f v))\<^sup>2) \<le> real (card ?F) / 4"
    if "v \<in> S" for v
  proof -
    have square: "(roth_center r v (f v))\<^sup>2 \<le> 1/4" if "f \<in> ?F" for f
    proof (rule roth_center_square_bound[of r v "f v"])
      show "0 < r v" by (rule pos[OF \<open>v \<in> S\<close>])
      show "f v \<le> r v" using that \<open>v \<in> S\<close>
        by (auto simp: PiE_def)
    qed
    have "(\<Sum>f\<in>?F. (roth_center r v (f v))\<^sup>2) \<le> (\<Sum>f\<in>?F. 1/4)"
      by (intro sum_mono) (use square in auto)
    then show ?thesis using \<open>finite ?F\<close> by simp
  qed
  have "(\<Sum>f\<in>?F.
      (\<Sum>v\<in>S. roth_center r v (f v))\<^sup>2) =
    (\<Sum>v\<in>S. \<Sum>f\<in>?F.
      (roth_center r v (f v))\<^sup>2)"
    using expand inner by (simp cong: sum.cong)
  also have "\<dots> \<le> (\<Sum>v\<in>S. real (card ?F) / 4)"
    by (intro sum_mono) (use diag in auto)
  also have "\<dots> = real (card ?F) * real (card S) / 4"
    using fin by (simp add: mult.commute)
  finally show ?thesis .
qed

lemma roth_box_centered_weight:
  "roth_weight m r (roth_box_of m f) - real m / 2 =
    (\<Sum>v<m. roth_center r v (f v))"
by (simp add: roth_center_def sum_subtractf
  roth_weight_def roth_box_of_lookup)

lemma roth_box_second_moment:
  assumes "\<And>v. v < m \<Longrightarrow> 0 < r v"
  shows "(\<Sum>I\<in>pjet_exponent_box m r.
      (roth_weight m r I - real m / 2)\<^sup>2) \<le>
    real (card (pjet_exponent_box m r)) * real m / 4"
proof -
  let ?F = "(\<Pi>\<^sub>E v \<in> {..<m}. {..r v})"
  have "(\<Sum>I\<in>pjet_exponent_box m r.
      (roth_weight m r I - real m / 2)\<^sup>2) =
    (\<Sum>f\<in>?F.
      (roth_weight m r (roth_box_of m f) - real m / 2)\<^sup>2)"
    by (rule sum.reindex_cong[OF roth_box_of_inj
      roth_exponent_box_image]) simp
  moreover have "(\<Sum>f\<in>?F.
      (\<Sum>v<m. roth_center r v (f v))\<^sup>2) \<le>
    real (card ?F) * real m / 4"
    using roth_grid_second_moment[of "{..<m}" r] assms by simp
  moreover have "card ?F = card (pjet_exponent_box m r)"
    by (simp add: roth_exponent_box_card card_PiE)
  ultimately show ?thesis
    by (simp add: roth_box_centered_weight)
qed

definition roth_low_indices ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> real \<Rightarrow>
    (nat \<Rightarrow>\<^sub>0 nat) set" where
  "roth_low_indices m r \<epsilon> =
    {I \<in> pjet_exponent_box m r.
      roth_weight m r I \<le> real m * (1-\<epsilon>) / 2}"

lemma finite_roth_low_indices [simp]:
  "finite (roth_low_indices m r \<epsilon>)"
  unfolding roth_low_indices_def
  by (rule finite_subset[OF _ finite_pjet_exponent_box]) auto

lemma roth_low_indices_subset:
  "roth_low_indices m r \<epsilon> \<subseteq> pjet_exponent_box m r"
  by (auto simp: roth_low_indices_def)

lemma roth_low_indices_count:
  assumes "0 < m"
    and rpos: "\<And>v. v < m \<Longrightarrow> 0 < r v"
    and "0 < \<epsilon>"
  shows "real (card (roth_low_indices m r \<epsilon>)) *
      real m * \<epsilon>\<^sup>2 \<le>
    real (card (pjet_exponent_box m r))"
proof -
  let ?L = "roth_low_indices m r \<epsilon>"
  let ?B = "pjet_exponent_box m r"
  have low_square: "(real m * \<epsilon> / 2)\<^sup>2 \<le> (roth_weight m r I - real m / 2)\<^sup>2"
    if "I \<in> ?L" for I
  proof -
    have "roth_weight m r I \<le> real m * (1-\<epsilon>) / 2"
      using that by (simp add: roth_low_indices_def)
    then have diff: "real m * \<epsilon> / 2 \<le> real m / 2 - roth_weight m r I"
      by (simp add: algebra_simps)
    have "0 \<le> real m * \<epsilon> / 2"
      using \<open>0 < \<epsilon>\<close> by simp
    with diff have "(real m * \<epsilon> / 2)\<^sup>2 \<le> (real m / 2 - roth_weight m r I)\<^sup>2"
      by (rule power_mono)
    then show ?thesis by (simp add: power2_eq_square algebra_simps)
  qed
  have "real (card ?L) * (real m * \<epsilon> / 2)\<^sup>2 \<le>
    (\<Sum>I\<in>?L. (roth_weight m r I - real m / 2)\<^sup>2)"
  proof -
    have "(\<Sum>I\<in>?L. (real m * \<epsilon> / 2)\<^sup>2) \<le>
      (\<Sum>I\<in>?L. (roth_weight m r I - real m / 2)\<^sup>2)"
      by (intro sum_mono) (use low_square in auto)
    then show ?thesis by simp
  qed
  moreover have "(\<Sum>I\<in>?L.
      (roth_weight m r I - real m / 2)\<^sup>2) \<le>
    (\<Sum>I\<in>?B.
      (roth_weight m r I - real m / 2)\<^sup>2)"
    by (rule sum_mono2[OF finite_pjet_exponent_box
      roth_low_indices_subset]) simp
  moreover have "(\<Sum>I\<in>?B.
      (roth_weight m r I - real m / 2)\<^sup>2) \<le>
    real (card ?B) * real m / 4"
    by (rule roth_box_second_moment[where m=m and r=r, OF rpos])
  ultimately have "real (card ?L) * (real m * \<epsilon> / 2)\<^sup>2 \<le>
    real (card ?B) * real m / 4"
    by linarith
  then have cancelled: "(real (card ?L) * real m * \<epsilon>\<^sup>2) *
      (real m / 4) \<le>
    real (card ?B) * (real m / 4)"
    by (simp add: power2_eq_square algebra_simps)
  have "0 < real m / 4" using \<open>0 < m\<close> by simp
  then show ?thesis using cancelled
    by (simp add: mult_le_cancel_right_pos)
qed

lemma roth_low_indices_dimension:
  assumes "0 < m"
    and rpos: "\<And>v. v < m \<Longrightarrow> 0 < r v"
    and "0 < \<epsilon>"
    and gap: "2 * real d < real m * \<epsilon>\<^sup>2"
  shows "2 * d * card (roth_low_indices m r \<epsilon>) < card (pjet_exponent_box m r)"
proof (cases "card (roth_low_indices m r \<epsilon>) = 0")
  case True
  then show ?thesis using roth_exponent_box_card_pos[of m r]
    by simp
next
  case False
  let ?L = "card (roth_low_indices m r \<epsilon>)"
  have "real (2 * d * ?L) = (2 * real d) * ?L" by simp
  also have "... < (real m * \<epsilon>\<^sup>2) * ?L"
    by (rule mult_strict_right_mono[OF gap]) (use False in \<open>simp add: card_gt_0_iff\<close>)
  also have "... \<le> real (card (pjet_exponent_box m r))"
    using roth_low_indices_count[OF \<open>0 < m\<close> rpos \<open>0 < \<epsilon>\<close>] by (simp add: mult_ac)
  finally show ?thesis by (rule of_nat_less_imp_less)
qed

lemma roth_taylor_conditions_dimension:
  assumes "0 < m"
    and "\<And>v. v < m \<Longrightarrow> 0 < r v"
    and "0 < \<epsilon>"
    and "2 * real d < real m * \<epsilon>\<^sup>2"
  shows "2 * d *
    card {I \<in> pjet_exponent_box m r.
      roth_weight m r I < real m * (1-\<epsilon>) / 2} <
    card (pjet_exponent_box m r)"
proof -
  let ?C = "{I \<in> pjet_exponent_box m r. roth_weight m r I < real m * (1-\<epsilon>) / 2}"
  have "?C \<subseteq> roth_low_indices m r \<epsilon>"
    by (auto simp: roth_low_indices_def)
  with finite_roth_low_indices have "card ?C \<le> card (roth_low_indices m r \<epsilon>)"
    by (rule card_mono)
  then have "2 * d * card ?C \<le> 2 * d * card (roth_low_indices m r \<epsilon>)"
    by (simp add: mult_le_mono1)
  also have "\<dots> < card (pjet_exponent_box m r)"
    by (rule roth_low_indices_dimension[OF assms])
  finally show ?thesis .
qed

end
