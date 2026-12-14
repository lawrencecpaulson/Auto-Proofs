theory Disjoint_Index
  imports "Multivariate_Hasse_Derivatives.MPoly_Hasse_Support"
begin

section \<open>Weighted index of a multivariate polynomial\<close>

definition roth_weight ::
  "nat \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> (nat \<Rightarrow>\<^sub>0 nat) \<Rightarrow> real" where
  "roth_weight m r I \<equiv> (\<Sum>v<m. real (Poly_Mapping.lookup I v) / r v)"

definition roth_index ::
  "[nat, nat \<Rightarrow> nat, nat \<Rightarrow> 'a::comm_ring_1, 'a mpoly] \<Rightarrow> ereal" where
  "roth_index m r a P \<equiv>
    Inf {ereal (roth_weight m r I) | I. pjet_taylor_coeff a I P \<noteq> 0}"

lemma roth_weight_add:
  "roth_weight m r (I + J) = roth_weight m r I + roth_weight m r J"
  by (simp add: roth_weight_def lookup_add sum.distrib add_divide_distrib)

lemma roth_weight_single:
  assumes "v<m"
  shows "roth_weight m r (Poly_Mapping.single v j) = j / (r v)"
proof -
  have eq: "(\<Sum>u<m. real (if v=u then j else 0) / r u) =
    (\<Sum>u<m. if v=u then real j / r v else 0)"
    by (rule sum.cong) auto
  show ?thesis using assms
    by (simp add: roth_weight_def lookup_single when_def eq)
qed

lemma roth_weight_nonneg:
  "0 \<le> roth_weight m r I"
  unfolding roth_weight_def
  by (intro sum_nonneg divide_nonneg_nonneg; simp)

lemma roth_index_ge_iff:
  "(\<theta>::ereal) \<le> roth_index m r a P \<longleftrightarrow>
    (\<forall>I. ereal (roth_weight m r I) < \<theta> \<longrightarrow> pjet_taylor_coeff a I P = 0)"
  by (auto simp: roth_index_def le_Inf_iff linorder_not_less)

lemma roth_index_translate:
  "roth_index m r a (pjet_translate b P) = roth_index m r (\<lambda>v. a v + b v) P"
  by (simp add: roth_index_def pjet_taylor_coeff_translate)

lemma roth_index_vanish_self:
  assumes "ereal (roth_weight m r I) < roth_index m r a P"
  shows "pjet_taylor_coeff a I P = 0"
  using assms roth_index_ge_iff[of "roth_index m r a P" m r a P] by simp

lemma roth_index_add:
  "min (roth_index m r a P) (roth_index m r a Q) \<le> roth_index m r a (P + Q)"
  by (auto simp: roth_index_ge_iff pjet_taylor_coeff_add
    roth_index_vanish_self)

lemma roth_index_le_coeff:
  assumes "pjet_taylor_coeff a I P \<noteq> 0"
  shows "roth_index m r a P \<le> ereal (roth_weight m r I)"
  using assms by (auto simp: roth_index_def intro: Inf_lower)

lemma roth_index_mult_coeff:
  assumes "pjet_taylor_coeff a I (P * Q) \<noteq> 0"
  shows "roth_index m r a P + roth_index m r a Q \<le> ereal (roth_weight m r I)"
proof -
  obtain J K where j: "pjet_taylor_coeff a J P \<noteq> 0"
    and k: "pjet_taylor_coeff a K Q \<noteq> 0"
    and "I = J + K"
    using pjet_taylor_coeff_mult_support[OF assms] by blast
  have "roth_index m r a P + roth_index m r a Q \<le>
      ereal (roth_weight m r J) + ereal (roth_weight m r K)"
    by (intro add_mono roth_index_le_coeff j k)
  also have "\<dots> = ereal (roth_weight m r I)"
    by (simp add: \<open>I = J + K\<close> roth_weight_add)
  finally show ?thesis .
qed

lemma roth_index_mult:
  "roth_index m r a P + roth_index m r a Q \<le> roth_index m r a (P * Q)"
  unfolding roth_index_ge_iff
  by (meson roth_index_mult_coeff linorder_not_less)

lemma roth_index_infty_iff:
  "roth_index m r a P = (\<infinity>::ereal) \<longleftrightarrow> P = 0"
  using roth_index_ge_iff[of "\<infinity>" m r a P]
  by (simp add: pjet_taylor_coeff_all_zero)

lemma roth_index_zero [simp]: "roth_index m r a 0 = (\<infinity>::ereal)"
  by (simp add: roth_index_infty_iff)

lemma roth_index_nonneg: "(0::ereal) \<le> roth_index m r a P"
  unfolding roth_index_ge_iff
  by (simp add: leD[OF roth_weight_nonneg])

lemma finite_roth_index_terms:
  "finite {ereal (roth_weight m r I) | I. pjet_taylor_coeff a I P \<noteq> 0}"
  by (simp add: pjet_taylor_coeff_key setcompr_eq_image)

lemma roth_index_attained:
  assumes "P \<noteq> 0"
  obtains I where
    "pjet_taylor_coeff a I P \<noteq> 0"
    "roth_index m r a P = ereal (roth_weight m r I)"
proof -
  let ?S = "{ereal (roth_weight m r I) | I. pjet_taylor_coeff a I P \<noteq> 0}"
  have "finite ?S"
    by (rule finite_roth_index_terms)
  have "?S \<noteq> {}"
    using assms pjet_taylor_coeff_all_zero by auto
  obtain I where c: "pjet_taylor_coeff a I P \<noteq> 0"
    and e: "Min ?S = ereal (roth_weight m r I)"
    using Min_in[OF \<open>finite ?S\<close> \<open>?S \<noteq> {}\<close>] by auto
  have "roth_index m r a P = ereal (roth_weight m r I)"
    by (simp add: roth_index_def cInf_eq_Min[OF \<open>finite ?S\<close> \<open>?S \<noteq> {}\<close>] e)
  then show ?thesis
    using that c by blast
qed

lemma roth_disjoint_index_mult_nonzero:
  fixes P Q :: "'a::idom mpoly"
  assumes disj: "vars P \<inter> vars Q = {}"
    and "P \<noteq> 0"
    and "Q \<noteq> 0"
  shows "roth_index m r a (P * Q) = roth_index m r a P + roth_index m r a Q"
proof (intro antisym roth_index_mult)
  obtain I where i: "pjet_taylor_coeff a I P \<noteq> 0"
    and ie: "roth_index m r a P = ereal (roth_weight m r I)"
    using roth_index_attained[OF \<open>P \<noteq> 0\<close>] by blast
  obtain J where j: "pjet_taylor_coeff a J Q \<noteq> 0"
    and je: "roth_index m r a Q = ereal (roth_weight m r J)"
    using roth_index_attained[OF \<open>Q \<noteq> 0\<close>] by blast
  have cij: "pjet_taylor_coeff a (I + J) (P * Q) \<noteq> 0"
    using pjet_disjoint_taylor_coeff[OF disj i j] i j by simp
  show "roth_index m r a (P * Q) \<le> roth_index m r a P + roth_index m r a Q"
    using roth_index_le_coeff[OF cij] by (simp add: ie je roth_weight_add)
qed

lemma roth_disjoint_index_mult:
  fixes P Q :: "'a::idom mpoly"
  assumes "vars P \<inter> vars Q = {}"
  shows "roth_index m r a (P * Q) = roth_index m r a P + roth_index m r a Q"
  using roth_disjoint_index_mult_nonzero[OF assms] by force

section \<open>Hasse derivatives and the weighted index\<close>

lemma roth_mchoose_box_bound:
  assumes "K \<in> pjet_exponent_box m r"
  shows "pjet_mchoose K J \<le> 2 ^ (\<Sum>v<m. r v)"
proof (cases "pjet_mchoose K J = 0")
  case True
  then show ?thesis by simp
next
  case False
  have jle: "Poly_Mapping.lookup J v \<le> Poly_Mapping.lookup K v" for v
    using False pjet_mchoose_zero[of K v J] by (meson not_le)
  have jsupp: "Poly_Mapping.keys J \<subseteq> Poly_Mapping.keys K"
  proof
    fix v
    assume "v \<in> Poly_Mapping.keys J"
    then have "Poly_Mapping.lookup J v \<noteq> 0"
      by (simp add: in_keys_iff)
    with jle[of v] have "Poly_Mapping.lookup K v \<noteq> 0" by (metis le_zero_eq)
    then show "v \<in> Poly_Mapping.keys K"
      by (simp add: in_keys_iff)
  qed
  have e: "pjet_mchoose K J = (\<Prod>v<m. Poly_Mapping.lookup K v choose Poly_Mapping.lookup J v)"
    by (rule pjet_mchoose_on_set) (use jsupp pjet_exponent_box_keys[OF assms] in auto)
  have point: "Poly_Mapping.lookup K v choose Poly_Mapping.lookup J v \<le> 2 ^ r v"
    if "v < m" for v
    using pjet_exponent_box_lookup_le[OF assms that]
    by (meson binomial_le_pow2 binomial_right_mono order_trans)
  have "(\<Prod>v<m. Poly_Mapping.lookup K v choose Poly_Mapping.lookup J v) \<le> (\<Prod>v<m. 2 ^ r v)"
    by (intro prod_mono) (use point in auto)
  also have "\<dots> = 2 ^ (\<Sum>v<m. r v)"
    by (simp only: power_sum)
  finally show ?thesis using e by simp
qed

lemma roth_hasse_coeff_bound:
  fixes P :: "int mpoly"
  assumes "pjet_poly_in_box m r P"
  shows "\<bar>coeff (pjet_hasse J P) I\<bar> \<le> int (2 ^ (\<Sum>v<m. r v)) * \<bar>coeff P (I+J)\<bar>"
proof (cases "coeff P (I+J) = 0")
  case True
  then show ?thesis by (simp add: pjet_hasse_coeff_exact)
next
  case False
  have mem: "I+J \<in> pjet_exponent_box m r"
    using assms False by (auto simp: pjet_poly_in_box_def coeff_def in_keys_iff)
  have "\<bar>coeff P (I + J)\<bar> * int (pjet_mchoose (I + J) J)
      \<le> \<bar>coeff P (I + J)\<bar> * int (2 ^ sum r {..<m})"
    using roth_mchoose_box_bound[OF mem] by (intro mult_left_mono) auto
  then show ?thesis
    by (simp add: pjet_hasse_coeff_exact abs_mult mult.commute)
qed

lemma roth_taylor_index_box:
  fixes P :: "'a::idom mpoly"
  assumes box: "pjet_poly_in_box m r P"
    and tc: "pjet_taylor_coeff a I P \<noteq> 0"
  shows "I \<in> pjet_exponent_box m r"
proof -
  obtain K where "coeff (pjet_hasse I P) K \<noteq> 0"
    by (metis tc coeff_all_0 insertion_zero pjet_hasse_eval)
  then have ki: "K+I \<in> pjet_exponent_box m r"
    using box pjet_coeff_zero_outside_box pjet_hasse_coeff_support by blast
  show ?thesis
  proof (rule pjet_exponent_boxI)
    have "Poly_Mapping.keys I \<subseteq> Poly_Mapping.keys (K+I)"
      by (auto simp: in_keys_iff lookup_add)
    then show "Poly_Mapping.keys I \<subseteq> {..<m}"
      using pjet_exponent_box_keys[OF ki] by blast
    fix v
    assume "v<m"
    have "Poly_Mapping.lookup I v \<le> Poly_Mapping.lookup (K+I) v"
      by (simp add: lookup_add)
    also have "... \<le> r v"
      by (rule pjet_exponent_box_lookup_le[OF ki \<open>v<m\<close>])
    finally show "Poly_Mapping.lookup I v \<le> r v" .
  qed
qed

lemma roth_hasse_taylor_support:
  fixes P :: "'a::idom mpoly"
  assumes "pjet_taylor_coeff a J (pjet_hasse I P) \<noteq> 0"
  shows "pjet_taylor_coeff a (I + J) P \<noteq> 0"
proof -
  have "coeff (pjet_translate a P) (J + I) \<noteq> 0"
    using assms
    by (metis pjet_taylor_coeff_def pjet_hasse_coeff_support pjet_hasse_translate)
  then show ?thesis by (simp add: pjet_taylor_coeff_def add.commute)
qed

lemma roth_index_hasse_add:
  fixes P :: "'a::idom mpoly"
  shows "roth_index m r a P \<le>
    ereal (roth_weight m r I) +
      roth_index m r a (pjet_hasse I P)"
proof (cases "pjet_hasse I P = 0")
  case True
  then show ?thesis by simp
next
  case False
  obtain J where c: "pjet_taylor_coeff a J (pjet_hasse I P) \<noteq> 0"
    and j: "roth_index m r a (pjet_hasse I P) = ereal (roth_weight m r J)"
    using roth_index_attained[OF False] by blast
  have "roth_index m r a P \<le> ereal (roth_weight m r (I + J))"
    using c roth_hasse_taylor_support roth_index_le_coeff by blast
  then show ?thesis using j
    by (simp add: roth_weight_add)
qed

lemma roth_index_hasse:
  fixes P :: "'a::idom mpoly"
  shows "roth_index m r a P - ereal (roth_weight m r I) \<le> roth_index m r a (pjet_hasse I P)"
  by (simp add: add.commute ereal_minus_le roth_index_hasse_add)

end
