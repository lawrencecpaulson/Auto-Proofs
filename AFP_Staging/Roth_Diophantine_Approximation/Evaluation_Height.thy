theory Evaluation_Height
  imports
    Roth_Lemma
    Auxiliary_Polynomial
begin

section \<open>Roth bound for an auxiliary polynomial\<close>

lemma roth_int_coeff_sup_log_mono:
  fixes P :: "int mpoly" and B :: nat
  assumes "pheight_int_coeff_sup P \<le> B"
  shows "ln (real (pheight_int_coeff_sup P)) \<le> ln (real B)"
proof (rule ln_mono)
  show "real (pheight_int_coeff_sup P) \<le> real B"
    using assms by simp
  show "0 < real (pheight_int_coeff_sup P)"
    using pheight_int_coeff_sup_ge_one[of P] by simp
qed

section \<open>Denominators of polynomial evaluations at rational points\<close>

lemma roth_clear_power:
  fixes p q :: int
  assumes "q \<noteq> 0" and "i \<le> r"
  shows "(of_int q::rat)^r * (of_int p / of_int q)^i = of_int (p^i * q^(r-i))"
proof -
  have "(of_int q::rat)^r = (of_int q)^i * (of_int q)^(r-i)"
    using \<open>i \<le> r\<close> by (simp add: power_add[symmetric])
  then show ?thesis using \<open>q \<noteq> 0\<close>
    by (simp add: field_simps)
qed

lemma roth_clear_monom_evaluation:
  fixes p q :: "nat \<Rightarrow> int" and c :: int
  assumes box: "I \<in> pjet_exponent_box m r"
    and qpos: "\<And>v. v < m \<Longrightarrow> 0 < q v"
  shows "(\<Prod>v<m. (of_int (q v)::rat) ^ r v) *
    insertion (\<lambda>v. of_int (p v) / of_int (q v)) (MPoly_Type.monom I (of_int c)) =
    of_int (c * (\<Prod>v<m. p v ^ Poly_Mapping.lookup I v *
      q v ^ (r v - Poly_Mapping.lookup I v)))"
proof -
  have "Poly_Mapping.keys I \<subseteq> {..<m}"
    by (rule pjet_exponent_box_keys[OF box])
  then have ipow: "(\<Prod>v\<in>Poly_Mapping.keys I.
      (of_int (p v) / of_int (q v)::rat) ^ Poly_Mapping.lookup I v) =
    (\<Prod>v<m. (of_int (p v) / of_int (q v)::rat) ^ Poly_Mapping.lookup I v)"
    by (intro prod.mono_neutral_left) (auto simp: not_in_keys_iff_lookup_eq_zero)
  have point: "(of_int (q v)::rat)^r v *
      (of_int (p v) / of_int (q v)) ^ Poly_Mapping.lookup I v =
      of_int (p v ^ Poly_Mapping.lookup I v *
        q v ^ (r v - Poly_Mapping.lookup I v))"
    if "v < m" for v
    by (rule roth_clear_power) (use qpos[OF that] pjet_exponent_box_lookup_le[OF box that] in auto)
  have distrib: "(\<Prod>v<m. (of_int (q v)::rat)^r v) *
      (\<Prod>v<m. (of_int (p v) / of_int (q v)::rat) ^ Poly_Mapping.lookup I v) =
      (\<Prod>v<m. (of_int (q v)::rat)^r v *
        (of_int (p v) / of_int (q v)) ^ Poly_Mapping.lookup I v)"
    by (simp add: prod.distrib)
  have prod: "(\<Prod>v<m. (of_int (q v)::rat)^r v *
      (of_int (p v) / of_int (q v)) ^ Poly_Mapping.lookup I v) =
      of_int (\<Prod>v<m. p v ^ Poly_Mapping.lookup I v *
        q v ^ (r v - Poly_Mapping.lookup I v))"
    by (simp add: point)
  show ?thesis by (simp add: pjet_insertion_monom ipow distrib prod
        mult.commute mult.left_commute)
qed

lemma roth_int_cast_keys:
  fixes P :: "int mpoly"
  shows "Poly_Mapping.keys (mapping_of (replace_coeff (of_int::int \<Rightarrow> rat) P)) =
    Poly_Mapping.keys (mapping_of P)"
by (auto simp: in_keys_iff MPoly_Type.coeff_def[symmetric] coeff_replace_coeff)

lemma roth_int_cast_expansion:
  fixes P :: "int mpoly"
  shows "replace_coeff (of_int::int \<Rightarrow> rat) P =
    (\<Sum>I\<in>Poly_Mapping.keys (mapping_of P).
      MPoly_Type.monom I (of_int (MPoly_Type.coeff P I)))"
  by (subst pjet_sum_monom[of "replace_coeff (of_int::int \<Rightarrow> rat) P"])
    (simp add: roth_int_cast_keys coeff_replace_coeff)

lemma roth_clear_polynomial_evaluation:
  fixes p q :: "nat \<Rightarrow> int" and P :: "int mpoly"
  assumes box: "pjet_poly_in_box m r P"
    and qpos: "\<And>v. v < m \<Longrightarrow> 0 < q v"
  shows "\<exists>z::int. (\<Prod>v<m. (of_int (q v)::rat) ^ r v) *
    insertion (\<lambda>v. of_int (p v) / of_int (q v))
      (replace_coeff of_int P) = of_int z"
proof -
  let ?R = "replace_coeff (of_int::int \<Rightarrow> rat) P"
  let ?S = "Poly_Mapping.keys (mapping_of P)"
  let ?\<beta> = "\<lambda>v. (of_int (p v) / of_int (q v)::rat)"
  let ?D = "(\<Prod>v<m. (of_int (q v)::rat) ^ r v)"
  let ?N = "\<Sum>I\<in>?S. MPoly_Type.coeff P I *
    (\<Prod>v<m. p v ^ Poly_Mapping.lookup I v *
      q v ^ (r v - Poly_Mapping.lookup I v))"
  have mem: "I \<in> pjet_exponent_box m r" if "I \<in> ?S" for I
    using box that by (auto simp: pjet_poly_in_box_def)
  have eval: "insertion ?\<beta> ?R =
    (\<Sum>I\<in>?S. insertion ?\<beta>
      (MPoly_Type.monom I (of_int (MPoly_Type.coeff P I))))"
    by (simp add: roth_int_cast_expansion pjet_insertion_sum)
  have each: "?D * insertion ?\<beta>
      (MPoly_Type.monom I (of_int (MPoly_Type.coeff P I))) =
      of_int (MPoly_Type.coeff P I *
        (\<Prod>v<m. p v ^ Poly_Mapping.lookup I v *
          q v ^ (r v - Poly_Mapping.lookup I v)))"
    if "I \<in> ?S" for I
    by (rule roth_clear_monom_evaluation[OF mem[OF that] qpos])
  have "?D * insertion ?\<beta> ?R = of_int ?N"
    using eval each by (simp add: sum_distrib_left)
  then show ?thesis by blast
qed

theorem roth_rational_evaluation_lower:
  fixes p q :: "nat \<Rightarrow> int" and P :: "int mpoly"
  assumes box: "pjet_poly_in_box m r P"
    and qpos: "\<And>v. v < m \<Longrightarrow> 0 < q v"
    and nz: "insertion (\<lambda>v. of_int (p v) / of_int (q v))
      (replace_coeff of_int P) \<noteq> (0::rat)"
  shows "1 / (\<Prod>v<m. (of_int (q v)::rat) ^ r v) \<le>
    \<bar>insertion (\<lambda>v. of_int (p v) / of_int (q v))
      (replace_coeff of_int P)\<bar>"
proof -
  let ?D = "(\<Prod>v<m. (of_int (q v)::rat) ^ r v)"
  let ?E = "insertion (\<lambda>v. of_int (p v) / of_int (q v))
      (replace_coeff of_int P)"
  have Dpos: "0 < ?D"
    by (intro prod_pos) (use qpos in auto)
  obtain z :: int where z: "?D * ?E = of_int z"
    using roth_clear_polynomial_evaluation[where p=p and q=q, OF box qpos] by blast
  with Dpos nz have "z \<noteq> 0" by (metis of_int_0 mult_eq_0_iff not_less_iff_gr_or_eq)
  then have "1 \<le> \<bar>of_int z::rat\<bar>" by simp
  then have "1 \<le> ?D * \<bar>?E\<bar>"
    unfolding z[symmetric] using Dpos by (simp add: abs_mult)
  then show ?thesis using Dpos by (simp add: divide_le_eq mult.commute)
qed

section \<open>The evaluation bound in terms of rational heights\<close>

theorem roth_rational_evaluation_lower_quotient:
  fixes \<beta> :: "nat \<Rightarrow> rat" and P :: "int mpoly"
  assumes box: "pjet_poly_in_box m r P"
    and nz: "insertion \<beta> (replace_coeff of_int P) \<noteq> (0::rat)"
  shows "1 / (\<Prod>v<m. (of_int (snd (quotient_of (\<beta> v)))::rat) ^ r v) \<le>
    \<bar>insertion \<beta> (replace_coeff of_int P)\<bar>"
proof -
  let ?p = "\<lambda>v. fst (quotient_of (\<beta> v))"
  let ?q = "\<lambda>v. snd (quotient_of (\<beta> v))"
  have qpos: "0 < ?q v" for v
    by (rule quotient_of_denom_pos')
  have brep: "\<beta> = (\<lambda>v. of_int (?p v) / of_int (?q v))"
    by (auto simp: quotient_of_div)
  have "1 / (\<Prod>v<m. (of_int (?q v)::rat) ^ r v) \<le>
    \<bar>insertion (\<lambda>v. of_int (?p v) / of_int (?q v))
      (replace_coeff of_int P)\<bar>"
    by (rule roth_rational_evaluation_lower
      [where p="\<lambda>v. fst (quotient_of (\<beta> v))" and
        q="\<lambda>v. snd (quotient_of (\<beta> v))"])
      (use box qpos nz brep in auto)
  with brep show ?thesis by simp
qed

lemma roth_quotient_denom_le_height:
  "snd (quotient_of x) \<le> int (pheight_rat_height x)"
  using quotient_of_denom_pos'[of x] by (simp add: pheight_rat_height_def)

theorem roth_rational_evaluation_lower_height:
  fixes \<beta> :: "nat \<Rightarrow> rat" and P :: "int mpoly"
  assumes "pjet_poly_in_box m r P"
    and "insertion \<beta> (replace_coeff of_int P) \<noteq> (0::rat)"
  shows "1 / (\<Prod>v<m. (of_nat (pheight_rat_height (\<beta> v))::rat) ^ r v) \<le>
    \<bar>insertion \<beta> (replace_coeff of_int P)\<bar>"
proof -
  let ?D = "(\<Prod>v<m. (of_int (snd (quotient_of (\<beta> v)))::rat) ^ r v)"
  let ?H = "(\<Prod>v<m. (of_nat (pheight_rat_height (\<beta> v))::rat) ^ r v)"
  have "0 < ?D"
    by (intro prod_pos) (simp add: quotient_of_denom_pos')
  have "0 < ?H"
    by (intro prod_pos) simp
  have point: "(of_int (snd (quotient_of (\<beta> v)))::rat) \<le>
      of_nat (pheight_rat_height (\<beta> v))"
    for v
    using roth_quotient_denom_le_height[of "\<beta> v"] by simp
  have nonneg: "0 \<le> (of_int (snd (quotient_of (\<beta> v)))::rat)" for v
    using quotient_of_denom_pos'[of "\<beta> v"] by simp
  with point have powpoint: "(of_int (snd (quotient_of (\<beta> v)))::rat) ^ r v \<le>
      (of_nat (pheight_rat_height (\<beta> v))::rat) ^ r v"
    for v
    by (rule power_mono)
  have "?D \<le> ?H"
    by (intro prod_mono) (use powpoint nonneg in auto)
  with \<open>0 < ?D\<close> \<open>0 < ?H\<close> have inv: "1 / ?H \<le> 1 / ?D"
    by (simp add: divide_le_eq)
  have "1 / ?D \<le> \<bar>insertion \<beta> (replace_coeff of_int P)\<bar>"
    by (rule roth_rational_evaluation_lower_quotient[OF assms])
  with inv show ?thesis by linarith
qed

theorem roth_rational_evaluation_lower_height_real:
  fixes \<beta> :: "nat \<Rightarrow> rat" and P :: "int mpoly"
  assumes "pjet_poly_in_box m r P"
    and "insertion \<beta> (replace_coeff of_int P) \<noteq> (0::rat)"
  shows "1 / (\<Prod>v<m. real (pheight_rat_height (\<beta> v)) ^ r v) \<le>
    \<bar>of_rat (insertion \<beta> (replace_coeff of_int P))::real\<bar>"
proof -
  note h = roth_rational_evaluation_lower_height[OF assms]
  have "(of_rat (1 / (\<Prod>v<m.
      (of_nat (pheight_rat_height (\<beta> v))::rat) ^ r v))::real) \<le>
    of_rat \<bar>insertion \<beta> (replace_coeff of_int P)\<bar>"
    using h by (simp add: of_rat_less_eq)
  then show ?thesis by (simp add: of_rat_divide of_rat_prod of_rat_power)
qed

lemma roth_height_product_exp:
  fixes \<beta> :: "nat \<Rightarrow> rat"
  shows "1 / (\<Prod>v<m. real (pheight_rat_height (\<beta> v)) ^ r v) =
    exp (- (\<Sum>v<m. real (r v) * pheight_rat_log_height (\<beta> v)))"
  by (simp add: exp_sum exp_of_nat_mult pheight_rat_log_height_def exp_minus divide_inverse)

section \<open>Taylor evaluation and the triangle bound\<close>

lemma roth_insertion_Var_diff:
  fixes a b :: "nat \<Rightarrow> 'a::comm_ring_1"
  shows "insertion b (Var v - Const (a v)) = b v - a v"
proof -
  have eq: "Var v - Const (a v) = Var v + Const (-a v)"
    by (simp only: diff_conv_add_uminus pjet_Const_uminus[symmetric])
  show ?thesis
    by (simp only: eq insertion_add pjet_insertion_Var pjet_insertion_Const)
      simp
qed

lemma roth_taylor_evaluation:
  fixes P :: "'a::comm_ring_1 mpoly"
  shows "insertion b P =
    (\<Sum>I\<in>Poly_Mapping.keys (mapping_of (pjet_translate a P)).
      insertion a (pjet_hasse I P) *
        (\<Prod>v\<in>Poly_Mapping.keys I.
          (b v - a v) ^ Poly_Mapping.lookup I v))"
proof -
  let ?S = "Poly_Mapping.keys (mapping_of (pjet_translate a P))"
  let ?T = "\<lambda>I. Const (insertion a (pjet_hasse I P)) *
      (\<Prod>v\<in>Poly_Mapping.keys I.
        (Var v - Const (a v)) ^ Poly_Mapping.lookup I v)"
  have "finite ?S" by simp
  have expansion: "P = (\<Sum>I\<in>?S. ?T I)"
    by (simp add: pjet_taylor_identity_explicit pjet_hasse_eval)
  show ?thesis by (subst expansion)
      (simp add: pjet_insertion_sum[OF \<open>finite ?S\<close>] insertion_mult
        pjet_insertion_prod pjet_insertion_power roth_insertion_Var_diff)
qed

lemma roth_taylor_evaluation_abs:
  fixes P :: "real mpoly"
  shows "\<bar>insertion b P\<bar> \<le>
    (\<Sum>I\<in>Poly_Mapping.keys (mapping_of (pjet_translate a P)).
      \<bar>insertion a (pjet_hasse I P)\<bar> *
        (\<Prod>v\<in>Poly_Mapping.keys I.
          \<bar>b v - a v\<bar> ^ Poly_Mapping.lookup I v))"
  by (subst roth_taylor_evaluation[where a=a], rule order_trans[OF sum_abs])
     (simp add: abs_mult abs_prod power_abs)

section \<open>Bounds from balanced approximation heights\<close>

lemma roth_taylor_support_weight:
  fixes P :: "'a::comm_ring_1 mpoly"
  assumes lower: "ereal \<theta> \<le> roth_index m r a P"
    and mem: "I \<in> Poly_Mapping.keys (mapping_of (pjet_translate a P))"
  shows "\<theta> \<le> roth_weight m r I"
proof -
  have "roth_index m r a P \<le> ereal (roth_weight m r I)"
    using mem by (meson pjet_taylor_coeff_key roth_index_le_coeff)
  with lower have "ereal \<theta> \<le> ereal (roth_weight m r I)"
    by (rule order_trans)
  then show ?thesis by simp
qed

lemma roth_taylor_uniform_bound:
  fixes P :: "real mpoly" and u :: "nat \<Rightarrow> real"
  assumes "0 \<le> B"
    and near: "\<And>v. \<bar>b v - a v\<bar> \<le> u v"
    and "\<And>I. I \<in> Poly_Mapping.keys (mapping_of (pjet_translate a P))
      \<Longrightarrow> \<bar>insertion a (pjet_hasse I P)\<bar> \<le> B"
  shows "\<bar>insertion b P\<bar> \<le> B *
    (\<Sum>I\<in>Poly_Mapping.keys (mapping_of (pjet_translate a P)).
      (\<Prod>v\<in>Poly_Mapping.keys I. u v ^ Poly_Mapping.lookup I v))"
proof -
  have prod_bound: "(\<Prod>v\<in>Poly_Mapping.keys I. \<bar>b v - a v\<bar> ^ Poly_Mapping.lookup I v)
      \<le> (\<Prod>v\<in>Poly_Mapping.keys I. u v ^ Poly_Mapping.lookup I v)" for I
    by (rule prod_mono) (use near in \<open>auto intro: power_mono\<close>)
  show ?thesis unfolding sum_distrib_left
    by (rule order_trans[OF roth_taylor_evaluation_abs[where a=a]], intro sum_mono mult_mono)
       (use assms prod_bound in \<open>auto intro: prod_nonneg\<close>)
qed

lemma roth_weight_height_balance:
  fixes h :: "nat \<Rightarrow> real"
  assumes rpos: "\<And>v. v < m \<Longrightarrow> 0 < r v"
    and balance: "\<And>v. v < m \<Longrightarrow> L \<le> real (r v) * h v"
  shows "L * roth_weight m r I \<le> (\<Sum>v<m. real (Poly_Mapping.lookup I v) * h v)"
proof -
  have local: "L * (real (Poly_Mapping.lookup I v) / r v) \<le>
      real (Poly_Mapping.lookup I v) * h v"
    if "v < m" for v
  proof -
    have div: "L / r v \<le> h v"
      using rpos[OF that] balance[OF that]
      by (simp add: divide_le_eq mult.commute)
    have "real (Poly_Mapping.lookup I v) * (L / r v) \<le>
      real (Poly_Mapping.lookup I v) * h v"
      by (rule mult_left_mono[OF div]) simp
    then show ?thesis by (simp add: field_simps)
  qed
  have "(\<Sum>v<m. L * (real (Poly_Mapping.lookup I v) / r v)) \<le>
    (\<Sum>v<m. real (Poly_Mapping.lookup I v) * h v)"
  proof (rule sum_mono)
    fix v
    assume "v \<in> {..<m}"
    then have "v < m" by simp
    then show "L * (real (Poly_Mapping.lookup I v) / r v) \<le>
      real (Poly_Mapping.lookup I v) * h v"
      by (rule local)
  qed
  then show ?thesis by (simp add: roth_weight_def sum_distrib_left)
qed

lemma roth_error_product_exp:
  fixes h :: "nat \<Rightarrow> real"
  assumes "Poly_Mapping.keys I \<subseteq> {..<m}"
  shows "(\<Prod>v\<in>Poly_Mapping.keys I.
      exp (-\<kappa> * h v) ^ Poly_Mapping.lookup I v) =
    exp (-\<kappa> * (\<Sum>v<m. real (Poly_Mapping.lookup I v) * h v))"
    (is "?lhs = _")
proof -
  have point: "exp (-\<kappa> * h v) ^ Poly_Mapping.lookup I v =
      exp (-\<kappa> * (real (Poly_Mapping.lookup I v) * h v))"
    for v
    by (simp add: exp_of_nat_mult[symmetric] algebra_simps)
  have "?lhs =
    (\<Prod>v\<in>Poly_Mapping.keys I.
      exp (-\<kappa> * (real (Poly_Mapping.lookup I v) * h v)))"
    by (intro prod.cong) (use point in auto)
  moreover have "(\<Prod>v\<in>Poly_Mapping.keys I.
      exp (-\<kappa> * (real (Poly_Mapping.lookup I v) * h v))) =
    exp (\<Sum>v\<in>Poly_Mapping.keys I.
      -\<kappa> * (real (Poly_Mapping.lookup I v) * h v))"
    by (simp add: exp_sum)
  moreover have "(\<Sum>v\<in>Poly_Mapping.keys I.
      -\<kappa> * (real (Poly_Mapping.lookup I v) * h v)) =
    (\<Sum>v<m. -\<kappa> * (real (Poly_Mapping.lookup I v) * h v))"
    using assms by (intro sum.mono_neutral_left)
      (auto simp: not_in_keys_iff_lookup_eq_zero)
  moreover have "(\<Sum>v<m. -\<kappa> * (real (Poly_Mapping.lookup I v) * h v)) =
    -\<kappa> * (\<Sum>v<m. real (Poly_Mapping.lookup I v) * h v)"
    by (simp add: sum_distrib_left)
  ultimately show ?thesis by simp
qed

lemma roth_error_product_weight:
  fixes h :: "nat \<Rightarrow> real"
  assumes keys: "Poly_Mapping.keys I \<subseteq> {..<m}"
    and rpos: "\<And>v. v < m \<Longrightarrow> 0 < r v"
    and balance: "\<And>v. v < m \<Longrightarrow> L \<le> real (r v) * h v"
    and "0 \<le> \<kappa>"
  shows "(\<Prod>v\<in>Poly_Mapping.keys I.
      exp (-\<kappa> * h v) ^ Poly_Mapping.lookup I v) \<le>
    exp (-\<kappa> * L * roth_weight m r I)"
proof -
  have "\<kappa> * (L * roth_weight m r I) \<le>
      \<kappa> * (\<Sum>v<m. real (Poly_Mapping.lookup I v) * h v)"
    by (rule mult_left_mono[OF roth_weight_height_balance[OF rpos balance] \<open>0 \<le> \<kappa>\<close>])
  then have expl: "exp (-\<kappa> *
      (\<Sum>v<m. real (Poly_Mapping.lookup I v) * h v)) \<le>
      exp (-\<kappa> * L * roth_weight m r I)"
    by (simp add: mult.assoc)
  show ?thesis using keys expl roth_error_product_exp by simp
qed

lemma roth_error_product_index:
  fixes h :: "nat \<Rightarrow> real"
  assumes keys: "Poly_Mapping.keys I \<subseteq> {..<m}"
    and rpos: "\<And>v. v < m \<Longrightarrow> 0 < r v"
    and balance: "\<And>v. v < m \<Longrightarrow> L \<le> real (r v) * h v"
    and "0 \<le> \<kappa>" and "0 \<le> L"
    and weight: "\<theta> \<le> roth_weight m r I"
  shows "(\<Prod>v\<in>Poly_Mapping.keys I.
      exp (-\<kappa> * h v) ^ Poly_Mapping.lookup I v) \<le>
    exp (-\<kappa> * L * \<theta>)"
proof -
  have "0 \<le> \<kappa> * L" using \<open>0 \<le> \<kappa>\<close> \<open>0 \<le> L\<close> by simp
  with weight have "\<kappa> * L * \<theta> \<le> \<kappa> * L * roth_weight m r I"
    by (rule mult_left_mono)
  then have "exp (-\<kappa> * L * roth_weight m r I) \<le> exp (-\<kappa> * L * \<theta>)"
    by simp
  with roth_error_product_weight[OF keys rpos balance \<open>0 \<le> \<kappa>\<close>] show ?thesis by (rule order_trans)
qed

theorem roth_taylor_exponential_bound:
  fixes P :: "real mpoly" and h :: "nat \<Rightarrow> real"
  assumes "0 \<le> B"
    and keys: "\<And>I. I \<in> Poly_Mapping.keys (mapping_of (pjet_translate a P))
      \<Longrightarrow> Poly_Mapping.keys I \<subseteq> {..<m}"
    and rpos: "\<And>v. v < m \<Longrightarrow> 0 < r v"
    and balance: "\<And>v. v < m \<Longrightarrow> L \<le> real (r v) * h v"
    and "0 \<le> \<kappa>" and "0 \<le> L"
    and index: "ereal \<theta> \<le> roth_index m r a P"
    and near: "\<And>v. \<bar>b v - a v\<bar> \<le> exp (-\<kappa> * h v)"
    and coeff: "\<And>I. I \<in> Poly_Mapping.keys (mapping_of (pjet_translate a P))
      \<Longrightarrow> \<bar>insertion a (pjet_hasse I P)\<bar> \<le> B"
  shows "\<bar>insertion b P\<bar> \<le>
    B * real (card (Poly_Mapping.keys (mapping_of (pjet_translate a P)))) *
      exp (-\<kappa> * L * \<theta>)"
proof -
  let ?S = "Poly_Mapping.keys (mapping_of (pjet_translate a P))"
  let ?u = "\<lambda>v. exp (-\<kappa> * h v)"
  let ?E = "exp (-\<kappa> * L * \<theta>)"
  have one: "\<bar>insertion b P\<bar> \<le>
      B * (\<Sum>I\<in>?S.
        (\<Prod>v\<in>Poly_Mapping.keys I.
          ?u v ^ Poly_Mapping.lookup I v))"
    by (rule roth_taylor_uniform_bound[where u="\<lambda>v. exp (-\<kappa> * h v)"])
      (use \<open>0 \<le> B\<close> near coeff in auto)
  have mon: "(\<Prod>v\<in>Poly_Mapping.keys I. ?u v ^ Poly_Mapping.lookup I v) \<le> ?E"
    if "I \<in> ?S" for I
  proof -
    show ?thesis by (rule roth_error_product_index[OF keys[OF that] rpos balance
        \<open>0 \<le> \<kappa>\<close> \<open>0 \<le> L\<close> roth_taylor_support_weight[OF index that]])
  qed
  have sum_le: "(\<Sum>I\<in>?S.
        (\<Prod>v\<in>Poly_Mapping.keys I.
          ?u v ^ Poly_Mapping.lookup I v)) \<le> real (card ?S) * ?E"
  proof -
    have "(\<Sum>I\<in>?S.
        (\<Prod>v\<in>Poly_Mapping.keys I.
          ?u v ^ Poly_Mapping.lookup I v)) \<le> (\<Sum>I\<in>?S. ?E)"
      by (intro sum_mono) (use mon in auto)
    then show ?thesis by simp
  qed
  have "B * (\<Sum>I\<in>?S.
        (\<Prod>v\<in>Poly_Mapping.keys I.
          ?u v ^ Poly_Mapping.lookup I v)) \<le>
      B * (real (card ?S) * ?E)"
    by (rule mult_left_mono[OF sum_le \<open>0 \<le> B\<close>])
  with one show ?thesis by (simp add: mult.assoc)
qed

lemma roth_taylor_support_keys_box:
  fixes P :: "real mpoly"
  assumes box: "pjet_poly_in_box m r P"
    and mem: "I \<in> Poly_Mapping.keys (mapping_of (pjet_translate a P))"
  shows "Poly_Mapping.keys I \<subseteq> {..<m}"
proof -
  have "insertion a (pjet_hasse I P) \<noteq> 0"
    using mem by (simp add: pjet_taylor_coeff_key pjet_hasse_eval)
  then have "pjet_hasse I P \<noteq> 0"
    by auto
  then obtain K where "MPoly_Type.coeff (pjet_hasse I P) K \<noteq> 0"
    by (metis coeff_all_0)
  then have "MPoly_Type.coeff P (K + I) \<noteq> 0"
    by (rule pjet_hasse_coeff_support)
  with box have ki: "K + I \<in> pjet_exponent_box m r"
    by (auto simp: pjet_poly_in_box_def
      MPoly_Type.coeff_def in_keys_iff)
  show ?thesis
  proof
    fix v
    assume "v \<in> Poly_Mapping.keys I"
    then have "Poly_Mapping.lookup I v \<noteq> 0"
      by (simp add: in_keys_iff)
    then have "Poly_Mapping.lookup (K + I) v \<noteq> 0"
      by (simp add: lookup_add)
    then have "v \<in> Poly_Mapping.keys (K + I)"
      by (simp add: in_keys_iff)
    then show "v \<in> {..<m}" using pjet_exponent_box_keys[OF ki] by auto
  qed
qed

corollary roth_taylor_exponential_bound_box:
  fixes P :: "real mpoly" and h :: "nat \<Rightarrow> real"
  assumes box: "pjet_poly_in_box m r P"
    and "0 \<le> B"
    and rpos: "\<And>v. v < m \<Longrightarrow> 0 < r v"
    and balance: "\<And>v. v < m \<Longrightarrow> L \<le> real (r v) * h v"
    and "0 \<le> \<kappa>" and "0 \<le> L"
    and index: "ereal \<theta> \<le> roth_index m r a P"
    and near: "\<And>v. \<bar>b v - a v\<bar> \<le> exp (-\<kappa> * h v)"
    and coeff: "\<And>I. I \<in> Poly_Mapping.keys (mapping_of (pjet_translate a P))
      \<Longrightarrow> \<bar>insertion a (pjet_hasse I P)\<bar> \<le> B"
  shows "\<bar>insertion b P\<bar> \<le>
    B * real (card (Poly_Mapping.keys (mapping_of (pjet_translate a P)))) *
      exp (-\<kappa> * L * \<theta>)"
proof (rule roth_taylor_exponential_bound[OF \<open>0 \<le> B\<close> _ rpos balance \<open>0 \<le> \<kappa>\<close>
    \<open>0 \<le> L\<close> index near coeff])
  fix I
  assume "I \<in> Poly_Mapping.keys (mapping_of (pjet_translate a P))"
  then show "Poly_Mapping.keys I \<subseteq> {..<m}"
    by (rule roth_taylor_support_keys_box[OF box])
qed

lemma roth_insertion_of_rat:
  fixes P :: "rat mpoly" and \<beta> :: "nat \<Rightarrow> rat"
  shows "(of_rat (insertion \<beta> P)::real) =
    insertion (\<lambda>v. of_rat (\<beta> v)) (replace_coeff of_rat P)"
proof (induction P rule: mpoly_induct)
  case (monom I c)
  then show ?case by (simp add: replace_coeff_monom pjet_insertion_monom
      of_rat_mult of_rat_prod of_rat_power)
next
  case (sum P Q I c)
  then show ?case by (simp add: replace_coeff_add insertion_add of_rat_add)
qed

lemma roth_integer_polynomial_cast:
  fixes P :: "int mpoly"
  shows "replace_coeff of_rat (replace_coeff (of_int::int \<Rightarrow> rat) P) =
    (replace_coeff (of_int::int \<Rightarrow> real) P)"
  by (simp add: pjet_replace_coeff_comp o_def)

lemma roth_integer_evaluation_cast:
  fixes P :: "int mpoly" and \<beta> :: "nat \<Rightarrow> rat"
  shows "(of_rat (insertion \<beta> (replace_coeff (of_int::int \<Rightarrow> rat) P))::real) =
    insertion (\<lambda>v. of_rat (\<beta> v)) (replace_coeff (of_int::int \<Rightarrow> real) P)"
  by (simp add: roth_insertion_of_rat roth_integer_polynomial_cast)

theorem roth_rational_evaluation_lower_exp:
  fixes \<beta> :: "nat \<Rightarrow> rat" and P :: "int mpoly"
  assumes "pjet_poly_in_box m r P"
    and "insertion \<beta> (replace_coeff of_int P) \<noteq> (0::rat)"
  shows "exp (- (\<Sum>v<m. real (r v) * pheight_rat_log_height (\<beta> v))) \<le>
    \<bar>insertion (\<lambda>v. of_rat (\<beta> v))
      (replace_coeff (of_int::int \<Rightarrow> real) P)\<bar>"
  using assms roth_rational_evaluation_lower_height_real
  by (simp add: roth_height_product_exp roth_integer_evaluation_cast)

lemma roth_int_cast_keys_real:
  fixes P :: "int mpoly"
  shows "Poly_Mapping.keys (mapping_of (replace_coeff (of_int::int \<Rightarrow> real) P)) =
    Poly_Mapping.keys (mapping_of P)"
  by (auto simp: in_keys_iff MPoly_Type.coeff_def[symmetric] coeff_replace_coeff)

lemma roth_int_cast_box_real:
  fixes P :: "int mpoly"
  assumes "pjet_poly_in_box m r P"
  shows "pjet_poly_in_box m r (replace_coeff (of_int::int \<Rightarrow> real) P)"
  using assms by (simp add: pjet_poly_in_box_def roth_int_cast_keys_real)

theorem roth_evaluation_sandwich:
  fixes P :: "int mpoly" and \<beta> :: "nat \<Rightarrow> rat"
    and a h :: "nat \<Rightarrow> real"
  assumes box: "pjet_poly_in_box m r P"
    and nz: "insertion \<beta> (replace_coeff of_int P) \<noteq> (0::rat)"
    and "0 \<le> B"
    and rpos: "\<And>v. v < m \<Longrightarrow> 0 < r v"
    and balance: "\<And>v. v < m \<Longrightarrow> L \<le> real (r v) * h v"
    and "0 \<le> \<kappa>" and "0 \<le> L"
    and index: "ereal \<theta> \<le> roth_index m r a
      (replace_coeff (of_int::int \<Rightarrow> real) P)"
    and near: "\<And>v. \<bar>of_rat (\<beta> v) - a v\<bar> \<le> exp (-\<kappa> * h v)"
    and coeff: "\<And>I. I \<in> Poly_Mapping.keys
        (mapping_of (pjet_translate a (replace_coeff (of_int::int \<Rightarrow> real) P)))
      \<Longrightarrow> \<bar>insertion a (pjet_hasse I (replace_coeff (of_int::int \<Rightarrow> real) P))\<bar> \<le> B"
  shows "exp (- (\<Sum>v<m. real (r v) * pheight_rat_log_height (\<beta> v))) \<le>
    B * real (card (Poly_Mapping.keys
      (mapping_of (pjet_translate a (replace_coeff (of_int::int \<Rightarrow> real) P))))) *
      exp (-\<kappa> * L * \<theta>)"
proof -
  let ?R = "replace_coeff (of_int::int \<Rightarrow> real) P"
  let ?b = "\<lambda>v. of_rat (\<beta> v)"
  have "exp (- (\<Sum>v<m. real (r v) * pheight_rat_log_height (\<beta> v))) \<le>
      \<bar>insertion ?b ?R\<bar>"
    by (rule roth_rational_evaluation_lower_exp[OF box nz])
  moreover have "\<bar>insertion ?b ?R\<bar> \<le>
      B * real (card (Poly_Mapping.keys (mapping_of (pjet_translate a ?R)))) *
        exp (-\<kappa> * L * \<theta>)"
    by (rule roth_taylor_exponential_bound_box)
      (use box \<open>0 \<le> B\<close> rpos balance \<open>0 \<le> \<kappa>\<close> \<open>0 \<le> L\<close> index near coeff
        roth_int_cast_box_real[OF box] in auto)
  ultimately show ?thesis by linarith
qed

lemma roth_real_monom_eval_bound:
  fixes a :: "nat \<Rightarrow> real" and c :: int
  assumes "I \<in> pjet_exponent_box m r"
  shows "\<bar>insertion a (MPoly_Type.monom I (of_int c))\<bar> \<le>
    real (nat \<bar>c\<bar>) *
      (\<Prod>v<m. max 1 \<bar>a v\<bar> ^ r v)"
proof -
  let ?A = "\<lambda>v. max 1 \<bar>a v\<bar>"
  have keys: "Poly_Mapping.keys I \<subseteq> {..<m}"
    by (rule pjet_exponent_box_keys[OF assms])
  have point: "\<bar>a v\<bar> ^ Poly_Mapping.lookup I v \<le> ?A v ^ r v"
    if "v \<in> Poly_Mapping.keys I" for v
  proof -
    have vr: "Poly_Mapping.lookup I v \<le> r v"
      by (rule pjet_exponent_box_lookup_le[OF assms]) (use keys that in auto)
    have "\<bar>a v\<bar> ^ Poly_Mapping.lookup I v \<le> ?A v ^ Poly_Mapping.lookup I v"
      by (intro power_mono) simp_all
    also have "... \<le> ?A v ^ r v"
      by (rule power_increasing[OF vr]) simp
    finally show ?thesis .
  qed
  have "(\<Prod>v\<in>Poly_Mapping.keys I. \<bar>a v\<bar> ^ Poly_Mapping.lookup I v) \<le>
      (\<Prod>v\<in>Poly_Mapping.keys I. ?A v ^ r v)"
    by (intro prod_mono) (use point in auto)
  moreover have "(\<Prod>v\<in>Poly_Mapping.keys I. ?A v ^ r v) \<le> (\<Prod>v<m. ?A v ^ r v)"
    by (intro prod_mono2) (use keys in auto)
  moreover have "\<bar>insertion a (MPoly_Type.monom I (of_int c))\<bar> =
      real (nat \<bar>c\<bar>) *
        (\<Prod>v\<in>Poly_Mapping.keys I. \<bar>a v\<bar> ^ Poly_Mapping.lookup I v)"
    by (simp add: pjet_insertion_monom abs_mult abs_prod power_abs)
  ultimately show ?thesis by (simp add: mult_left_mono)
qed

lemma roth_int_real_cast_expansion:
  fixes P :: "int mpoly"
  shows "replace_coeff (of_int::int \<Rightarrow> real) P =
    (\<Sum>I\<in>Poly_Mapping.keys (mapping_of P).
      MPoly_Type.monom I (of_int (MPoly_Type.coeff P I)))"
  by (subst pjet_sum_monom[of "replace_coeff (of_int::int \<Rightarrow> real) P"])
    (simp add: roth_int_cast_keys_real coeff_replace_coeff)

theorem roth_real_poly_eval_bound:
  fixes a :: "nat \<Rightarrow> real" and P :: "int mpoly"
  assumes "pjet_poly_in_box m r P"
  shows "\<bar>insertion a (replace_coeff (of_int::int \<Rightarrow> real) P)\<bar> \<le>
    real (card (Poly_Mapping.keys (mapping_of P))) *
      real (pheight_int_coeff_sup P) *
      (\<Prod>v<m. max 1 \<bar>a v\<bar> ^ r v)"
proof -
  let ?S = "Poly_Mapping.keys (mapping_of P)"
  let ?E = "(\<Prod>v<m. max 1 \<bar>a v\<bar> ^ r v)"
  let ?H = "real (pheight_int_coeff_sup P)"
  have support: "I \<in> pjet_exponent_box m r" if "I \<in> ?S" for I
    using assms that by (auto simp: pjet_poly_in_box_def)
  have coeff: "real (nat \<bar>MPoly_Type.coeff P I\<bar>) \<le> ?H" for I
    using pheight_int_coeff_sup_coeff[of P I] by simp
  have "0 \<le> ?E" by (intro prod_nonneg) simp
  have each: "\<bar>insertion a (MPoly_Type.monom I
      (of_int (MPoly_Type.coeff P I)))\<bar> \<le> ?H * ?E"
    if "I \<in> ?S" for I
  proof -
    have "\<bar>insertion a (MPoly_Type.monom I
      (of_int (MPoly_Type.coeff P I)))\<bar> \<le>
      real (nat \<bar>MPoly_Type.coeff P I\<bar>) * ?E"
      by (rule roth_real_monom_eval_bound[OF support[OF that]])
    moreover have "real (nat \<bar>MPoly_Type.coeff P I\<bar>) * ?E \<le> ?H * ?E"
      by (rule mult_right_mono[OF coeff \<open>0 \<le> ?E\<close>])
    ultimately show ?thesis by linarith
  qed
  have eval: "insertion a (replace_coeff (of_int::int \<Rightarrow> real) P) =
      (\<Sum>I\<in>?S. insertion a
        (MPoly_Type.monom I (of_int (MPoly_Type.coeff P I))))"
    by (simp add: roth_int_real_cast_expansion pjet_insertion_sum)
  have "\<bar>insertion a (replace_coeff (of_int::int \<Rightarrow> real) P)\<bar> \<le>
      (\<Sum>I\<in>?S. \<bar>insertion a
        (MPoly_Type.monom I (of_int (MPoly_Type.coeff P I)))\<bar>)"
    by (simp add: eval)
  also have "... \<le> (\<Sum>I\<in>?S. ?H * ?E)"
    by (intro sum_mono each)
  also have "... = real (card ?S) * ?H * ?E"
    by (simp add: mult.assoc)
  finally show ?thesis .
qed

lemma roth_hasse_cast_real:
  fixes P :: "int mpoly"
  shows "replace_coeff of_int (pjet_hasse J P) =
    (pjet_hasse J (replace_coeff of_int P) :: real mpoly)"
  by (simp add: coeff_eq[symmetric] fun_eq_iff
    pjet_hasse_coeff_exact coeff_replace_coeff)

theorem roth_hasse_real_eval_bound:
  fixes a :: "nat \<Rightarrow> real" and P :: "int mpoly"
  assumes "pjet_poly_in_box m r P"
  shows "\<bar>insertion a (pjet_hasse J (replace_coeff (of_int::int \<Rightarrow> real) P))\<bar> \<le>
    real (card (pjet_exponent_box m r)) *
      real (2 ^ (\<Sum>v<m. r v) * pheight_int_coeff_sup P) *
      (\<Prod>v<m. max 1 \<bar>a v\<bar> ^ r v)"
proof -
  let ?Q = "pjet_hasse J P"
  let ?E = "(\<Prod>v<m. max 1 \<bar>a v\<bar> ^ r v)"
  have qb: "pjet_poly_in_box m r ?Q"
    by (rule roth_hasse_box_int[OF assms])
  have eval: "\<bar>insertion a (pjet_hasse J (replace_coeff of_int P))\<bar> \<le>
      real (card (Poly_Mapping.keys (mapping_of ?Q))) *
        real (pheight_int_coeff_sup ?Q) * ?E"
    by (simp only: roth_hasse_cast_real[symmetric])
      (rule roth_real_poly_eval_bound[OF qb])
  have cards: "card (Poly_Mapping.keys (mapping_of ?Q)) \<le> card (pjet_exponent_box m r)"
    using qb by (meson pjet_poly_in_box_def card_mono finite_pjet_exponent_box)
  have "0 \<le> ?E" by (intro prod_nonneg) simp
  have hh: "real (pheight_int_coeff_sup ?Q) \<le>
      real (2 ^ (\<Sum>v<m. r v) * pheight_int_coeff_sup P)"
    using roth_hasse_coeff_sup[OF assms] by (metis of_nat_le_iff)
  have prod: "real (card (Poly_Mapping.keys (mapping_of ?Q))) *
      real (pheight_int_coeff_sup ?Q) \<le>
    real (card (pjet_exponent_box m r)) *
      real (2 ^ (\<Sum>v<m. r v) * pheight_int_coeff_sup P)"
    using cards by (intro mult_mono hh) simp_all
  have "real (card (Poly_Mapping.keys (mapping_of ?Q))) *
      real (pheight_int_coeff_sup ?Q) * ?E \<le>
    real (card (pjet_exponent_box m r)) *
      real (2 ^ (\<Sum>v<m. r v) * pheight_int_coeff_sup P) * ?E"
    by (rule mult_right_mono[OF prod \<open>0 \<le> ?E\<close>])
  then show ?thesis using eval by linarith
qed

theorem roth_evaluation_sandwich_height:
  fixes P :: "int mpoly" and \<beta> :: "nat \<Rightarrow> rat"
    and a h :: "nat \<Rightarrow> real"
  assumes box: "pjet_poly_in_box m r P"
    and nz: "insertion \<beta> (replace_coeff of_int P) \<noteq> (0::rat)"
    and rpos: "\<And>v. v < m \<Longrightarrow> 0 < r v"
    and balance: "\<And>v. v < m \<Longrightarrow> L \<le> real (r v) * h v"
    and "0 \<le> \<kappa>" and "0 \<le> L"
    and index: "ereal \<theta> \<le> roth_index m r a
      (replace_coeff (of_int::int \<Rightarrow> real) P)"
    and near: "\<And>v. \<bar>of_rat (\<beta> v) - a v\<bar> \<le> exp (-\<kappa> * h v)"
  shows "exp (- (\<Sum>v<m. real (r v) * pheight_rat_log_height (\<beta> v))) \<le>
    (real (card (pjet_exponent_box m r)) *
      real (2 ^ (\<Sum>v<m. r v) * pheight_int_coeff_sup P) *
      (\<Prod>v<m. max 1 \<bar>a v\<bar> ^ r v)) *
    real (card (Poly_Mapping.keys
      (mapping_of (pjet_translate a (replace_coeff (of_int::int \<Rightarrow> real) P))))) *
      exp (-\<kappa> * L * \<theta>)"
proof -
  let ?B = "real (card (pjet_exponent_box m r)) *
      real (2 ^ (\<Sum>v<m. r v) * pheight_int_coeff_sup P) *
      (\<Prod>v<m. max 1 \<bar>a v\<bar> ^ r v)"
  have "0 \<le> ?B"
    by (intro mult_nonneg_nonneg prod_nonneg) simp_all
  have coeff: "\<bar>insertion a (pjet_hasse I
      (replace_coeff (of_int::int \<Rightarrow> real) P))\<bar> \<le> ?B"
    for I
    by (rule roth_hasse_real_eval_bound[OF box])
  show ?thesis by (rule roth_evaluation_sandwich[OF box nz \<open>0 \<le> ?B\<close> rpos balance
      \<open>0 \<le> \<kappa>\<close> \<open>0 \<le> L\<close> index near]) (use coeff in auto)
qed

lemma roth_real_taylor_card_bound:
  fixes P :: "real mpoly"
  assumes "pjet_poly_in_box m r P"
  shows "card (Poly_Mapping.keys (mapping_of (pjet_translate a P))) \<le>
    card (pjet_exponent_box m r)"
  by (rule card_mono[OF finite_pjet_exponent_box])
     (use assms in \<open>auto simp: pjet_taylor_coeff_key[symmetric] intro: roth_taylor_index_box\<close>)

lemma roth_low_index_derivative:
  fixes P :: "int mpoly" and \<beta> :: "nat \<Rightarrow> rat"
  assumes "roth_index m r \<beta> (replace_coeff (of_int::int \<Rightarrow> rat) P) < ereal t"
  obtains J where "roth_weight m r J < t"
    "insertion \<beta> (replace_coeff (of_int::int \<Rightarrow> rat) (pjet_hasse J P)) \<noteq> 0"
proof -
  let ?Q = "replace_coeff (of_int::int \<Rightarrow> rat) P"
  have "?Q \<noteq> 0"
    using assms by auto
  then obtain J where c: "pjet_taylor_coeff \<beta> J ?Q \<noteq> 0"
    and idx: "roth_index m r \<beta> ?Q = ereal (roth_weight m r J)"
    by (rule roth_index_attained)
  have wt: "roth_weight m r J < t" using assms idx by simp
  have "insertion \<beta> (replace_coeff (of_int::int \<Rightarrow> rat) (pjet_hasse J P)) \<noteq> 0"
    using c by (simp add: pjet_hasse_eval[symmetric] roth_hasse_cast[symmetric])
  with wt show thesis by (rule that)
qed

lemma roth_index_hasse_from_lower:
  fixes P :: "real mpoly"
  assumes "ereal t \<le> roth_index m r a P"
  shows "ereal (t - roth_weight m r J) \<le> roth_index m r a (pjet_hasse J P)"
proof -
  have le: "ereal t \<le> ereal (roth_weight m r J) +
      roth_index m r a (pjet_hasse J P)"
    using assms roth_index_hasse_add[of m r a P J] by (rule order_trans)
  have e: "ereal (t - roth_weight m r J) =
    ereal t - ereal (roth_weight m r J)" by simp
  have eq: "ereal t - ereal (roth_weight m r J) \<le>
      roth_index m r a (pjet_hasse J P) \<longleftrightarrow>
    ereal t \<le> roth_index m r a (pjet_hasse J P) +
      ereal (roth_weight m r J)"
    by (rule ereal_minus_le) simp
  show ?thesis using le eq e by (metis add.commute)
qed

end
