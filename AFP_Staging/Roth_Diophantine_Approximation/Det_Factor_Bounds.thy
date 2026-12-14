theory Det_Factor_Bounds
  imports Roth_Determinant_Bounds
begin

section \<open>Index bounds for determinants\<close>

lemma roth_index_sum_lower:
  fixes F :: "'b \<Rightarrow> rat mpoly"
  assumes "finite S"
    and "\<And>x. x\<in>S \<Longrightarrow> \<theta> \<le> roth_index m r a (F x)"
  shows "\<theta> \<le> roth_index m r a (\<Sum>x\<in>S. F x)"
  using assms
proof (induction S rule: finite_induct)
  case empty
  then show ?case by simp
next
  case (insert x S)
  have "\<theta> \<le> min (roth_index m r a (F x)) (roth_index m r a (\<Sum>x\<in>S. F x))"
    using insert by auto
  also have "\<dots> \<le> roth_index m r a (\<Sum>x\<in>insert x S. F x)"
    using insert.hyps by (simp add: roth_index_add)
  finally show ?case .
qed

lemma roth_index_prod_lower:
  fixes F :: "'b \<Rightarrow> rat mpoly"
  assumes "finite S"
  shows "(\<Sum>x\<in>S. roth_index m r a (F x)) \<le> roth_index m r a (\<Prod>x\<in>S. F x)"
  using assms
proof (induction S rule: finite_induct)
  case empty
  then show ?case by (simp add: roth_index_nonneg)
next
  case (insert x S)
  have "roth_index m r a (F x) + (\<Sum>y\<in>S. roth_index m r a (F y)) \<le>
        roth_index m r a (F x) + roth_index m r a (\<Prod>y\<in>S. F y)"
    by (rule add_left_mono[OF insert.IH])
  also have "\<dots> \<le> roth_index m r a (F x * (\<Prod>y\<in>S. F y))"
    by (rule roth_index_mult)
  finally show ?case using insert.hyps by simp
qed

lemma roth_index_left_mult_lower:
  fixes P Q :: "rat mpoly"
  shows "roth_index m r a Q \<le> roth_index m r a (P*Q)"
proof -
  have "roth_index m r a Q \<le> roth_index m r a P + roth_index m r a Q"
    using add_right_mono[OF roth_index_nonneg[of m r a P]] by simp
  also have "\<dots> \<le> roth_index m r a (P*Q)"
    by (rule roth_index_mult)
  finally show ?thesis .
qed

lemma roth_index_det_lower:
  fixes A :: "nat \<Rightarrow> nat \<Rightarrow> rat mpoly"
  assumes "\<And>q. q permutes {..<k} \<Longrightarrow> \<theta> \<le> (\<Sum>i<k. roth_index m r a (A i (q i)))"
  shows "\<theta> \<le> roth_index m r a (det (mat k k (\<lambda>(i,j). A i j)))"
proof -
  let ?Q = "{q. q permutes {..<k}}"
  have "finite ?Q" by (rule finite_permutations) simp
  have each: "\<theta> \<le> roth_index m r a (signof q * (\<Prod>i<k. A i (q i)))"
    if "q\<in>?Q" for q
  proof -
    have "\<theta> \<le> (\<Sum>i<k. roth_index m r a (A i (q i)))"
      by (rule assms) (use that in auto)
    also have "\<dots> \<le> roth_index m r a (\<Prod>i<k. A i (q i))"
      by (rule roth_index_prod_lower) simp
    also have "\<dots> \<le> roth_index m r a (signof q * (\<Prod>i<k. A i (q i)))"
      by (rule roth_index_left_mult_lower)
    finally show ?thesis .
  qed
  show ?thesis unfolding det_mat_expansion
    by (rule roth_index_sum_lower[OF \<open>finite ?Q\<close> each])
qed

lemma roth_index_hasse_lower:
  fixes P :: "rat mpoly"
  assumes ip: "roth_index m r a P = ereal t"
    and w: "roth_weight m r J \<le> L"
  shows "ereal (max 0 (t-L)) \<le> roth_index m r a (pjet_hasse J P)"
proof -
  have "ereal (t - roth_weight m r J) \<le> roth_index m r a (pjet_hasse J P)"
    using roth_index_hasse[of m r a P J] ip by simp
  with ereal_le_le w have "ereal (t-L) \<le> roth_index m r a (pjet_hasse J P)"
    by auto
  then show ?thesis using roth_index_nonneg[of m r a "pjet_hasse J P"]
    by (simp add: zero_ereal_def)
qed

lemma roth_weight_prefix_bound:
  assumes "0 < r n"
    and rb: "\<And>v. v<n \<Longrightarrow> r n \<le> r v"
  shows "roth_weight (Suc n) r J \<le> real (mwr_total_order (Suc n) J) / r n"
proof -
  have step: "real (Poly_Mapping.lookup J v) / r v \<le>
    real (Poly_Mapping.lookup J v) / r n"
    if "v<Suc n" for v
    using that rb \<open>0 < r n\<close> by (auto simp: less_Suc_eq divide_simps intro!: mult_mono)
  have "roth_weight (Suc n) r J =
    (\<Sum>v<Suc n. real (Poly_Mapping.lookup J v) / r v)"
    by (simp add: roth_weight_def)
  also have "\<dots> \<le> (\<Sum>v<Suc n. real (Poly_Mapping.lookup J v) / r n)"
    by (rule sum_mono) (use step in auto)
  also have "\<dots> = real (mwr_total_order (Suc n) J) / r n"
    by (simp add: mwr_total_order_def sum_divide_distrib add_divide_distrib)
  finally show ?thesis .
qed

lemma roth_weight_extend_zero:
  assumes "Poly_Mapping.keys J \<subseteq> {..<n}"
  shows "roth_weight (Suc n) r J = roth_weight n r J"
  using assms by (auto simp: in_keys_iff roth_weight_def)

lemma roth_weight_tensor_bound:
  assumes supp: "Poly_Mapping.keys J \<subseteq> {..<Suc n}"
    and ord: "mwr_total_order (Suc n) J \<le> i"
    and ib: "i \<le> r (Suc n)"
    and "0 < r n"
    and rb: "\<And>v. v<n \<Longrightarrow> r n \<le> r v"
  shows "roth_weight (Suc (Suc n)) r (J + Poly_Mapping.single (Suc n) j) \<le>
    real (r (Suc n)) / r n + real j / r (Suc n)"
proof -
  have ext: "roth_weight (Suc (Suc n)) r J = roth_weight (Suc n) r J"
    using roth_weight_extend_zero supp by blast
  have pref: "roth_weight (Suc n) r J \<le> real (mwr_total_order (Suc n) J) / r n"
    by (rule roth_weight_prefix_bound) (use supp \<open>0 < r n\<close> rb in auto)
  have "real (mwr_total_order (Suc n) J) / r n \<le>
    real (r (Suc n)) / r n"
    using ord ib \<open>0 < r n\<close> by (intro divide_right_mono) auto
  then show ?thesis
    using roth_weight_add roth_weight_single ext pref by force
qed

lemma roth_halving_antitone:
  fixes r :: "nat \<Rightarrow> nat"
  assumes half: "\<And>v. Suc v < m \<Longrightarrow> 2 * r (Suc v) \<le> r v"
    and v: "u \<le> v" "v<m"
  shows "r v \<le> r u"
  using v
proof (induction v arbitrary: u)
  case 0
  then show ?case by simp
next
  case (Suc v)
  then show ?case
    using half le_Suc_eq n_less_m_mult_n order_le_less by fastforce
qed

lemma roth_weight_tensor_halving:
  assumes half: "\<And>v. Suc v < Suc (Suc n) \<Longrightarrow> 2 * r (Suc v) \<le> r v"
    and supp: "Poly_Mapping.keys J \<subseteq> {..<Suc n}"
    and ord: "mwr_total_order (Suc n) J \<le> i"
    and ib: "i \<le> r (Suc n)"
    and "0 < r n"
  shows "roth_weight (Suc (Suc n)) r (J + Poly_Mapping.single (Suc n) j) \<le>
         real (r (Suc n)) / r n + real j / r (Suc n)"
proof (rule roth_weight_tensor_bound[OF supp ord ib \<open>0 < r n\<close>])
  fix v assume "v<n"
  with half show "r n \<le> r v"
    by (intro roth_halving_antitone [where r=r and m="Suc (Suc n)"]) auto
qed

lemma roth_index_det_hasse_weight:
  fixes P :: "rat mpoly"
  assumes ip: "roth_index m r a P = ereal t"
    and wb: "\<And>i j. i<k \<Longrightarrow> j<k \<Longrightarrow> roth_weight m r (J i j) \<le> \<rho> + real j / real R"
  shows "ereal (\<Sum>j<k. max 0 (t-\<rho>-real j / real R)) \<le>
         roth_index m r a (det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) P)))"
proof (rule roth_index_det_lower)
  fix q assume q: "q permutes {..<k}"
  have b: "ereal (max 0 (t-\<rho>-real (q i) / R)) \<le> roth_index m r a (pjet_hasse (J i (q i)) P)"
    if "i<k" for i
  proof -
    have w: "roth_weight m r (J i (q i)) \<le> \<rho> + real (q i) / real R"
      by (simp add: q permutes_bounded that wb)
    with roth_index_hasse_lower[OF ip w]
    show ?thesis by (simp add: algebra_simps)
  qed
  have "(\<Sum>i<k. max 0 (t-\<rho>-real (q i) / real R)) =
    (\<Sum>j<k. max 0 (t-\<rho>-real j / real R))"
    by (rule sum.permutes_inv[OF q])
  then show "ereal (\<Sum>j<k. max 0 (t-\<rho>-real j / real R)) \<le>
        (\<Sum>i<k. roth_index m r a (pjet_hasse (J i (q i)) P))"
    by (metis (mono_tags, lifting) b lessThan_iff sum_ereal sum_mono)
qed

lemma roth_max_shift_sum:
  fixes \<rho> t :: real
  assumes "0 \<le> \<rho>"
  shows "(\<Sum>j<k. max 0 (t-f j)) \<le> (\<Sum>j<k. max 0 (t-\<rho>-f j)) + real k * \<rho>"
proof -
  have step: "max 0 (t-f j) \<le> max 0 (t-\<rho>-f j) + \<rho>" for j
    using assms by (simp add: max_def; linarith)
  have "(\<Sum>j<k. max 0 (t-f j)) \<le> (\<Sum>j<k. max 0 (t-\<rho>-f j) + \<rho>)"
    by (rule sum_mono) (rule step)
  then show ?thesis by (simp add: sum.distrib)
qed

lemma roth_index_det_hasse_shift:
  fixes P :: "rat mpoly"
  assumes ip: "roth_index m r a P = ereal t"
    and wb: "\<And>i j. i<k \<Longrightarrow> j<k \<Longrightarrow> roth_weight m r (J i j) \<le> \<rho> + j / R"
    and "0 \<le> \<rho>"
  defines "V \<equiv> det (mat k k (\<lambda>(i,j). pjet_hasse (J i j) P))"
  defines "T \<equiv> (\<Sum>j<k. max 0 (t-real j / real R))"
  shows "ereal T \<le> roth_index m r a V + ereal (k * \<rho>)"
proof -
  let ?S = "(\<Sum>j<k. max 0 (t-\<rho>-real j / real R))"
  have h: "ereal ?S \<le> roth_index m r a V"
    unfolding V_def by (rule roth_index_det_hasse_weight[OF ip wb])
  have "T \<le> ?S + real k * \<rho>"
    using T_def \<open>0 \<le> \<rho>\<close> roth_max_shift_sum by presburger
  then have "ereal T \<le> ereal ?S + ereal (real k * \<rho>)"
    by simp
  also have "\<dots> \<le> roth_index m r a V + ereal (real k * \<rho>)"
    by (rule add_right_mono[OF h])
  finally show ?thesis .
qed

theorem roth_tensor_det_index_lower:
  fixes P :: "rat mpoly"
  assumes ip: "roth_index (Suc (Suc n)) r a P = ereal t"
    and half: "\<And>v. Suc v < Suc (Suc n) \<Longrightarrow> 2 * r (Suc v) \<le> r v"
    and "0 < r n"
    and "0 < r(Suc n)"
    and kn: "k \<le> Suc (r (Suc n))"
    and row: "\<And>i. i<k \<Longrightarrow>
      Poly_Mapping.keys (\<mu> i) \<subseteq> {..<Suc n} \<and> mwr_total_order (Suc n) (\<mu> i) \<le> i"
  shows "ereal (\<Sum>j<k. max 0 (t - real j / r (Suc n))) \<le>
    roth_index (Suc (Suc n)) r a
      (det (mat k k (\<lambda>(i,j). pjet_hasse (\<mu> i + Poly_Mapping.single (Suc n) j) P))) +
    ereal (real k * (r (Suc n) / (r n)))"
proof (rule roth_index_det_hasse_shift[OF ip])
  fix i j assume "i<k" and "j<k"
  have ib: "i \<le> r (Suc n)" using \<open>i<k\<close> kn by arith
  show "roth_weight (Suc (Suc n)) r (\<mu> i + Poly_Mapping.single (Suc n) j) \<le>
         r (Suc n) / (r n) + j / r (Suc n)"
    by (rule roth_weight_tensor_halving)
      (use half row[OF \<open>i<k\<close>] ib \<open>0 < r n\<close> in auto)
qed (use \<open>0 < r n\<close> in auto)

section \<open>Quadratic finite-sum estimate\<close>

lemma roth_ceiling_cutoff:
  fixes t :: real and R::nat
  defines "n \<equiv> nat \<lceil>real R*t/2\<rceil>"
  assumes "0\<le>t" and "t\<le>1" and "0<R" and "j<n"
  shows "real j / real R < t/2"
proof -
  have "int j < \<lceil>real R*t/2\<rceil>"
    using \<open>j<n\<close> \<open>0\<le>t\<close> unfolding n_def by simp
  then have "real j < real R*t/2"
    by (simp add: less_ceiling_iff)
  then show ?thesis
    using \<open>0<R\<close> by (simp add: field_simps divide_less_eq)
qed

lemma roth_sum_cutoff_lower:
  fixes t :: real
  assumes "0\<le>t" and "0<n" and "n\<le>k"
    and jb: "\<And>j. j<n \<Longrightarrow> real j / real R \<le> t/2"
  shows "real n*t/2 + t/2 \<le> (\<Sum>j<k. max 0 (t-real j / real R))"
proof -
  let ?f = "\<lambda>j. max 0 (t-real j / real R)"
  let ?g = "\<lambda>j. t/2 + (if j=0 then t/2 else 0)"
  have step: "?g j \<le> ?f j" if "j<n" for j
    using \<open>0\<le>t\<close> jb[OF that] that by (simp add: max_def; linarith)
  have "real n*t/2 + t/2 = (\<Sum>j<n. ?g j)"
    using \<open>0<n\<close> by (simp add: sum.distrib algebra_simps)
  also have "\<dots> \<le> (\<Sum>j<n. ?f j)"
    by (rule sum_mono) (use step in auto)
  also have "\<dots> \<le> (\<Sum>j<k. ?f j)"
    by (rule sum_mono2) (use \<open>n\<le>k\<close> in auto)
  finally show ?thesis .
qed

lemma roth_sum_quadratic_small:
  fixes t :: real
  assumes t0: "0\<le>t" and "t\<le>1" and "0<R" and "k\<le>Suc R"
  shows "real k * t^2 / 4 \<le> (\<Sum>j<k. max 0 (t-real j / real R))"
proof (cases "k=0 \<or> t=0")
  case True
  then show ?thesis by auto
next
  case False
  then have "0<k" and "0<t" using t0 by auto
  let ?n = "nat \<lceil>real R*t/2\<rceil>"
  have jn: "\<And>j. j<?n \<Longrightarrow> real j / real R < t/2"
    using roth_ceiling_cutoff[OF t0 \<open>t\<le>1\<close> \<open>0<R\<close>] by auto
  have nx: "real R*t/2 \<le> real ?n"
    by (rule of_nat_ceiling)
  with \<open>0<t\<close> \<open>0<R\<close> have "0<?n" by auto
  have "t^2 \<le> t"
    using mult_left_mono[OF \<open>t\<le>1\<close>, of t] t0 by (simp add: power2_eq_square)
  show ?thesis
  proof (cases "k\<le>?n")
    case True
    have jb: "real j / real R \<le> t/2" if "j<k" for j
      using that jn True by (smt (verit, del_insts) order_less_le_trans)
    have low: "real k*t/2 + t/2 \<le> (\<Sum>j<k. max 0 (t-real j / real R))"
      by (rule roth_sum_cutoff_lower[where n=k and R=R])
        (use t0 \<open>0<k\<close> jb in auto)
    have tt: "t^2/4 \<le> t/2"
      using t0 \<open>t^2 \<le> t\<close> by auto
    have "real k * t^2 / 4 \<le> real k*t/2"
      using mult_left_mono[OF tt, of "real k"] by simp
    also have "real k*t/2 \<le> (\<Sum>j<k. max 0 (t-real j / real R))"
      using t0 low by linarith
    finally show ?thesis .
  next
    case False
    then have "?n\<le>k" by arith
    with t0 \<open>0<?n\<close> jn have low: "real ?n*t/2 + t/2 \<le> (\<Sum>j<k. max 0 (t-real j / R))"
      by (intro roth_sum_cutoff_lower; fastforce)
    have a: "real R*t^2/4 \<le> real ?n*t/2"
      using mult_right_mono[OF nx] t0 by (simp add: power2_eq_square algebra_simps)
    have b: "real k*(t^2/4) \<le> (real R+1)*(t^2/4)"
      by (rule mult_right_mono) (use \<open>k\<le>Suc R\<close> in auto)
    have tt: "t^2/4 \<le> t/2"
      using t0 \<open>t^2 \<le> t\<close> by simp
    show ?thesis using tt low a b by (simp add: algebra_simps)
  qed
qed

lemma roth_sum_nat_id: "(\<Sum>j<k. real j) = real k * real (k-1) / 2"
proof (induction k)
  case 0
  then show ?case by simp
next
  case (Suc k)
  then show ?case by (cases "k=0") (auto simp: algebra_simps)
qed

lemma roth_sum_large_half:
  fixes t :: real
  assumes "1\<le>t" and "0<R" and "k\<le>Suc R"
  shows "real k*t/2 \<le> (\<Sum>j<k. max 0 (t-real j / real R))"
proof -
  have jr: "real j / real R \<le> 1" if "j<k" for j
    using \<open>0<R\<close> \<open>k\<le>Suc R\<close> that by auto
  have kl: "real (k-1) / real R \<le> 1"
    using \<open>0<R\<close> \<open>k\<le>Suc R\<close> by auto
  have mid: "real k * real (k-1) / (2*real R) \<le> real k/2"
    using mult_left_mono[OF kl] by auto
  have nonneg: "0 \<le> t-real j / real R" if "j<k" for j
    using jr[OF that] \<open>1\<le>t\<close> by linarith
  have eq: "(\<Sum>j<k. max 0 (t-real j / real R)) = (\<Sum>j<k. t-real j / real R)"
    by (rule sum.cong) (use nonneg in auto)
  have formula: "(\<Sum>j<k. max 0 (t-real j / real R)) = real k*t - real k * real (k-1) / (2*real R)"
    by (simp add: eq sum_subtractf sum_divide_distrib[symmetric]
      roth_sum_nat_id algebra_simps)
  have "real k*t/2 \<le> real k*t-real k/2"
    using mult_left_mono[OF \<open>1\<le>t\<close>, of "real k/2"] by linarith
  with mid formula show ?thesis by linarith
qed

theorem roth_sum_quadratic:
  fixes t :: real
  assumes "0\<le>t" and "t\<le>real m"
    and "2\<le>m" and "0<R" and "k\<le>Suc R"
  shows "real k * t^2 / (2*real m) \<le> (\<Sum>j<k. max 0 (t-real j / real R))"
proof (cases "t\<le>1")
  case True
  have td: "t^2/(2*real m) \<le> t^2/4"
    by (rule divide_left_mono) (use \<open>2\<le>m\<close> in auto)
  have "real k*t^2/(2*real m) = real k*(t^2/(2*real m))"
    by (simp add: algebra_simps)
  also have "\<dots> \<le> real k*(t^2/4)"
    by (rule mult_left_mono[OF td]) simp
  also have "\<dots> \<le> (\<Sum>j<k. max 0 (t-real j / real R))"
    using roth_sum_quadratic_small[OF \<open>0\<le>t\<close> True \<open>0<R\<close> \<open>k\<le>Suc R\<close>] by linarith
  finally show ?thesis .
next
  case False
  then have "1\<le>t" by simp
  have td: "t^2/(2*real m) \<le> t/2"
    using mult_right_mono[OF \<open>t\<le>real m\<close>, of t] \<open>0\<le>t\<close> \<open>2\<le>m\<close>
    by (simp add: power2_eq_square field_simps)
  have "real k*t^2/(2*real m) = real k*(t^2/(2*real m))"
    by (simp add: algebra_simps)
  also have "\<dots> \<le> real k*(t/2)"
    by (rule mult_left_mono[OF td]) simp
  also have "\<dots> \<le> (\<Sum>j<k. max 0 (t-real j / real R))"
    using roth_sum_large_half[OF \<open>1\<le>t\<close> \<open>0<R\<close> \<open>k\<le>Suc R\<close>] by linarith
  finally show ?thesis .
qed

theorem roth_tensor_det_index_quadratic:
  fixes P :: "rat mpoly"
  assumes ip: "roth_index (Suc (Suc n)) r a P = ereal t"
    and "0\<le>t" and tm: "t\<le>real (Suc (Suc n))"
    and half: "\<And>v. Suc v < Suc (Suc n) \<Longrightarrow> 2 * r (Suc v) \<le> r v"
    and "0<r n" and rl: "0<r (Suc n)"
    and kn: "k \<le> Suc (r (Suc n))"
    and row: "\<And>i. i<k \<Longrightarrow>
      Poly_Mapping.keys (\<mu> i) \<subseteq> {..<Suc n} \<and>
      mwr_total_order (Suc n) (\<mu> i) \<le> i"
  shows "ereal (real k * t^2 / (2 * real (Suc (Suc n)))) \<le>
    roth_index (Suc (Suc n)) r a
      (det (mat k k (\<lambda>(i,j). pjet_hasse (\<mu> i + Poly_Mapping.single (Suc n) j) P))) +
    ereal (real k * (real (r (Suc n)) / r n))"
proof -
  have "real k * t^2 / (2 * real (Suc (Suc n))) \<le> (\<Sum>j<k. max 0 (t - real j / r (Suc n)))"
    by (rule roth_sum_quadratic[OF \<open>0\<le>t\<close> tm _ rl kn]) simp
  with roth_tensor_det_index_lower[OF ip]
  show ?thesis
    using ereal_le_le half kn rl row \<open>0<r n\<close> by blast
qed

section \<open>Index attained inside the degree box\<close>

lemma roth_box_weight_le_dim:
  assumes "I \<in> pjet_exponent_box m r"
    and "\<And>v. v<m \<Longrightarrow> 0 < r v"
  shows "roth_weight m r I \<le> real m"
proof -
  have step: "real (Poly_Mapping.lookup I v) / r v \<le> 1" if "v<m" for v
    using assms pjet_exponent_box_lookup_le that by force
  have "roth_weight m r I \<le> (\<Sum>v<m. (1::real))"
    unfolding roth_weight_def by (meson step lessThan_iff sum_mono)
  then show ?thesis by simp
qed

lemma roth_index_box_attained:
  fixes P :: "rat mpoly"
  assumes box: "pjet_poly_in_box m r P"
    and "P\<noteq>0"
    and pos: "\<And>v. v<m \<Longrightarrow> 0<r v"
  obtains t where "roth_index m r a P = ereal t" "0\<le>t" "t\<le>real m"
proof -
  obtain I where tc: "pjet_taylor_coeff a I P \<noteq> 0"
    and ip: "roth_index m r a P = ereal (roth_weight m r I)"
    using roth_index_attained[OF \<open>P\<noteq>0\<close>] by blast
  have "roth_weight m r I \<le> m"
    by (simp add: roth_taylor_index_box[OF box tc] pos roth_box_weight_le_dim)
  with ip roth_weight_nonneg show thesis
    by (rule that)
qed

lemma roth_halving_positive_all:
  fixes r :: "nat \<Rightarrow> nat"
  assumes half: "\<And>v. Suc v < Suc (Suc n) \<Longrightarrow> 2 * r (Suc v) \<le> r v"
    and "0<r n" and rl: "0<r (Suc n)"
    and vm: "v < Suc (Suc n)"
  shows "0<r v"
proof (cases "v = Suc n")
  case True
  then show ?thesis using rl by simp
next
  case False
  then have "v\<le>n" using vm by arith
  with half have "r n \<le> r v"
    by (intro roth_halving_antitone [where r=r and m="Suc (Suc n)"]) auto
  with \<open>0<r n\<close> show ?thesis by arith
qed

theorem roth_tensor_det_index_quadratic_box:
  fixes P :: "rat mpoly"
  assumes box: "pjet_poly_in_box (Suc (Suc n)) r P"
    and "P\<noteq>0"
    and half: "\<And>v. Suc v < Suc (Suc n) \<Longrightarrow> 2 * r (Suc v) \<le> r v"
    and "0<r n" and rl: "0<r (Suc n)"
    and kn: "k \<le> Suc (r (Suc n))"
    and row: "\<And>i. i<k \<Longrightarrow>
      Poly_Mapping.keys (\<mu> i) \<subseteq> {..<Suc n} \<and>
      mwr_total_order (Suc n) (\<mu> i) \<le> i"
  shows "ereal (real k * (real_of_ereal (roth_index (Suc (Suc n)) r a P))^2 /
        (2 * real (Suc (Suc n)))) \<le>
    roth_index (Suc (Suc n)) r a
      (det (mat k k (\<lambda>(i,j). pjet_hasse (\<mu> i + Poly_Mapping.single (Suc n) j) P))) +
    ereal (real k * (real (r (Suc n)) / r n))"
proof -
  have pos: "0<r v" if "v<Suc (Suc n)" for v
    by (rule roth_halving_positive_all)
      (use half \<open>0<r n\<close> rl that in auto)
  obtain t where ip: "roth_index (Suc (Suc n)) r a P = ereal t"
    and "0\<le>t" and tm: "t\<le>real (Suc (Suc n))"
    by (rule roth_index_box_attained[OF box \<open>P\<noteq>0\<close>]) (use pos in auto)
  show ?thesis
    using roth_tensor_det_index_quadratic[OF ip \<open>0\<le>t\<close> tm half \<open>0<r n\<close> rl kn row]
    by (simp add: ip)
qed

section \<open>Nonzero factors of the tensor determinant\<close>

lemma roth_vars_uminus_rat:
  "vars (-(P::rat mpoly)) = vars P"
  by (simp add: vars_def uminus_mpoly.rep_eq)

lemma roth_vars_sign_mult:
  "vars (signof q * (P::rat mpoly)) = vars P"
  by (simp add: sign_def roth_vars_uminus_rat)

lemma roth_det_vars_subset:
  fixes A :: "nat \<Rightarrow> nat \<Rightarrow> rat mpoly"
  assumes "\<And>i j. i<k \<Longrightarrow> j<k \<Longrightarrow> vars (A i j) \<subseteq> S"
  shows "vars (det (mat k k (\<lambda>(i,j). A i j))) \<subseteq> S"
proof -
  let ?Q = "{q. q permutes {..<k}}"
  have term_vars: "vars (signof q * (\<Prod>i<k. A i (q i))) \<subseteq> S"
    if "q\<in>?Q" for q
  proof -
    have "vars (\<Prod>i<k. A i (q i)) \<subseteq> (\<Union>i<k. vars (A i (q i)))"
      by (rule pjet_vars_prod_subset) simp
    moreover have "(\<Union>i<k. vars (A i (q i))) \<subseteq> S"
      using assms permutes_bounded that by blast
    ultimately show ?thesis by (simp add: roth_vars_sign_mult)
  qed
  have "vars (\<Sum>q\<in>?Q. signof q * (\<Prod>i<k. A i (q i)))
    \<subseteq> (\<Union>q\<in>?Q. vars (signof q * (\<Prod>i<k. A i (q i))))"
    by (rule vars_setsum) (simp add: finite_permutations)
  then show ?thesis using term_vars by (auto simp: det_mat_expansion)
qed

lemma roth_det_right_vars:
  fixes \<psi> :: "nat \<Rightarrow> rat mpoly"
  assumes "\<And>l. l<k \<Longrightarrow> vars (\<psi> l) \<subseteq> {n}"
  shows "vars (det (mat k k (\<lambda>(l,j).
      pjet_hasse (Poly_Mapping.single n j) (\<psi> l)))) \<subseteq> {n}"
  using assms roth_hasse_vars_subset by (intro roth_det_vars_subset) blast

theorem roth_box_tensor_det_factors_bounded:
  fixes P :: "rat mpoly"
  assumes "pjet_poly_in_box (Suc n) r P"
    and "P \<noteq> 0"
  shows "\<exists>k \<mu> U L.
    0 < k \<and> k \<le> Suc (r n) \<and>
    roth_tensor_det_witness n k P \<mu> U L \<and>
    pjet_poly_in_box n (\<lambda>v. k*r v) U \<and>
    pjet_poly_in_box (Suc n) (\<lambda>v. k*r v) L \<and>
    vars U \<subseteq> {..<n} \<and> vars L \<subseteq> {n}"
proof -
  obtain B where sub: "B \<subseteq> roth_last_coeff P n ` {..r n}"
    and "B \<noteq> {}" and bd: "card B \<le> Suc (r n)"
    and ind: "roth_vs.independent B"
    and boxB: "\<forall>b\<in>B. pjet_poly_in_box n r b"
    and spl: "P = (\<Sum>b\<in>B. b * roth_right_factor P n (r n) B b)"
    using roth_tensor_basis_exists[OF assms]
    unfolding roth_tensor_basis_def by blast
  have fin: "finite B"
    by (meson sub finite_subset finite_imageI finite_atMost)
  let ?k = "card B"
  let ?\<phi> = "from_nat_into B"
  let ?\<psi> = "\<lambda>l. roth_right_factor P n (r n) B (?\<phi> l)"
  have bij: "bij_betw ?\<phi> {..<?k} B"
    by (rule Countable_Set.bij_betw_from_nat_into_finite[OF fin])
  with boxB have boxphi: "\<forall>l<?k. pjet_poly_in_box n r (?\<phi> l)"
    by (auto simp: bij_betw_def)
  have qv: "\<And>l. l<?k \<Longrightarrow> vars (?\<psi> l) \<subseteq> {n}"
    by (rule roth_right_factor_vars)
  have ri: "poly_indep ?k (\<lambda>l. mpoly_to_poly n (?\<psi> l))"
    by (rule roth_indexed_right_indep[OF bij sub ind fin])
  obtain \<mu> U L where
        wit: "roth_tensor_det_witness n ?k (\<Sum>l<?k. ?\<phi> l * ?\<psi> l) \<mu> U L"
    and ue: "U = det (mat ?k ?k (\<lambda>(i,l). pjet_hasse (\<mu> i) (?\<phi> l)))"
    and le: "L = det (mat ?k ?k (\<lambda>(l,j). pjet_hasse (Poly_Mapping.single n j) (?\<psi> l)))"
    using roth_tensor_det_factors[OF boxphi roth_indexed_set_indep[OF bij ind] qv ri] by blast
  have "0<?k" using \<open>B \<noteq> {}\<close> fin by (simp add: card_gt_0_iff)
  have boxpsi: "\<forall>l<?k. pjet_poly_in_box (Suc n) r (?\<psi> l)"
    by (simp add: roth_right_factor_box)
  have witP: "roth_tensor_det_witness n ?k P \<mu> U L"
    using wit roth_indexed_tensor_split[OF bij spl] by simp
  have ub: "pjet_poly_in_box n (\<lambda>v. ?k*r v) U"
    unfolding ue by (rule roth_box_det) (use boxphi in \<open>auto intro: pjet_hasse_preserves_box\<close>)
  have "pjet_poly_in_box (Suc n) (\<lambda>v. ?k*r v) L"
    unfolding le by (rule roth_box_det) (use boxpsi in \<open>auto intro: pjet_hasse_preserves_box\<close>)
  moreover have "vars U \<subseteq> {..<n}"
    by (rule pjet_vars_of_box[OF ub])
  moreover have "vars L \<subseteq> {n}"
    unfolding le by (rule roth_det_right_vars[OF qv])
  ultimately show ?thesis using \<open>0<?k\<close> bd witP ub
    by blast
qed

corollary roth_box_tensor_det_nonzero:
  fixes P :: "rat mpoly"
  assumes "pjet_poly_in_box (Suc n) r P"
    and "P \<noteq> 0"
  shows "\<exists>k \<mu>.
    0<k \<and> k\<le>Suc (r n) \<and>
    (\<forall>i<k. Poly_Mapping.keys (\<mu> i) \<subseteq> {..<n} \<and> mwr_total_order n (\<mu> i) \<le> i) \<and>
    det (mat k k (\<lambda>(i,j). pjet_hasse (\<mu> i + Poly_Mapping.single n j) P)) \<noteq> 0"
proof -
  obtain k \<mu> U L where k: "0 < k" "k \<le> Suc (r n)"
    and wit: "roth_tensor_det_witness n k P \<mu> U L"
    using roth_box_tensor_det_factors_bounded[OF assms] by blast
  show ?thesis
    by (intro exI[where x=k] exI[where x=\<mu>])
      (use k wit in \<open>auto simp: roth_tensor_det_witness_def\<close>)
qed

end
