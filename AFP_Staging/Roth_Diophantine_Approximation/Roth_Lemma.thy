theory Roth_Lemma
  imports Det_Factor_Bounds
begin

lemma roth_index_extend_dimension:
  fixes P :: "rat mpoly"
  assumes "vars P \<subseteq> {..<n}"
  shows "roth_index (Suc n) r a P = roth_index n r a P"
proof (cases "P=0")
  case True
  then show ?thesis by simp
next
  case False
  obtain I where ic: "pjet_taylor_coeff a I P \<noteq> 0"
    and ie: "roth_index n r a P = ereal (roth_weight n r I)"
    using roth_index_attained[OF False, where m=n and r=r and a=a] by blast
  have "roth_weight (Suc n) r I = roth_weight n r I"
    using ic assms roth_weight_extend_zero pjet_taylor_support_vars by blast
  then have le: "roth_index (Suc n) r a P \<le> roth_index n r a P"
    using roth_index_le_coeff[OF ic, of "Suc n" r] ie by simp
  obtain J where jc: "pjet_taylor_coeff a J P \<noteq> 0"
    and je: "roth_index (Suc n) r a P = ereal (roth_weight (Suc n) r J)"
    using roth_index_attained[OF False, where m="Suc n" and r=r and a=a]
    by blast
  have "roth_weight (Suc n) r J = roth_weight n r J"
    using jc assms roth_weight_extend_zero pjet_taylor_support_vars by blast
  then have "roth_index n r a P \<le> roth_index (Suc n) r a P"
    using roth_index_le_coeff[OF jc, of n r] je by simp
  with le show ?thesis by (rule antisym)
qed

lemma roth_weight_scale:
  assumes "0 < k"
  shows "roth_weight m r I = real k * roth_weight m (\<lambda>v. k*r v) I"
  using assms by (simp add: roth_weight_def sum_distrib_left)

lemma roth_index_scale_bound:
  fixes P :: "rat mpoly"
  assumes "0 < k" and "P \<noteq> 0"
    and bound: "roth_index m (\<lambda>v. k*r v) a P \<le> ereal C"
  shows "roth_index m r a P \<le> ereal (real k * C)"
proof -
  obtain I where tc: "pjet_taylor_coeff a I P \<noteq> 0"
    and ie: "roth_index m (\<lambda>v. k*r v) a P = ereal (roth_weight m (\<lambda>v. k*r v) I)"
    using roth_index_attained[OF \<open>P \<noteq> 0\<close>, where m=m and r="\<lambda>v. k*r v"
      and a=a] by blast
  have w: "roth_weight m (\<lambda>v. k*r v) I \<le> C"
    using ie bound by simp
  have "real k * roth_weight m (\<lambda>v. k*r v) I \<le> real k * C"
    by (rule mult_left_mono[OF w]) simp
  then have wr: "roth_weight m r I \<le> real k * C"
    using roth_weight_scale[OF \<open>0 < k\<close>, of m r I] by simp
  show ?thesis by (rule order_trans[OF roth_index_le_coeff[OF tc]]) (use wr in simp)
qed

lemma roth_sigma_recursion:
  "((\<eta>::real)^2)^(2^n) = \<eta>^(2^(Suc n))"
  by (simp add: power_mult mult.commute)

lemma roth_sigma_le_eta:
  fixes \<eta> :: real
  assumes "0 \<le> \<eta>" and "\<eta> \<le> 1"
  shows "\<eta>^(2^n) \<le> \<eta>"
proof -
  have "\<eta>^(2^n) \<le> \<eta>^1"
    by (rule power_decreasing) (use assms in auto)
  then show ?thesis by simp
qed

lemma roth_ratio_halving:
  fixes r :: "nat \<Rightarrow> nat" and \<sigma> :: real
  assumes ratio: "\<And>v. Suc v<m \<Longrightarrow> real (r (Suc v)) \<le> \<sigma> * real (r v)"
    and "\<sigma> \<le> 1/2"
    and "Suc v<m"
  shows "2 * r (Suc v) \<le> r v"
proof -
  have "real (r (Suc v)) \<le> \<sigma> * real (r v)"
    by (rule ratio[OF \<open>Suc v<m\<close>])
  also have "... \<le> (1/2) * real (r v)"
    by (rule mult_right_mono[OF \<open>\<sigma> \<le> 1/2\<close>]) simp
  finally show ?thesis by linarith
qed

lemma roth_final_index_arith:
  fixes t u l \<rho> \<sigma> \<eta> :: real
  assumes "0 < k" and "0 < m" and "0 \<le> \<eta>"
    and ub: "u \<le> 2 * real k * real (m-1) * \<eta>^2"
    and lb: "l \<le> real k * \<sigma>"
    and "\<rho> \<le> \<sigma>" and "\<sigma> \<le> \<eta>^2"
    and qb: "real k * t^2 / (2 * real m) \<le> u+l+real k*\<rho>"
  shows "t \<le> 2 * real m * \<eta>"
proof -
  have "real k * \<sigma> \<le> real k * \<eta>^2"
    by (simp add: mult_left_mono \<open>\<sigma> \<le> \<eta>^2\<close>)
  moreover have "real k * \<rho> \<le> real k * \<sigma>"
    by (simp add: mult_left_mono[OF \<open>\<rho> \<le> \<sigma>\<close>] \<open>\<sigma> \<le> \<eta>^2\<close>)
  moreover have "2 * real k * real (m-1) * \<eta>^2 +
      2 * real k * \<eta>^2 = 2 * real k * real m * \<eta>^2"
    using \<open>0 < m\<close> by (simp add: algebra_simps)
  ultimately have "u+l+real k*\<rho> \<le> 2 * real k * real m * \<eta>^2"
    using ub lb by linarith
  then have "real k * (t^2 / (2 * real m)) \<le> real k * (2 * real m * \<eta>^2)"
    using qb by (simp add: algebra_simps; linarith)
  then have "t^2 / (2 * real m) \<le> 2 * real m * \<eta>^2"
    by (rule mult_left_le_imp_le) (use \<open>0 < k\<close> in simp)
  with \<open>0 < m\<close> have sq: "t^2 \<le> (2 * real m * \<eta>)^2"
    by (simp add: pos_divide_le_eq power2_eq_square algebra_simps)
  show ?thesis by (rule power2_le_imp_le[OF sq]) (use \<open>0 \<le> \<eta>\<close> in auto)
qed

lemma roth_ratio_scale:
  fixes r :: "nat \<Rightarrow> nat" and \<sigma> :: real
  assumes "real (r (Suc v)) \<le> \<sigma> * real (r v)"
  shows "real (k * r (Suc v)) \<le> \<sigma> * real (k * r v)"
proof -
  have "real k * real (r (Suc v)) \<le> real k * (\<sigma> * real (r v))"
    by (rule mult_left_mono[OF assms]) simp
  then show ?thesis by (simp add: mult.commute mult.left_commute)
qed

lemma roth_height_transfer_last:
  fixes hF hP \<sigma> H r0 rv D :: real
  assumes d: "D \<le> 4*real n*r0"
    and fb: "hF \<le> real k * (hP + 4*r0)"
    and hb: "hP + 4*real (Suc n)*r0 \<le> \<sigma>*rv*H"
  shows "hF + real k*D \<le> \<sigma>*(real k*rv)*H"
proof -
  have k0: "(0::real) \<le> real k" by simp
  have f: "hF + real k*D \<le> real k * (hP + 4*r0 + D)"
    using fb by (simp add: algebra_simps)
  have h: "hP + 4*r0 + D \<le> hP + 4*real (Suc n)*r0"
    using d by (simp add: algebra_simps)
  have "real k*(hP + 4*r0 + D) \<le> real k*(hP + 4*real (Suc n)*r0)"
    by (rule mult_left_mono[OF h k0])
  moreover have "real k*(hP + 4*real (Suc n)*r0) \<le> real k*(\<sigma>*rv*H)"
    by (rule mult_left_mono[OF hb k0])
  ultimately show ?thesis using f by (simp add: algebra_simps)
qed

lemma roth_height_transfer_sigma:
  fixes hF hP \<sigma> H r0 rv :: real
  assumes "hF \<le> real k * (hP + 4*r0)"
    and "hP + 4*real (Suc n)*r0 \<le> \<sigma>*rv*H"
  shows "hF + 4*real n*real k*r0 \<le> \<sigma>*(real k*rv)*H"
proof -
  have "hF + real k*(4*real n*r0) \<le> \<sigma>*(real k*rv)*H"
    by (rule roth_height_transfer_last[OF _ assms]) simp
  then show ?thesis by (simp add: algebra_simps)
qed

section \<open>Determinant factors with their quantitative bounds\<close>

lemma roth_index_real_nonzero:
  fixes P :: "rat mpoly"
  assumes "P \<noteq> 0"
  shows "\<exists>t\<ge>0. roth_index m r a P = ereal t"
  using assms by (meson roth_index_attained roth_weight_nonneg)

lemma roth_factor_height_bounds:
  fixes U L :: "rat mpoly"
  assumes "U \<noteq> 0" and "L \<noteq> 0"
    and disj: "vars U \<inter> vars L = {}"
  shows "pheight_proj_log_height U \<le> pheight_proj_log_height (U*L) \<and>
    pheight_proj_log_height L \<le> pheight_proj_log_height (U*L)"
proof -
  have dl: "vars L \<inter> vars U = {}" using disj by auto
  have "pheight_proj_log_height L \<le> pheight_proj_log_height (U*L)"
    using pheight_proj_log_height_disjoint_factor_le[OF \<open>L \<noteq> 0\<close> \<open>U \<noteq> 0\<close> dl]
    by (simp add: mult.commute)
  with pheight_proj_log_height_disjoint_factor_le[OF assms] show ?thesis by simp
qed

theorem roth_lemma_structure:
  fixes P :: "rat mpoly"
  assumes box: "pjet_poly_in_box (Suc (Suc n)) r P"
    and "P \<noteq> 0"
    and half: "\<And>v. Suc v < Suc (Suc n) \<Longrightarrow> 2 * r (Suc v) \<le> r v"
    and "\<And>v. v < Suc (Suc n) \<Longrightarrow> 0 < r v"
  shows "\<exists>k U L.
    0 < k \<and> k \<le> Suc (r (Suc n)) \<and>
    pjet_poly_in_box (Suc n) (\<lambda>v. k*r v) U \<and>
    pjet_poly_in_box (Suc (Suc n)) (\<lambda>v. k*r v) L \<and>
    vars U \<subseteq> {..<Suc n} \<and>
    vars L \<subseteq> {Suc n} \<and>
    U \<noteq> 0 \<and> L \<noteq> 0 \<and>
    pheight_proj_log_height (U*L) \<le>
      real k * (pheight_proj_log_height P + 4 * real (r 0)) \<and>
    ereal (real k *
      (real_of_ereal (roth_index (Suc (Suc n)) r a P))^2 /
        (2 * real (Suc (Suc n)))) \<le>
      roth_index (Suc (Suc n)) r a (U*L) +
        ereal (real k *
          (real (r (Suc n)) / r n))"
proof -
  obtain k \<mu> U L where "0 < k"
    and kn: "k \<le> Suc (r (Suc n))"
    and row: "\<forall>i<k. Poly_Mapping.keys (\<mu> i) \<subseteq> {..<Suc n} \<and>
      mwr_total_order (Suc n) (\<mu> i) \<le> i"
    and ub: "pjet_poly_in_box (Suc n) (\<lambda>v. k*r v) U"
    and lb: "pjet_poly_in_box (Suc (Suc n)) (\<lambda>v. k*r v) L"
    and uv: "vars U \<subseteq> {..<Suc n}"
    and lv: "vars L \<subseteq> {Suc n}"
    and "U \<noteq> 0" and "L \<noteq> 0"
    and fac: "det (mat k k (\<lambda>(i,j).
      pjet_hasse (\<mu> i + Poly_Mapping.single (Suc n) j) P)) = U * L"
    using roth_box_tensor_det_factors_bounded[OF box \<open>P \<noteq> 0\<close>]
    unfolding roth_tensor_det_witness_def by blast
  have "pheight_proj_log_height (U*L) \<le>
    real k * (pheight_proj_log_height P + 4 * real (r 0))"
    unfolding fac[symmetric]
    by (rule roth_hasse_det_log_bound_sharp[OF box \<open>P \<noteq> 0\<close> half])
      (use kn in auto)
  moreover have "ereal (real k *
      (real_of_ereal (roth_index (Suc (Suc n)) r a P))^2 /
        (2 * real (Suc (Suc n)))) \<le>
      roth_index (Suc (Suc n)) r a (U*L) +
        ereal (real k *
          (real (r (Suc n)) / r n))"
    unfolding fac[symmetric]
    by (rule roth_tensor_det_index_quadratic_box)
      (use assms kn row in auto)
  ultimately show ?thesis using \<open>0 < k\<close> kn ub lb uv lv \<open>U \<noteq> 0\<close> \<open>L \<noteq> 0\<close>
    by (intro exI[where x=k] exI[where x=U]
      exI[where x=L]) auto
qed

section \<open>Roth's lemma for rational points\<close>

lemma roth_lemma_base:
  fixes P :: "rat mpoly" and \<eta> :: real
  assumes "P \<noteq> 0"
    and box: "pjet_poly_in_box 1 r P"
    and "0 < r 0" and "0 < \<eta>"
    and h: "pheight_proj_log_height P + 4 * real (r 0) \<le>
      \<eta> * real (r 0) * pheight_rat_log_height (a 0)"
  shows "roth_index 1 r a P \<le> ereal (2 * \<eta>)"
proof -
  have "roth_index 1 r a P \<le> ereal \<eta>"
    by (rule roth_lemma_one_variable[OF \<open>P \<noteq> 0\<close> box \<open>0 < r 0\<close> \<open>0 < \<eta>\<close>]) (use h in linarith)
  also have "\<dots> \<le> ereal (2 * \<eta>)" using \<open>0 < \<eta>\<close> by simp
  finally show ?thesis .
qed

theorem roth_lemma_aux:
  fixes P :: "rat mpoly" and \<eta> :: real
  assumes "P \<noteq> 0"
    and "pjet_poly_in_box (Suc n) r P"
    and "\<And>v. v < Suc n \<Longrightarrow> 0 < r v"
    and "0 < \<eta>" and "\<eta> \<le> 1/2"
    and ratio: "\<And>v. Suc v < Suc n \<Longrightarrow> real (r (Suc v)) \<le> \<eta>^(2^n) * real (r v)"
    and "\<And>v. v < Suc n \<Longrightarrow>
      pheight_proj_log_height P + 4*real (Suc n)*real (r 0) \<le>
        \<eta>^(2^n) * real (r v) * pheight_rat_log_height (a v)"
  shows "roth_index (Suc n) r a P \<le> ereal (2*real (Suc n)*\<eta>)"
  using assms
proof (induction n arbitrary: P r a \<eta>)
  case 0
  show ?case using 0 roth_lemma_base by simp
next
  case (Suc n)
  let ?\<sigma> = "\<eta>^(2^(Suc n))"
  let ?m = "Suc (Suc n)"
  have "0 < ?\<sigma>" using Suc by simp
  have "\<eta> \<le> 1" using Suc by linarith
  then have "?\<sigma> \<le> \<eta>"
    by (intro roth_sigma_le_eta) (use Suc in auto)
  with Suc have "?\<sigma> \<le> 1/2"
    by linarith
  then have half: "2*r (Suc v) \<le> r v" if "Suc v < ?m" for v
    using Suc.prems roth_ratio_halving that by blast
  obtain k U L where kp: "0 < k"
    and "k \<le> Suc (r (Suc n))"
    and ub: "pjet_poly_in_box (Suc n) (\<lambda>v. k*r v) U"
    and lb: "pjet_poly_in_box ?m (\<lambda>v. k*r v) L"
    and uv: "vars U \<subseteq> {..<Suc n}"
    and lv: "vars L \<subseteq> {Suc n}"
    and un: "U \<noteq> 0" and ln: "L \<noteq> 0"
    and hb: "pheight_proj_log_height (U*L) \<le>
      real k * (pheight_proj_log_height P + 4 * real (r 0))"
    and ib: "ereal (real k *
      (real_of_ereal (roth_index ?m r a P))^2 / (2 * real ?m)) \<le>
      roth_index ?m r a (U*L) + ereal (real k * (real (r (Suc n)) / r n))"
    using roth_lemma_structure[where P=P and a=a and r=r and n=n] Suc.prems half by blast
  have disj: "vars U \<inter> vars L = {}" using uv lv by auto
  have fh: "pheight_proj_log_height U \<le>
      real k * (pheight_proj_log_height P + 4*real (r 0))"
    using roth_factor_height_bounds[OF un ln disj] hb by linarith
  have lh: "pheight_proj_log_height L \<le>
      real k * (pheight_proj_log_height P + 4*real (r 0))"
    using roth_factor_height_bounds[OF un ln disj] hb by linarith
  have "0 < \<eta>^2" using Suc.prems by simp
  have "\<eta>^2 \<le> \<eta>"
    using Suc.prems \<open>\<eta> \<le> 1\<close>
    by (metis order_less_le power_one_right roth_sigma_le_eta)
  then have eta2_half: "\<eta>^2 \<le> 1/2"
    using Suc.prems by linarith
  have left_ratio: "real (k*r (Suc v)) \<le> (\<eta>^2)^(2^n) * real (k*r v)"
    if "Suc v < Suc n" for v
    using less_SucI ratio roth_ratio_scale roth_sigma_recursion Suc that
    by presburger
  have left_height:
    "pheight_proj_log_height U +
      4*real (Suc n)*real (k*r 0) \<le>
      (\<eta>^2)^(2^n) * real (k*r v) *
        pheight_rat_log_height (a v)" if "v<Suc n" for v
  proof -
    have "pheight_proj_log_height P + 4*real ?m*real (r 0) \<le>
      ?\<sigma> * real (r v) * pheight_rat_log_height (a v)"
      using Suc.prems less_SucI that by presburger
    with fh have "pheight_proj_log_height U +
      4*real (Suc n)*real k*real (r 0) \<le>
      ?\<sigma>*(real k*real (r v))*pheight_rat_log_height (a v)"
      by (rule roth_height_transfer_sigma)
    then show ?thesis by (simp add: roth_sigma_recursion algebra_simps)
  qed
  have left_rp: "0 < k*r v" if "v<Suc n" for v
    by (simp add: Suc.prems kp less_SucI that)
  have "roth_index (Suc n) (\<lambda>v. k*r v) a U \<le> ereal (2*real (Suc n)*(\<eta>^2))"
    by (rule Suc.IH[OF un ub left_rp \<open>0 < \<eta>^2\<close> eta2_half
      left_ratio left_height])
  with kp un have "roth_index (Suc n) r a U \<le> ereal (real k*(2*real (Suc n)*(\<eta>^2)))"
    by (rule roth_index_scale_bound)
  then have UI_big: "roth_index ?m r a U \<le> ereal (2*real k*real (Suc n)*(\<eta>^2))"
    using roth_index_extend_dimension[OF uv, where r=r and a=a]
    by (simp add: algebra_simps)
  have rlast: "r (Suc n) \<le> r 0"
    using half roth_halving_first by blast
  have D_bound: "real (r (Suc n)) \<le> 4*real (Suc n)*real (r 0)"
  proof -
    have d1: "(1::real) \<le> 4*real (Suc n)" by simp
    have "1*real (r 0) \<le> (4*real (Suc n))*real (r 0)"
      by (rule mult_right_mono[OF d1]) simp
    with rlast show ?thesis by linarith
  qed
  have hvlast: "pheight_proj_log_height P + 4*real ?m*real (r 0) \<le>
      ?\<sigma> * real (r (Suc n)) * pheight_rat_log_height (a (Suc n))"
    using Suc.prems by blast
  have last_height: "pheight_proj_log_height L + real (k*r (Suc n)) \<le>
      ?\<sigma> * real (k*r (Suc n)) * pheight_rat_log_height (a (Suc n))"
  proof -
    have "pheight_proj_log_height L +
      real k*real (r (Suc n)) \<le>
      ?\<sigma>*(real k*real (r (Suc n)))*
        pheight_rat_log_height (a (Suc n))"
      by (rule roth_height_transfer_last[OF D_bound lh hvlast])
    then show ?thesis by simp
  qed
  have last_deg: "Polynomial.degree (mpoly_to_poly (Suc n) L) \<le> k*r (Suc n)"
    using roth_univariate_degree_of_box_at[OF lb] by simp
  have last_rp: "0 < r (Suc n)"
    by (simp add: Suc.prems)
  have LI: "roth_index ?m r a L \<le> ereal (real k*?\<sigma>)"
  proof -
    have "roth_index ?m r a L \<le> ereal (?\<sigma>*real (k*r (Suc n))/ r (Suc n))"
      by (rule roth_univariate_index_bound_degree_at
          [where v="Suc n" and D="k*r (Suc n)" and \<eta>="?\<sigma>"])
        (use ln lv last_rp last_deg \<open>0 < ?\<sigma>\<close> last_height kp in auto)
    with last_rp show ?thesis by (simp add: algebra_simps)
  qed
  obtain t where "0 \<le> t" and teq: "roth_index ?m r a P = ereal t"
    using \<open>P \<noteq> 0\<close> roth_index_real_nonzero by blast
  obtain u where "0 \<le> u" and ueq: "roth_index ?m r a U = ereal u"
    using un by (meson roth_index_real_nonzero)
  obtain l where "0 \<le> l" and leq: "roth_index ?m r a L = ereal l"
    using ln by (meson roth_index_real_nonzero)
  have ubi: "u \<le> 2*real k*real (Suc n)*\<eta>^2"
    using UI_big ueq by (simp add: algebra_simps)
  have lbi: "l \<le> real k*?\<sigma>"
    using LI leq by simp
  have peq: "roth_index ?m r a (U*L) = ereal (u+l)"
    using roth_disjoint_index_mult[OF disj, where m="Suc (Suc n)" and r=r and a=a] ueq leq
    by simp
  have "real k*t^2/(2*real ?m) \<le>  u+l+real k*(real (r (Suc n))/ r n)"
    using ib by (simp add: teq peq)
  moreover have "real (r (Suc n))/ r n \<le> ?\<sigma>"
    using Suc.prems by (simp add: pos_divide_le_eq)
  ultimately have "t \<le> 2*real ?m*\<eta>"
    using kp ubi lbi Suc.prems
    by (intro roth_final_index_arith [where \<rho>="real (r (Suc n))/ r n"]) auto
  then show ?case using teq by simp
qed

theorem roth_lemma:
  fixes P :: "rat mpoly" and \<eta> :: real
  assumes "0 < m" "P \<noteq> 0"
    and "pjet_poly_in_box m r P"
    and rp: "\<And>v. v<m \<Longrightarrow> 0 < r v"
    and "0<\<eta>" "\<eta>\<le>1/2"
    and "\<And>v. Suc v<m \<Longrightarrow> real (r (Suc v)) \<le> \<eta>^(2^(m-1))*real (r v)"
    and "\<And>v. v<m \<Longrightarrow> pheight_proj_log_height P + 4*real m*real (r 0) \<le>
      \<eta>^(2^(m-1))*real (r v)*pheight_rat_log_height (a v)"
  shows "roth_index m r a P \<le> ereal (2*real m*\<eta>)"
proof -
  obtain n where "m=Suc n" using `0 < m` by (cases m) auto
  then show ?thesis
    using One_nat_def assms roth_lemma_aux rp by auto
qed

lemma roth_proj_log_height_cast_bound:
  fixes Q :: "int mpoly"
  shows "pheight_proj_log_height (replace_coeff of_int Q) \<le> ln (real (pheight_int_coeff_sup Q))"
proof -
  have lreal: "real (pheight_proj_height (replace_coeff of_int Q)) \<le>
    real (pheight_int_coeff_sup Q)" using pheight_proj_height_cast by simp
  have ppos: "0 < real (pheight_proj_height (replace_coeff of_int Q))"
    using pheight_proj_height_ge_one[of "replace_coeff of_int Q"] by simp
  show ?thesis unfolding pheight_proj_log_height_def
    by (rule ln_mono[OF lreal ppos])
qed

theorem roth_lemma_integer:
  fixes Q :: "int mpoly" and \<eta> :: real
  assumes "0 < m" and "Q \<noteq> 0"
    and box: "pjet_poly_in_box m r Q"
    and rp: "\<And>v. v<m \<Longrightarrow> 0<r v"
    and "0<\<eta>" and "\<eta>\<le>1/2"
    and ratio: "\<And>v. Suc v<m \<Longrightarrow> r (Suc v) \<le> \<eta>^(2^(m-1)) * r v"
    and height: "\<And>v. v<m \<Longrightarrow>
      ln (real (pheight_int_coeff_sup Q)) + 4*real m*real (r 0) \<le>
        \<eta>^(2^(m-1))*real (r v)*pheight_rat_log_height (a v)"
  shows "roth_index m r a (replace_coeff of_int Q) \<le> ereal (2*real m*\<eta>)"
proof (intro roth_lemma[OF \<open>0 < m\<close> pheight_cast_nonzero[OF \<open>Q \<noteq> 0\<close>]] \<open>0<\<eta>\<close> \<open>\<eta>\<le>1/2\<close> ratio height rp)
  show "pjet_poly_in_box m r (replace_coeff of_int Q :: rat mpoly)"
    using box by (simp add: roth_box_cast_iff)
  show "pheight_proj_log_height (replace_coeff of_int Q) + 4 * real m * r 0
      \<le> \<eta>^(2^(m-1)) * real (r v) * pheight_rat_log_height (a v)"
    if "v<m" for v
    using roth_proj_log_height_cast_bound[of Q] height[OF that] by linarith
qed

end
