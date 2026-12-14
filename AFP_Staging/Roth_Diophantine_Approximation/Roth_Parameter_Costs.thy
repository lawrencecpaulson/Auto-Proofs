theory Roth_Parameter_Costs
  imports Auxiliary_Index_Transfer
begin

lemma roth_unbounded_sequence:
  fixes S :: "'a set" and h :: "'a \<Rightarrow> real"
  assumes "\<And>B. \<exists>x\<in>S. B < h x"
  shows "\<exists>xs :: nat \<Rightarrow> 'a. (\<forall>v<m. xs v \<in> S \<and> B < h (xs v)) \<and>
    (\<forall>v. Suc v < m \<longrightarrow> K * h (xs v) < h (xs (Suc v)))"
proof (induct m)
  case 0
  obtain x where "x \<in> S" using assms[of B] by blast
  show ?case by (intro exI[of _ "\<lambda>_. x"]) simp
next
  case (Suc m)
  obtain xs :: "nat \<Rightarrow> 'a" where old: "\<forall>v<m. xs v \<in> S \<and> B < h (xs v)"
    and growth: "\<forall>v. Suc v < m \<longrightarrow> K * h (xs v) < h (xs (Suc v))"
    using Suc.hyps by blast
  obtain x where "x \<in> S" and xbig:
      "max B (K * h (xs (m-1))) < h x"
    using assms[of "max B (K * h (xs (m-1)))"] by blast
  let ?ys = "xs(m := x)"
  have "\<forall>v<Suc m. ?ys v \<in> S \<and> B < h (?ys v)"
    using old \<open>x \<in> S\<close> xbig by (auto simp: less_Suc_eq)
  moreover have "\<forall>v. Suc v < Suc m \<longrightarrow> K * h (?ys v) < h (?ys (Suc v))"
    using growth xbig by auto
  ultimately show ?case by blast
qed

definition roth_rounded_degrees :: "real \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> nat" where
  "roth_rounded_degrees T h v = nat \<lceil>T / h v\<rceil>"

lemma roth_rounded_degrees_bounds:
  assumes "0 < T" and hpos: "0 < h v"
  shows "0 < roth_rounded_degrees T h v"
    "T \<le> real (roth_rounded_degrees T h v) * h v"
    "real (roth_rounded_degrees T h v) * h v \<le> T + h v"
proof -
  let ?z = "T / h v"
  have "0 < \<lceil>?z\<rceil>" using assms by simp
  then have real_eq: "real (roth_rounded_degrees T h v) = real_of_int \<lceil>?z\<rceil>"
    by (simp add: roth_rounded_degrees_def)
  show "0 < roth_rounded_degrees T h v" using \<open>0 < \<lceil>?z\<rceil>\<close>
    by (simp add: roth_rounded_degrees_def)
  show "T \<le> real (roth_rounded_degrees T h v) * h v"
    using real_eq hpos by (metis ceiling_divide_upper)
  have "real (roth_rounded_degrees T h v) * h v \<le> (?z + 1) * h v"
    using real_eq hpos by (intro mult_right_mono) auto
  also have "... = T + h v" using hpos by (simp add: distrib_right)
  finally show "real (roth_rounded_degrees T h v) * h v \<le> T + h v" .
qed

lemma roth_rounded_degrees_ratio:
  fixes h :: "nat \<Rightarrow> real"
  assumes "0 < T" and "0 < h v" "0 < h (Suc v)"
    and "0 \<le> \<sigma>"
    and gap: "T / h (Suc v) + 1 \<le> \<sigma> * (T / h v)"
  shows "real (roth_rounded_degrees T h (Suc v)) \<le>
    \<sigma> * real (roth_rounded_degrees T h v)"
proof -
  have upper: "real (roth_rounded_degrees T h (Suc v)) \<le> T / h (Suc v) + 1"
    using \<open>0 < T\<close> \<open>0 < h (Suc v)\<close> by (simp add: roth_rounded_degrees_def)
  have lower: "T / h v \<le> real (roth_rounded_degrees T h v)"
    using roth_rounded_degrees_bounds[of T h v] \<open>0 < T\<close> \<open>0 < h v\<close>
    by (simp add: divide_le_eq)
  have "\<sigma> * (T / h v) \<le> \<sigma> * real (roth_rounded_degrees T h v)"
    by (rule mult_left_mono[OF lower \<open>0 \<le> \<sigma>\<close>])
  then show ?thesis using upper gap by linarith
qed

lemma roth_good_pair_height_le:
  fixes \<alpha> \<kappa> :: real and p q :: int
  assumes good: "(p,q) \<in> roth_good_pairs \<alpha> \<kappa>"
    and "0 \<le> \<kappa>"
  shows "real (pheight_rat_height (Rat.Fract p q)) \<le> (\<bar>\<alpha>\<bar> + 1) * q"
proof -
  have q: "0 < q" and "coprime p q"
    and near: "\<bar>\<alpha> - p / q\<bar> < 1 / q powr \<kappa>"
    using good by auto
  have qr: "1 \<le> real_of_int q" using q by simp
  have "1 powr \<kappa> \<le> q powr \<kappa>"
    by (intro powr_mono2) (use qr \<open>0 \<le> \<kappa>\<close> in auto)
  then have "1 \<le> q powr \<kappa>" by simp
  then have "1 / q powr \<kappa> \<le> 1"
    by (simp add: divide_le_eq)
  with near have "\<bar>p / q\<bar> < \<bar>\<alpha>\<bar> + 1"
    by linarith
  with q have abs_p: "\<bar>real_of_int p\<bar> < (\<bar>\<alpha>\<bar> + 1) * q"
    by (metis abs_div_pos of_int_0_less_iff pos_divide_less_eq)
  have hreal: "real (pheight_rat_height (Rat.Fract p q)) = max \<bar>real_of_int p\<bar> (real_of_int q)"
    using q \<open>coprime p q\<close> by (simp add: pheight_rat_height_Fract)
  show ?thesis using qr abs_p hreal by simp
qed

lemma roth_good_pair_near_height_abstract:
  fixes \<alpha> \<kappa> \<kappa>' :: real and p q :: int
  assumes good: "(p,q) \<in> roth_good_pairs \<alpha> \<kappa>"
    and power: "real (pheight_rat_height (Rat.Fract p q)) powr \<kappa>' < q powr \<kappa>"
  shows "\<bar>of_rat (Rat.Fract p q) - \<alpha>\<bar> \<le> exp (-\<kappa>' * pheight_rat_log_height (Rat.Fract p q))"
proof -
  let ?H = "real (pheight_rat_height (Rat.Fract p q))"
  have "0 < q" using good by simp
  have "0 < ?H" by simp
  have "0 < q powr \<kappa>" using \<open>0 < q\<close> by simp
  have Hpow: "0 < ?H powr \<kappa>'" using \<open>0 < ?H\<close> by simp
  have near: "\<bar>of_rat (Rat.Fract p q) - \<alpha>\<bar> < 1 / q powr \<kappa>"
    using good by (simp add: of_rat_rat abs_minus_commute)
  have inv: "1 / q powr \<kappa> < 1 / ?H powr \<kappa>'"
    using power Hpow \<open>0 < q powr \<kappa>\<close> by (simp add: divide_strict_left_mono)
  have "1 / ?H powr \<kappa>' =
      exp (-\<kappa>' * pheight_rat_log_height (Rat.Fract p q))"
    using \<open>0 < ?H\<close>
    by (simp add: pheight_rat_log_height_def powr_def exp_minus inverse_eq_divide)
  with near inv show ?thesis by linarith
qed

lemma roth_good_pair_near_height_threshold:
  fixes \<alpha> \<kappa> \<kappa>' :: real and p q :: int
  assumes good: "(p,q) \<in> roth_good_pairs \<alpha> \<kappa>"
    and kap: "0 < \<kappa>'" "\<kappa>' < \<kappa>"
    and threshold: "(\<bar>\<alpha>\<bar> + 1) powr \<kappa>' < q powr (\<kappa> - \<kappa>')"
  shows "\<bar>of_rat (Rat.Fract p q) - \<alpha>\<bar> \<le> exp (-\<kappa>' * pheight_rat_log_height (Rat.Fract p q))"
proof -
  let ?H = "real (pheight_rat_height (Rat.Fract p q))"
  let ?C = "\<bar>\<alpha>\<bar> + 1"
  have "0 < q" using good by simp
  then have qr: "0 < real_of_int q" by simp
  have "0 < ?C" by simp
  have "0 < ?H" by simp
  have "?H \<le> ?C * q"
    using roth_good_pair_height_le[OF good] kap by auto
  have "?H powr \<kappa>' \<le> (?C * q) powr \<kappa>'"
    by (rule powr_mono2) (use \<open>?H \<le> ?C * q\<close> kap \<open>0 < ?H\<close> in auto)
  moreover have "(?C * q) powr \<kappa>' = ?C powr \<kappa>' * q powr \<kappa>'"
    using \<open>0 < ?C\<close> qr by (simp add: powr_mult)
  moreover have "?C powr \<kappa>' * q powr \<kappa>' < q powr (\<kappa> - \<kappa>') * q powr \<kappa>'"
    using threshold qr by (intro mult_strict_right_mono) auto
  moreover have "q powr (\<kappa> - \<kappa>') * q powr \<kappa>' = q powr \<kappa>"
    using qr by (simp add: powr_add [symmetric])
  ultimately have "?H powr \<kappa>' < q powr \<kappa>"
    by linarith
  with good show ?thesis by (rule roth_good_pair_near_height_abstract)
qed

lemma roth_good_pairs_unbounded_log_height_with_q:
  fixes Q :: int
  assumes "infinite (roth_good_pairs \<alpha> \<kappa>)"
  shows "\<exists>p q. (p,q) \<in> roth_good_pairs \<alpha> \<kappa> \<and> Q \<le> q \<and> B < pheight_rat_log_height (Rat.Fract p q)"
proof -
  obtain N :: int where N: "max Q (exp B) < real_of_int N"
    using ex_less_of_int by blast
  obtain pq where good: "pq \<in> roth_good_pairs \<alpha> \<kappa>"
    and "N < snd pq"
    using infinite_roth_good_pairs_iff_unbounded_denominator[of \<alpha> \<kappa>]
      assms by blast
  obtain p q where pq: "pq = (p,q)" and "0 < q" and "coprime p q"
    using good by (cases pq) auto
  have "Q \<le> q" and qB: "exp B < real_of_int q"
    using \<open>N < snd pq\<close> pq N by auto
  have h: "pheight_rat_height (Rat.Fract p q) = nat (max \<bar>p\<bar> q)"
    using \<open>0 < q\<close> \<open>coprime p q\<close> by (simp add: pheight_rat_height_Fract)
  have "exp B < real (pheight_rat_height (Rat.Fract p q))" using h qB by simp
  then have "ln (exp B) < ln (real (pheight_rat_height (Rat.Fract p q)))"
    by (intro ln_strict_mono) simp_all
  then show ?thesis by (metis good pq \<open>Q \<le> q\<close> ln_unique pheight_rat_log_height_def)
qed

theorem roth_select_near_rationals:
  assumes inf: "infinite (roth_good_pairs \<alpha> \<kappa>)"
    and kap: "0 < \<kappa>'" "\<kappa>' < \<kappa>"
  shows "\<exists>\<beta> :: nat \<Rightarrow> rat.
    (\<forall>v<m. B < pheight_rat_log_height (\<beta> v) \<and>
      \<bar>of_rat (\<beta> v) - \<alpha>\<bar> \<le> exp (-\<kappa>' * pheight_rat_log_height (\<beta> v))) \<and>
    (\<forall>v. Suc v < m \<longrightarrow>
      K * pheight_rat_log_height (\<beta> v) < pheight_rat_log_height (\<beta> (Suc v)))"
proof -
  let ?C = "(\<bar>\<alpha>\<bar> + 1) powr \<kappa>'"
  have "0 < ?C" by simp
  moreover have "0 < \<kappa> - \<kappa>'" using kap by simp
  ultimately obtain Q :: int where "0 < Q" and threshold:
      "\<And>q::int. Q \<le> q \<Longrightarrow> ?C < q powr (\<kappa>-\<kappa>')"
    using roth_powr_threshold[of ?C "\<kappa>-\<kappa>'"] by blast
  have near: "\<bar>of_rat (Rat.Fract p q) - \<alpha>\<bar> \<le>
      exp (-\<kappa>' * pheight_rat_log_height (Rat.Fract p q))"
    if good: "(p,q) \<in> roth_good_pairs \<alpha> \<kappa>" and "Q \<le> q"
    for p q
    by (rule roth_good_pair_near_height_threshold[OF good kap
      threshold[OF \<open>Q \<le> q\<close>]])
  let ?S = "{pq \<in> roth_good_pairs \<alpha> \<kappa>. Q \<le> snd pq}"
  let ?h = "\<lambda>pq. pheight_rat_log_height (Rat.Fract (fst pq) (snd pq))"
  have unb: "\<exists>pq\<in>?S. C < ?h pq" for C
    using roth_good_pairs_unbounded_log_height_with_q[OF inf, of Q C] by force
  obtain pq :: "nat \<Rightarrow> int \<times> int" where members:
      "\<forall>v<m. pq v \<in> ?S \<and> B < ?h (pq v)" and growth:
      "\<forall>v. Suc v < m \<longrightarrow> K * ?h (pq v) < ?h (pq (Suc v))"
    using roth_unbounded_sequence[OF unb, of m B K] by blast
  let ?\<beta> = "\<lambda>v. Rat.Fract (fst (pq v)) (snd (pq v))"
  have "B < pheight_rat_log_height (?\<beta> v) \<and>
      \<bar>of_rat (?\<beta> v) - \<alpha>\<bar> \<le> exp (-\<kappa>' * pheight_rat_log_height (?\<beta> v))"
    if "v<m" for v
    using members near that by (cases "pq v") auto
  with growth show ?thesis by (intro exI[of _ ?\<beta>]) auto
qed

lemma roth_ratio_gap_from_growth:
  fixes h :: "nat \<Rightarrow> real"
  assumes "0 < T" and hpos: "0 < h v" "0 < h (Suc v)"
    and "0 < \<sigma>"
    and growth: "2 * h v \<le> \<sigma> * h (Suc v)"
    and large: "2 * h v \<le> \<sigma> * T"
  shows "T / h (Suc v) + 1 \<le> \<sigma> * (T / h v)"
proof -
  have "T / h (Suc v) \<le> (\<sigma> / 2) * (T / h v)"
    using \<open>0 < T\<close> hpos \<open>0 < \<sigma>\<close> growth by (simp add: field_simps)
  moreover have "1 \<le> (\<sigma> / 2) * (T / h v)"
    using hpos \<open>0 < \<sigma>\<close> large by (simp add: field_simps)
  ultimately have "T / h (Suc v) + 1 \<le> (\<sigma> / 2) * (T / h v) + (\<sigma> / 2) * (T / h v)"
    by linarith
  also have "... = \<sigma> * (T / h v)" by (simp add: algebra_simps)
  finally show ?thesis .
qed

lemma roth_rounded_degrees_ratios:
  fixes h :: "nat \<Rightarrow> real"
  assumes "0 < T" and "0 < \<sigma>"
    and hpos: "\<And>v. v < m \<Longrightarrow> 0 < h v"
    and growth: "\<And>v. Suc v < m \<Longrightarrow> 2 * h v \<le> \<sigma> * h (Suc v)"
    and large: "\<And>v. v < m \<Longrightarrow> 2 * h v \<le> \<sigma> * T"
    and vm: "Suc v < m"
  shows "real (roth_rounded_degrees T h (Suc v)) \<le>
      \<sigma> * real (roth_rounded_degrees T h v)"
proof -
  have "0 < h v" using hpos vm by simp
  have hn: "0 < h (Suc v)" by (rule hpos[OF vm])
  have gap: "T / h (Suc v) + 1 \<le> \<sigma> * (T / h v)"
    by (rule roth_ratio_gap_from_growth[OF \<open>0 < T\<close> \<open>0 < h v\<close> hn \<open>0 < \<sigma>\<close>
      growth[OF vm] large[of v]]) (use vm in simp)
  show "real (roth_rounded_degrees T h (Suc v)) \<le> \<sigma> * real (roth_rounded_degrees T h v)"
    using \<open>0 < \<sigma>\<close> by (intro roth_rounded_degrees_ratio[OF \<open>0 < T\<close> \<open>0 < h v\<close> hn _ gap]) auto
qed

lemma roth_choose_large_T:
  fixes h :: "nat \<Rightarrow> real"
  assumes "0 < \<sigma>"
  shows "\<exists>T::real. 0 < T \<and> (\<forall>v<m. 2 * h v \<le> \<sigma> * T)"
proof -
  let ?M = "Max (insert 0 (h ` {..<m}))"
  have "0 \<le> ?M" by (rule Max_ge) simp_all
  have hle: "h v \<le> ?M" if "v < m" for v
    by (rule Max_ge) (use that in auto)
  let ?T = "2 * ?M / \<sigma> + 1"
  have "0 < ?T" using \<open>0 \<le> ?M\<close> assms
    by (smt (verit, del_insts) divide_nonneg_nonneg)
  moreover have "2 * h v \<le> \<sigma> * ?T" if "v < m" for v
    using hle[OF that] assms by (simp add: distrib_left)
  ultimately show ?thesis by blast
qed

lemma roth_choose_large_T_above:
  fixes h :: "nat \<Rightarrow> real"
  assumes "0 < \<sigma>"
  shows "\<exists>T::real. A < T \<and> 0 < T \<and> (\<forall>v<m. 2 * h v \<le> \<sigma> * T)"
proof -
  obtain T0 :: real where "0 < T0" and bound0:
      "\<forall>v<m. 2 * h v \<le> \<sigma> * T0"
    using roth_choose_large_T[where h=h and m=m, OF assms] by blast
  let ?T = "T0 + max A 0 + 1"
  have "0 < ?T" and "A < ?T"
    using \<open>0 < T0\<close> by auto
  have "2 * h v \<le> \<sigma> * ?T" if "v < m" for v
    using assms bound0 that by (smt (verit) mult_left_mono)
  with \<open>0 < ?T\<close> \<open>A < ?T\<close> show ?thesis by blast
qed

lemma roth_degree_uniform:
  fixes h :: "nat \<Rightarrow> real"
  assumes "0 < T" and "0 < B" and "0 \<le> \<xi>"
    and hbound: "B \<le> h v" "h v \<le> \<xi> * T"
  shows "T \<le> real (roth_rounded_degrees T h v) * h v"
    "real (roth_rounded_degrees T h v) * h v \<le> (1+\<xi>)*T"
    "real (roth_rounded_degrees T h v) \<le> (1+\<xi>)*T/B"
proof -
  have "0 < h v" using hbound \<open>0 < B\<close> by linarith
  then show "T \<le> real (roth_rounded_degrees T h v) * h v"
    using roth_rounded_degrees_bounds[of T h v] \<open>0 < T\<close> by simp
  have "real (roth_rounded_degrees T h v) * h v \<le> T + h v"
    using roth_rounded_degrees_bounds[of T h v] \<open>0 < T\<close> \<open>0 < h v\<close> by simp
  with hbound show w: "real (roth_rounded_degrees T h v) * h v \<le> (1+\<xi>)*T"
    by (simp add: algebra_simps)
  have "real (roth_rounded_degrees T h v) * B \<le>
      real (roth_rounded_degrees T h v) * h v"
    using hbound by (intro mult_left_mono) auto
  with w \<open>0 < B\<close> show "real (roth_rounded_degrees T h v) \<le> (1+\<xi>)*T/B"
    by (simp add: le_divide_eq)
qed

lemma roth_degree_sum:
  fixes h :: "nat \<Rightarrow> real"
  assumes "0 < T" and "0 < B" and "0 \<le> \<xi>"
    and hbound: "\<And>v. v < m \<Longrightarrow> B \<le> h v \<and> h v \<le> \<xi> * T"
  shows "real (\<Sum>v<m. roth_rounded_degrees T h v) \<le> m * ((1+\<xi>)*T/B)"
proof -
  have each: "real (roth_rounded_degrees T h v) \<le> (1+\<xi>)*T/B"
    if "v < m" for v
    using roth_degree_uniform[of T B \<xi> h v] \<open>0 < T\<close> \<open>0 < B\<close> \<open>0 \<le> \<xi>\<close>
      hbound[OF that] by auto
  show ?thesis
    using sum_bounded_above[of "{..<m}" "\<lambda>v. real (roth_rounded_degrees T h v)" "(1+\<xi>)*T/B"]
    by (simp add: each)
qed

theorem roth_choose_degrees_above:
  fixes h :: "nat \<Rightarrow> real"
  assumes "0 < \<sigma>" and \<xi>: "0 < \<xi>" and Bpos: "0 < B"
    and hlow: "\<And>v. v < m \<Longrightarrow> B \<le> h v"
    and growth: "\<And>v. Suc v < m \<Longrightarrow> 2 * h v \<le> \<sigma> * h (Suc v)"
  shows "\<exists>T r. A < (T::real) \<and> 0 < T \<and>
    (\<forall>v<m. 0 < r v \<and> B \<le> h v \<and> h v \<le> \<xi> * T \<and>
      T \<le> real (r v) * h v \<and>
      real (r v) * h v \<le> (1+\<xi>)*T) \<and>
    (\<forall>v. Suc v < m \<longrightarrow> real (r (Suc v)) \<le> \<sigma> * real (r v)) \<and>
    real (\<Sum>v<m. r v) \<le> real m * ((1+\<xi>)*T/B)"
proof -
  let ?M = "Max (insert 0 (h ` {..<m}))"
  have hle: "h v \<le> ?M" if "v < m" for v
    by (rule Max_ge) (use that in auto)
  obtain T :: real where "A < T" and "?M / \<xi> < T" and Tpos: "0 < T"
    and large: "\<And>v. v < m \<Longrightarrow> 2 * h v \<le> \<sigma> * T"
    using roth_choose_large_T_above[where h=h and m=m and A="max A (?M/\<xi>)", OF \<open>0 < \<sigma>\<close>]
    by auto
  have "?M < \<xi> * T"
    using \<xi> \<open>?M / \<xi> < T\<close> by (metis mult.commute pos_divide_less_eq)
  then have hsmall: "h v \<le> \<xi> * T" if "v < m" for v
    using hle[OF that] by linarith
  let ?r = "roth_rounded_degrees T h"
  have hpos: "0 < h v" if "v < m" for v
    using hlow[OF that] Bpos by linarith
  have "\<forall>v<m. 0 < ?r v \<and> B \<le> h v \<and> h v \<le> \<xi> * T \<and>
      T \<le> ?r v * h v \<and> ?r v * h v \<le> (1+\<xi>)*T"
  proof (intro allI impI conjI)
    fix v
    assume vm: "v < m"
    then show "0 < ?r v" using roth_rounded_degrees_bounds[of T h v] Tpos hpos by metis
    show "T \<le> ?r v * h v"
      using roth_rounded_degrees_bounds[of T h v] Tpos hpos vm by metis
    show "?r v * h v \<le> (1+\<xi>)*T"
      using roth_degree_uniform[of T B \<xi> h v] Tpos Bpos \<xi> hlow[OF vm]
        hsmall[OF vm] by simp
  qed (use hlow hsmall in auto)
  moreover have "\<forall>v. Suc v < m \<longrightarrow> ?r (Suc v) \<le> \<sigma> * ?r v"
    using roth_rounded_degrees_ratios[where T=T and \<sigma>=\<sigma> and h=h and m=m]
      Tpos \<open>0 < \<sigma>\<close> hpos growth large by blast
  moreover have "real (\<Sum>v<m. ?r v) \<le> real m * ((1+\<xi>)*T/B)"
    using hlow hsmall \<xi> by (intro roth_degree_sum[OF Tpos Bpos _]) auto
  ultimately show ?thesis using \<open>A < T\<close> Tpos by blast
qed

text \<open>A selected parameter family combines approximation quality,
balanced degrees, separation of successive degrees, and a total degree
budget.\<close>

definition roth_selected_parameters ::
  "real \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> real \<Rightarrow> real \<Rightarrow>
    real \<Rightarrow> (nat \<Rightarrow> rat) \<Rightarrow> (nat \<Rightarrow> nat) \<Rightarrow> bool"
  where
  "roth_selected_parameters \<alpha> \<kappa>' m B \<xi> \<sigma> T \<beta> r \<equiv>
    (\<forall>v<m. 0 < r v \<and>
      B \<le> pheight_rat_log_height (\<beta> v) \<and>
      pheight_rat_log_height (\<beta> v) \<le> \<xi> * T \<and>
      T \<le> real (r v) * pheight_rat_log_height (\<beta> v) \<and>
      real (r v) * pheight_rat_log_height (\<beta> v) \<le> (1 + \<xi>) * T \<and>
      \<bar>of_rat (\<beta> v) - \<alpha>\<bar> \<le>
        exp (- \<kappa>' * pheight_rat_log_height (\<beta> v))) \<and>
    (\<forall>v. Suc v < m \<longrightarrow> real (r (Suc v)) \<le> \<sigma> * real (r v)) \<and>
    real (\<Sum>v<m. r v) \<le> real m * ((1 + \<xi>) * T / B)"

theorem roth_select_parameters:
  assumes inf: "infinite (roth_good_pairs \<alpha> \<kappa>)"
    and kap: "0 < \<kappa>'" "\<kappa>' < \<kappa>"
    and sig: "0 < \<sigma>" and "0 < \<xi>" and "0 < B"
  shows "\<exists>\<beta> :: nat \<Rightarrow> rat. \<exists>T r.
    A < (T::real) \<and> 0 < T \<and> roth_selected_parameters \<alpha> \<kappa>' m B \<xi> \<sigma> T \<beta> r"
proof -
  obtain \<beta> :: "nat \<Rightarrow> rat" where \<beta>:
      "\<forall>v<m. B < pheight_rat_log_height (\<beta> v) \<and>
        \<bar>of_rat (\<beta> v) - \<alpha>\<bar> \<le>
          exp (-\<kappa>' * pheight_rat_log_height (\<beta> v))" and growth:
      "\<forall>v. Suc v < m \<longrightarrow>
        (2/\<sigma>) * pheight_rat_log_height (\<beta> v) <
          pheight_rat_log_height (\<beta> (Suc v))"
    using roth_select_near_rationals[where \<alpha>=\<alpha> and \<kappa>=\<kappa> and
      \<kappa>'=\<kappa>' and m=m and B=B and K="2/\<sigma>", OF inf kap]
    by blast
  let ?h = "\<lambda>v. pheight_rat_log_height (\<beta> v)"
  have hlow: "B \<le> ?h v" if "v < m" for v
    using \<beta> that by auto
  have growth': "2 * ?h v \<le> \<sigma> * ?h (Suc v)" if "Suc v < m" for v
  proof -
    have gap: "(2/\<sigma>) * ?h v < ?h (Suc v)"
      using growth that by blast
    have "((2/\<sigma>) * ?h v) * \<sigma> < ?h (Suc v) * \<sigma>"
      by (rule mult_strict_right_mono[OF gap sig])
    then show ?thesis using sig by (simp add: algebra_simps)
  qed
  obtain T :: real and r :: "nat \<Rightarrow> nat" where "A < T"
    and "0 < T" and rbounds:
      "\<forall>v<m. 0 < r v \<and> B \<le> ?h v \<and> ?h v \<le> \<xi> * T \<and>
        T \<le> real (r v) * ?h v \<and> real (r v) * ?h v \<le> (1+\<xi>)*T"
    and ratio: "\<forall>v. Suc v < m \<longrightarrow> real (r (Suc v)) \<le> \<sigma> * real (r v)"
    and sumb: "real (\<Sum>v<m. r v) \<le> real m * ((1+\<xi>)*T/B)"
    using roth_choose_degrees_above[where h="\<lambda>v. pheight_rat_log_height (\<beta> v)" and m=m and \<sigma>=\<sigma> and
      \<xi>=\<xi> and B=B and A=A, OF sig \<open>0 < \<xi>\<close> \<open>0 < B\<close> hlow growth'] by blast
  show ?thesis using \<open>A < T\<close> \<open>0 < T\<close> rbounds \<beta> ratio sumb
    unfolding roth_selected_parameters_def by blast
qed

lemma roth_epsilon_choice:
  fixes \<kappa> :: real
  assumes "2 < \<kappa>"
  defines "\<epsilon> \<equiv> (\<kappa> - 2) / (6*\<kappa>)"
    and "\<xi> \<equiv> (\<kappa> - 2) / 8"
  shows "0 < \<epsilon>" "\<epsilon> < 1" "0 < \<xi>"
    "\<kappa> * ((1-\<epsilon>)/2 - \<epsilon>) = 1 + 2*\<xi>"
  using assms by (auto simp: field_simps)

lemma roth_choose_m:
  fixes \<epsilon> :: real and d :: nat
  assumes "0 < \<epsilon>"
  shows "\<exists>m::nat. 0 < m \<and> 2 * real d < real m * \<epsilon>\<^sup>2"
proof -
  have sq: "0 < \<epsilon>\<^sup>2" using assms by simp
  obtain m :: nat where m: "2 * real d / \<epsilon>\<^sup>2 + 1 < real m"
    using reals_Archimedean2 by blast
  have "0 \<le> 2 * real d / \<epsilon>\<^sup>2" using sq by simp
  with m have "0 < real m" by linarith
  then have "0 < m" by simp
  have "2 * real d / \<epsilon>\<^sup>2 < real m" using m by linarith
  then have "(2 * real d / \<epsilon>\<^sup>2) * \<epsilon>\<^sup>2 < real m * \<epsilon>\<^sup>2"
    by (rule mult_strict_right_mono[OF _ sq])
  with sq have "2 * real d < real m * \<epsilon>\<^sup>2"
    by simp
  with \<open>0 < m\<close> show ?thesis by blast
qed

lemma roth_numeric_gap:
  fixes T B \<xi> C \<kappa> \<epsilon> :: real and m S :: nat
  assumes "0 < m" and "0 < T" and "0 \<le> C"
    and Sbound: "real S \<le> real m * ((1+\<xi>)*T/B)"
    and Bbound: "(1+\<xi>)*C/B \<le> \<xi>/2"
    and Tbound: "ln 2 < real m * T * \<xi>/2"
    and eq: "\<kappa> * ((1-\<epsilon>)/2 - \<epsilon>) = 1 + 2*\<xi>"
  shows "ln 2 + real S*C + real m*(1+\<xi>)*T < \<kappa>*T*(real m*(1-\<epsilon>)/2 - \<epsilon>*real m)"
proof -
  have "real S*C \<le> real m * ((1+\<xi>)*T/B) * C"
    by (rule mult_right_mono[OF Sbound \<open>0 \<le> C\<close>])
  also have "... = real m*T*((1+\<xi>)*C/B)"
    by (simp add: algebra_simps)
  also have "... \<le> real m*T*(\<xi>/2)"
    by (rule mult_left_mono[OF Bbound]) (use \<open>0 < T\<close> in simp)
  finally have "real S*C \<le> real m*T*(\<xi>/2)" .
  with Tbound have "ln 2 + real S*C + real m*(1+\<xi>)*T < real m*T*(1+2*\<xi>)"
    by (simp add: algebra_simps)
  also have "... = real m*T*(\<kappa>*((1-\<epsilon>)/2 - \<epsilon>))"
    using eq by simp
  also have "... = \<kappa>*T*(real m*(1-\<epsilon>)/2 - \<epsilon>*real m)"
    by (simp add: algebra_simps)
  finally show ?thesis .
qed

lemma roth_numeric_height:
  fixes T B \<xi> C \<sigma> :: real and m S r0 :: nat
  assumes "0 \<le> C"
    and Sbound: "real S \<le> real m * ((1+\<xi>)*T/B)"
    and rbound: "real r0 \<le> (1+\<xi>)*T/B"
    and Bbound: "real m * ((1+\<xi>)*T/B)*(C+4) \<le> \<sigma>*T/2"
    and Tbound: "ln 2 \<le> \<sigma>*T/2"
  shows "ln 2 + real S*C + 4*real m*real r0 \<le> \<sigma>*T"
proof -
  define D where "D = (1+\<xi>)*T/B"
  have Sbound': "real S \<le> real m * D" using Sbound by (simp add: D_def)
  have "real r0 \<le> D" using rbound by (simp add: D_def)
  have Bbound': "real m * D*(C+4) \<le> \<sigma>*T/2"
    using Bbound by (simp add: D_def)
  have "real S*C \<le> real m*D*C"
    by (rule mult_right_mono[OF Sbound' \<open>0 \<le> C\<close>])
  moreover have "4*real m*real r0 \<le> 4*real m*D"
    using \<open>real r0 \<le> D\<close> by (intro mult_left_mono) auto
  ultimately have costpre: "ln 2 + real S*C + 4*real m*real r0 \<le> ln 2 + real m*D*C + 4*real m*D"
    by linarith
  show ?thesis using costpre Bbound' Tbound by (simp add: algebra_simps)
qed

lemma roth_height_budget:
  fixes T B \<xi> C \<sigma> :: real and m :: nat
  assumes "0 < T"
    and budget: "real m*(1+\<xi>)*(C+4)/B \<le> \<sigma>/2"
  shows "real m*((1+\<xi>)*T/B)*(C+4) \<le> \<sigma>*T/2"
proof -
  have "(real m*(1+\<xi>)*(C+4)/B)*T \<le> (\<sigma>/2)*T"
    by (rule mult_right_mono[OF budget]) (use \<open>0 < T\<close> in simp)
  then show ?thesis by (simp add: algebra_simps)
qed

lemma roth_choose_budget_denominator:
  fixes a e :: real
  assumes "0 \<le> a" and "0 < e"
  shows "\<exists>B::real. 0 < B \<and> a/B < e"
proof -
  let ?B = "a/e + 1"
  have "0 \<le> a/e"
    using assms by (intro divide_nonneg_pos) auto
  have "e * ?B = a + e"
    using \<open>0 < e\<close> by (simp add: distrib_left)
  with \<open>0 < e\<close> have "a < e*?B" by linarith
  then have "a/?B < e"
    using \<open>0 \<le> a/e\<close> by (simp add: divide_less_eq mult.commute)
  with \<open>0 \<le> a/e\<close> show ?thesis by (smt (verit, best))
qed

lemma roth_budget_mono:
  fixes a b B :: real
  assumes "0 \<le> a" and "0 < b" and "b \<le> B"
  shows "a/B \<le> a/b"
proof -
  have "a*b \<le> a*B" by (rule mult_left_mono[OF \<open>b \<le> B\<close> \<open>0 \<le> a\<close>])
  then show ?thesis using \<open>0 < b\<close> \<open>b \<le> B\<close> by (simp add: divide_le_eq le_divide_eq)
qed

lemma roth_choose_two_budgets:
  fixes a c e g :: real
  assumes "0 \<le> a" and "0 \<le> c"
    and "0 < e" and "0 < g"
  shows "\<exists>B::real. 0 < B \<and> a/B \<le> e \<and> c/B \<le> g"
proof -
  obtain B1 :: real where "0 < B1" "a/B1 < e"
    using roth_choose_budget_denominator[OF \<open>0 \<le> a\<close> \<open>0 < e\<close>] by blast
  obtain B2 :: real where "0 < B2" "c/B2 < g"
    using roth_choose_budget_denominator[OF \<open>0 \<le> c\<close> \<open>0 < g\<close>] by blast
  let ?B = "max B1 B2"
  have "0 < ?B" using \<open>0 < B1\<close> by simp
  moreover have "a/?B \<le> a/B1" using roth_budget_mono[OF \<open>0 \<le> a\<close> \<open>0 < B1\<close>] by simp
  moreover have "c/?B \<le> c/B2" using roth_budget_mono[OF \<open>0 \<le> c\<close> \<open>0 < B2\<close>] by simp
  ultimately show ?thesis using \<open>a/B1 < e\<close> \<open>c/B2 < g\<close> by (intro exI[of _ ?B]) auto
qed

lemma roth_choose_linear_budgets:
  fixes a c :: real
  assumes "0 < a" and "0 < c"
  shows "\<exists>A::real. 0 < A \<and> (\<forall>T>A. ln 2 < a*T \<and> ln 2 \<le> c*T)"
proof -
  let ?A = "max (ln 2 / a) (ln 2 / c) + 1"
  have "0 < ln (2::real)" by simp
  then have "0 \<le> ln 2 / a" using \<open>0 < a\<close> by simp
  then have "0 < ?A" by simp
  moreover have "ln 2 < a*T \<and> ln 2 \<le> c*T" if "?A < T" for T
  proof -
    have aa: "ln 2 / a < T" using that by linarith
    have cc: "ln 2 / c < T" using that by linarith
    have "(ln 2 / a)*a < T*a"
      by (rule mult_strict_right_mono[OF aa \<open>0 < a\<close>])
    moreover have "(ln 2 / c)*c < T*c"
      by (rule mult_strict_right_mono[OF cc \<open>0 < c\<close>])
    ultimately show ?thesis using assms by (simp add: mult.commute)
  qed
  ultimately show ?thesis by blast
qed

lemma roth_auxiliary_bound_log:
  fixes b :: int and S :: nat
  assumes "1 \<le> b"
  shows "ln (real (nat (2 * (4*b)^S))) = ln 2 + real S * ln (4 * real_of_int b)"
  using assms by (simp add: ln_mult ln_realpow algebra_simps)

lemma roth_degree_from_weighted:
  fixes T B \<xi> h :: real and r :: nat
  assumes "0 < B" and "B \<le> h"
    and weighted: "real r * h \<le> (1+\<xi>)*T"
  shows "real r \<le> (1+\<xi>)*T/B"
proof -
  have "real r * B \<le> real r * h"
    by (rule mult_left_mono[OF \<open>B \<le> h\<close>]) simp
  then show ?thesis using weighted \<open>0 < B\<close> by (simp add: le_divide_eq)
qed

lemma roth_choose_parameter_budget:
  fixes \<xi> \<sigma> C D :: real and m :: nat
  assumes \<xi>: "0 < \<xi>" and "0 < \<sigma>"
    and "0 \<le> C" and "0 \<le> D"
  shows "\<exists>B::real. 0 < B \<and> (1+\<xi>)*(C+D)/B \<le> \<xi>/2 \<and> real m*(1+\<xi>)*(C+4)/B \<le> \<sigma>/2"
proof -
  have a: "0 \<le> (1+\<xi>)*(C+D)" using \<xi> \<open>0 \<le> C\<close> \<open>0 \<le> D\<close> by simp
  have c: "0 \<le> real m*(1+\<xi>)*(C+4)" using \<xi> \<open>0 \<le> C\<close> by simp
  show ?thesis
    using roth_choose_two_budgets[OF a c, of "\<xi>/2" "\<sigma>/2"] \<xi> \<open>0 < \<sigma>\<close> by simp
qed

end
