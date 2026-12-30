section \<open>Weak compactness and Mahloness\<close>

theory Weak_Compactness_Mahlo
  imports Cardinal_Trees Clubs_and_Stationary_Sets
begin

definition regressive_injection where
  "regressive_injection S f \<longleftrightarrow> inj_on f S \<and> (\<forall>x\<in>S. f x \<in> elts x)"

lemma regressive_injection_subset:
  "regressive_injection S f \<Longrightarrow> A \<subseteq> S \<Longrightarrow> regressive_injection A f"
  unfolding regressive_injection_def by (blast intro: inj_on_subset)

text \<open>A level of the restriction tree records the regressive injections on
  an initial segment. The value outside the specified set is fixed to zero.\<close>

theorem weakly_compact_regressive_injection:
  assumes "weakly_compact_cardinal \<kappa>" "S \<subseteq> elts \<kappa>"
    and local_inj: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> \<exists>f. regressive_injection (S \<inter> elts i) f"
  shows "\<exists>f. regressive_injection S f"
proof -
  interpret inaccessible_cardinal \<kappa>
    by unfold_locales (use assms(1) in \<open>simp add: weakly_compact_cardinal_def\<close>)
  have "tree_property \<kappa>" using assms(1) by (simp add: weakly_compact_cardinal_def)
  let ?code = "\<lambda>i f. VLambda i (\<lambda>x. if x \<in> S then f x else 0)"
  let ?T = "\<lambda>i. ?code i ` {f. regressive_injection (S \<inter> elts i) f}"
  have "cardinal_tree \<kappa> ?T ancestor_restriction"
  proof (rule restriction_tree[OF ordinal])
    show "?T i \<noteq> {}" if "i \<in> elts \<kappa>" for i using local_inj[OF that] by blast
  next
    fix i assume "i \<in> elts \<kappa>"
    have "?T i \<subseteq> elts (VPi i (\<lambda>_. succ i))"
    proof (clarsimp, rule VPi_I)
      fix f x assume "regressive_injection (S \<inter> elts i) f" "x \<in> elts i"
      then show "(if x \<in> S then f x else 0) \<in> elts (succ i)"
        using below_ordinal[OF \<open>i \<in> elts \<kappa>\<close>]
        by (cases "x \<in> S") (use zero_in_succ[of i] in \<open>auto simp: regressive_injection_def intro: Ord_trans\<close>)
    qed
    moreover have "succ i \<in> elts \<kappa>" using limit \<open>i \<in> elts \<kappa>\<close> by (simp add: succ_in_Limit_iff)
    ultimately show "?T i \<prec> elts \<kappa>"
      by (blast intro: lesspoll_trans1 subset_imp_lepoll inaccessible_function_space[OF inaccessible \<open>i \<in> elts \<kappa>\<close>])
  next
    fix i j t assume "j \<in> elts \<kappa>" "i \<in> elts j" "t \<in> ?T j"
    then obtain f where f: "regressive_injection (S \<inter> elts j) f" "t = ?code j f" by blast
    have "elts i \<subseteq> elts j" using below_ordinal[OF \<open>j \<in> elts \<kappa>\<close>] \<open>i \<in> elts j\<close> by (blast intro: Ord_trans)
    then have "regressive_injection (S \<inter> elts i) f" using f(1) by (blast intro: regressive_injection_subset)
    moreover have "VLambda i (app t) = ?code i f"
      unfolding f(2) using \<open>elts i \<subseteq> elts j\<close> by (intro VLambda_cong_on) auto
    ultimately show "VLambda i (app t) \<in> ?T i" by blast
  qed
  then obtain f where branch: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> \<exists>t\<in>?T i. \<forall>x\<in>elts i. f x = app t x"
    by (rule tree_property_restrictions[OF _ \<open>tree_property \<kappa>\<close> limit]) blast
  have initial: "regressive_injection (S \<inter> elts i) f" if "i \<in> elts \<kappa>" for i
  proof -
    obtain g where "regressive_injection (S \<inter> elts i) g"
      "\<forall>x\<in>elts i. f x = app (?code i g) x" using branch[OF \<open>i \<in> elts \<kappa>\<close>] by blast
    then show ?thesis unfolding regressive_injection_def inj_on_def by auto
  qed
  have "f x = f y \<longrightarrow> x = y" if "x \<in> S" "y \<in> S" for x y
  proof -
    obtain i where "i \<in> elts \<kappa>" "x \<in> elts i" "y \<in> elts i"
      using two_below_limit[OF limit, of x y] \<open>x \<in> S\<close> \<open>y \<in> S\<close> \<open>S \<subseteq> elts \<kappa>\<close> by blast
    with initial[OF \<open>i \<in> elts \<kappa>\<close>] that show ?thesis unfolding regressive_injection_def inj_on_def by blast
  qed
  moreover have "f x \<in> elts x" if "x \<in> S" for x
  proof -
    have "succ x \<in> elts \<kappa>" using that \<open>S \<subseteq> elts \<kappa>\<close> succ_in_Limit_iff[OF limit] by blast
    with initial[of "succ x"] that show ?thesis by (auto simp: regressive_injection_def)
  qed
  ultimately show ?thesis unfolding regressive_injection_def inj_on_def by blast
qed

subsection \<open>Regressive injections below a club of singular cardinals\<close>

text \<open>On ordinals closed under a pairing function, a regressive tag
  distinguishes the pieces of a partition. Pairing the tag with the injection
  on its fibre gives a regressive injection on the union.\<close>

locale ordinal_pairing =
  fixes \<kappa> :: V and p :: "V \<times> V \<Rightarrow> V"
  assumes ordinal: "Ord \<kappa>" and pair_inj: "inj_on p (elts \<kappa> \<times> elts \<kappa>)"
begin

lemma combine_regressive_injections:
  assumes "S \<subseteq> elts \<kappa>"
    and closed: "\<And>x u v. x \<in> S \<Longrightarrow> u \<in> elts x \<Longrightarrow> v \<in> elts x \<Longrightarrow> p (u,v) \<in> elts x"
    and tag: "\<And>x. x \<in> S \<Longrightarrow> t x \<in> elts x"
    and fibres: "\<And>x. x \<in> S \<Longrightarrow> \<exists>f. regressive_injection {y\<in>S. t y = t x} f"
  shows "\<exists>f. regressive_injection S f"
proof -
  have "\<forall>i\<in>t ` S. \<exists>f. regressive_injection {y\<in>S. t y = i} f" using fibres by blast
  from bchoice[OF this] obtain h where "\<forall>i\<in>t ` S. regressive_injection {y\<in>S. t y = i} (h i)" ..
  note h = this[rule_format]
  let ?f = "\<lambda>x. p (t x, h (t x) x)"
  have regresses: "h (t x) x \<in> elts x" if "x \<in> S" for x
    using h[OF imageI[OF that, of t]] that unfolding regressive_injection_def by blast
  have pair: "(t x, h (t x) x) \<in> elts \<kappa> \<times> elts \<kappa>" if "x \<in> S" for x
    using tag[OF that] regresses[OF that] that \<open>S \<subseteq> elts \<kappa>\<close> ordinal by (blast intro: Ord_trans)
  have "inj_on ?f S"
  proof (rule inj_onI)
    fix x y assume "x \<in> S" "y \<in> S" "?f x = ?f y"
    from inj_onD[OF pair_inj \<open>?f x = ?f y\<close> pair[OF \<open>x \<in> S\<close>] pair[OF \<open>y \<in> S\<close>]]
    have "(t x, h (t x) x) = (t y, h (t y) y)" .
    with h[OF imageI[OF \<open>x \<in> S\<close>, of t]] \<open>x \<in> S\<close> \<open>y \<in> S\<close> show "x = y"
      unfolding regressive_injection_def inj_on_def by auto
  qed
  then show ?thesis using closed tag regresses unfolding regressive_injection_def by (intro exI[of _ ?f]) blast
qed

context
  fixes C
  assumes club: "club_in \<kappa> C"
    and singular: "\<And>x. x \<in> C \<Longrightarrow> InfCard x \<and> \<not> regular_cardinal x"
    and closed: "\<And>x u v. x \<in> C \<Longrightarrow> u \<in> elts x \<Longrightarrow> v \<in> elts x \<Longrightarrow> p (u,v) \<in> elts x"
begin

private lemma club_member_limit: "x \<in> C \<Longrightarrow> Limit x"
  using singular InfCard_is_Limit by blast

text \<open>At a singular member of the club, take a cofinal sequence indexed by
  an ordinal below it. Tag the initial segment through the index ordinal
  with zero. Each later point is tagged by the successor of an index whose
  sequence value bounds it. Every fibre is bounded and the tag is regressive.\<close>

private lemma singular_limit_injection:
  assumes "a \<in> C"
    and smaller: "\<And>b A. b \<in> elts a \<Longrightarrow> A \<subseteq> C \<inter> elts (succ b) \<Longrightarrow> \<exists>f. regressive_injection A f"
  shows "\<exists>f. regressive_injection (C \<inter> elts a) f"
proof -
  let ?S = "C \<inter> elts a"
  have "Ord a" using club_member_limit[OF assms(1)] by (rule Limit_is_Ord)
  from singular[OF assms(1)] obtain d g where "d \<in> elts a" and maps: "g ` elts d \<subseteq> elts a"
    and cofinal: "\<And>b. b \<in> elts a \<Longrightarrow> \<not> g ` elts d \<subseteq> elts b"
    unfolding InfCard_def by (metis short_unbounded_sequence)
  have "\<exists>i\<in>elts d. x \<in> elts (succ (g i))" if "x \<in> elts a" for x
    using cofinal[OF that] maps Ord_linear_elts[OF \<open>Ord a\<close> that] by auto
  then have "\<forall>x\<in>elts a. \<exists>i. i \<in> elts d \<and> x \<in> elts (succ (g i))" by blast
  from bchoice[OF this] obtain w where "\<forall>x\<in>elts a. w x \<in> elts d \<and> x \<in> elts (succ (g (w x)))" ..
  note index = this[rule_format]
  let ?tag = "\<lambda>x. if x \<in> elts (succ d) then 0 else succ (w x)"
  show ?thesis
  proof (rule combine_regressive_injections[where t="?tag"])
    show "?S \<subseteq> elts \<kappa>" using club unfolding club_in_def by blast
    show "p (u,v) \<in> elts x" if "x \<in> ?S" "u \<in> elts x" "v \<in> elts x" for x u v using that by (blast intro: closed)
  next
    fix x assume "x \<in> ?S"
    then have "Limit x" "x \<in> elts a" using club_member_limit by auto
    have "w x \<in> elts x" if "x \<notin> elts (succ d)"
    proof -
      have "d \<in> elts x" using that Ord_linear_elts[OF \<open>Ord a\<close> \<open>d \<in> elts a\<close> \<open>x \<in> elts a\<close>] by auto
      then show ?thesis using index[OF \<open>x \<in> elts a\<close>] \<open>Limit x\<close> by (blast intro: Ord_trans Limit_is_Ord)
    qed
    then show "?tag x \<in> elts x" using \<open>Limit x\<close> unfolding Limit_def by auto
  next
    fix x assume "x \<in> ?S"
    let ?A = "{y \<in> ?S. ?tag y = ?tag x}"
    show "\<exists>f. regressive_injection ?A f"
    proof (cases "x \<in> elts (succ d)")
      case True
      then have "?A \<subseteq> C \<inter> elts (succ d)" by (auto split: if_splits)
      then show ?thesis by (rule smaller[OF \<open>d \<in> elts a\<close>])
    next
      case False
      have "g (w x) \<in> elts a" using \<open>x \<in> ?S\<close> index maps by blast
      moreover have "?A \<subseteq> C \<inter> elts (succ (g (w x)))"
        using False index by (auto split: if_splits) metis
      ultimately show ?thesis by (rule smaller)
    qed
  qed
qed

lemma singular_club_initial_injections:
  assumes "a \<in> elts \<kappa>"
  shows "\<exists>f. regressive_injection (C \<inter> elts (succ a)) f"
  using \<open>a \<in> elts \<kappa>\<close>
proof (induction a rule: eps_induct)
  case (step a)
  have "Ord a" by (rule Ord_in_Ord[OF ordinal step.prems])
  let ?S = "C \<inter> elts a"
  have smaller: "\<exists>f. regressive_injection A f" if "b \<in> elts a" "A \<subseteq> C \<inter> elts (succ b)" for A b
    using step.IH[OF that(1) Ord_trans[OF that(1) step.prems ordinal]] that(2)
    by (blast intro: regressive_injection_subset)
  have "\<exists>f. regressive_injection ?S f"
  proof (cases "a = 0")
    case True then show ?thesis by (simp add: regressive_injection_def)
  next
    case False
    show ?thesis
    proof (cases "unbounded_in a ?S")
      case False
      then obtain b where "b \<in> elts a" "\<forall>x\<in>?S. b \<notin> elts x" unfolding unbounded_in_def by blast
      then have "?S \<subseteq> C \<inter> elts (succ b)" using Ord_linear_elts[OF \<open>Ord a\<close>, of _ b] by auto
      with \<open>b \<in> elts a\<close> show ?thesis by (rule smaller)
    next
      case True
      have "Limit a" using \<open>Ord a\<close>
      proof (cases rule: Ord_cases)
        case (succ b)
        then have "b \<in> elts a" by auto
        with True obtain x where "x \<in> elts a" "b \<in> elts x" unfolding unbounded_in_def by blast
        with succ show ?thesis by (metis elts_succ insert_iff mem_not_refl mem_not_sym)
      qed (use \<open>a \<noteq> 0\<close> in auto)
      with True club step.prems have "a \<in> C" unfolding club_in_def by blast
      then show ?thesis by (rule singular_limit_injection[OF _ smaller])
    qed
  qed
  then obtain f where "regressive_injection ?S f" by blast
  let ?f = "\<lambda>x. if x = a then 0 else succ (f x)"
  have "regressive_injection (C \<inter> elts (succ a)) ?f"
    using \<open>regressive_injection ?S f\<close> club_member_limit unfolding regressive_injection_def inj_on_def Limit_def
    by (auto split: if_splits)
  then show ?case by blast
qed

end

end

subsection \<open>Weakly compact cardinals are Mahlo\<close>

lemma (in regular_infinite_cardinal) no_regressive_injection_on_stationary:
  assumes "\<omega> < \<kappa>" "stationary_in \<kappa> S"
  shows "\<not> regressive_injection S f"
proof
  assume "regressive_injection S f"
  then have "inj_on f S" and regresses: "\<And>x. x \<in> S \<Longrightarrow> f x \<in> elts x"
    unfolding regressive_injection_def by blast+
  obtain i where "stationary_in \<kappa> {x\<in>S. f x = i}"
    using pressing_down[OF assms, of f] regresses by blast
  then have fibre: "unbounded_in \<kappa> {x\<in>S. f x = i}" by (rule stationary_imp_unbounded[OF limit])
  have "0 \<in> elts \<kappa>" using limit by (simp add: Limit_def)
  then obtain x where "x \<in> S" "f x = i" using fibre unfolding unbounded_in_def by blast
  then obtain y where "y \<in> S" "f y = i" "x \<in> elts y"
    using fibre assms(2) unfolding unbounded_in_def stationary_in_def by blast
  with \<open>x \<in> S\<close> \<open>f x = i\<close> \<open>inj_on f S\<close> show False by (metis inj_onD mem_not_refl)
qed

corollary (in regular_infinite_cardinal) no_regressive_injection_on_club:
  assumes "\<omega> < \<kappa>" "club_in \<kappa> C"
  shows "\<not> regressive_injection C f"
  by (rule no_regressive_injection_on_stationary[OF assms(1) club_imp_stationary[OF assms]])

theorem weakly_compact_imp_mahlo:
  assumes "weakly_compact_cardinal \<kappa>"
  shows "mahlo_cardinal \<kappa>"
proof -
  interpret inaccessible_cardinal \<kappa>
    by unfold_locales (use assms in \<open>simp add: weakly_compact_cardinal_def\<close>)
  have "elts \<kappa> \<times> elts \<kappa> \<approx> elts \<kappa>" using infinite_cardinal
    by (intro infinite_times_eqpoll_self) (simp add: InfCard_iff)
  then obtain p where pairing: "inj_on p (elts \<kappa> \<times> elts \<kappa>)" "p ` (elts \<kappa> \<times> elts \<kappa>) = elts \<kappa>"
    unfolding eqpoll_def bij_betw_def by blast
  interpret ordinal_pairing \<kappa> p by unfold_locales (rule ordinal, rule pairing)
  have closure: "club_in \<kappa> {x\<in>elts \<kappa>. p ` (elts x \<times> elts x) \<subseteq> elts x}"
    by (rule binary_closure_points_club[OF uncountable]) (simp add: pairing)
  have tail: "club_in \<kappa> (ordinal_tail \<kappa> \<omega>)"
    by (rule ordinal_tail_club[OF limit]) (simp add: Ord_mem_iff_lt ordinal uncountable)
  show ?thesis
  proof (simp only: mahlo_iff_stationary_regular[OF inaccessible], unfold stationary_in_def, intro conjI allI impI)
    show "{x \<in> elts \<kappa>. regular_cardinal x} \<subseteq> elts \<kappa>" by simp
  next
    fix D assume "club_in \<kappa> D"
    show "{x \<in> elts \<kappa>. regular_cardinal x} \<inter> D \<noteq> {}"
    proof
      assume "{x \<in> elts \<kappa>. regular_cardinal x} \<inter> D = {}"
      define C where "C = ((D \<inter> {x\<in>elts \<kappa>. strong_limit_cardinal x}) \<inter> ordinal_tail \<kappa> \<omega>)
                 \<inter> {x\<in>elts \<kappa>. p ` (elts x \<times> elts x) \<subseteq> elts x}"
      have club: "club_in \<kappa> C"
        unfolding C_def by (intro club_Int[OF uncountable] \<open>club_in \<kappa> D\<close> inaccessible_strong_limits_club[OF inaccessible] tail closure)
      have singular: "InfCard x \<and> \<not> regular_cardinal x" if "x \<in> C" for x
      proof -
        have "Card x" "\<omega> \<in> elts x" "x \<in> elts \<kappa>" "x \<in> D"
          using that unfolding C_def strong_limit_cardinal_def by blast+
        have "\<omega> \<le> x" by (rule less_imp_le[OF OrdmemD[OF Card_is_Ord[OF \<open>Card x\<close>] \<open>\<omega> \<in> elts x\<close>]])
        with \<open>Card x\<close> have "InfCard x" unfolding InfCard_def by blast
        moreover have "\<not> regular_cardinal x"
          using \<open>{x \<in> elts \<kappa>. regular_cardinal x} \<inter> D = {}\<close> \<open>x \<in> elts \<kappa>\<close> \<open>x \<in> D\<close> by blast
        ultimately show ?thesis by blast
      qed
      have closed: "p (u,v) \<in> elts x" if "x \<in> C" "u \<in> elts x" "v \<in> elts x" for u v x
        using that unfolding C_def by blast
      have initial: "\<exists>f. regressive_injection (C \<inter> elts a) f" if "a \<in> elts \<kappa>" for a
      proof -
        obtain f where "regressive_injection (C \<inter> elts (succ a)) f"
          using singular_club_initial_injections[OF club singular closed \<open>a \<in> elts \<kappa>\<close>] by blast
        moreover have "C \<inter> elts a \<subseteq> C \<inter> elts (succ a)" by auto
        ultimately show ?thesis by (blast intro: regressive_injection_subset)
      qed
      have "\<exists>f. regressive_injection C f"
        by (rule weakly_compact_regressive_injection[OF assms _ initial]) (use club in \<open>simp add: club_in_def\<close>)
      with no_regressive_injection_on_club[OF uncountable club] show False by blast
    qed
  qed
qed

end
