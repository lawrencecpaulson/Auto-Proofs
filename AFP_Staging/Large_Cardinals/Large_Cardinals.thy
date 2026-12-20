section \<open>Large cardinals in the set-theoretic universe\<close>

theory Large_Cardinals
  imports ZFC_in_HOL.ZFC_Cardinals
begin

text \<open>We regard cardinals as initial ordinals. An infinite cardinal @{term \<kappa>}
  is regular if every subset of smaller cardinality is bounded below @{term \<kappa>}.\<close>

definition regular_cardinal :: "V \<Rightarrow> bool" where
  "regular_cardinal \<kappa> \<longleftrightarrow> Card \<kappa> \<and> \<omega> \<le> \<kappa> \<and>
     (\<forall>A\<subseteq>elts \<kappa>. A \<prec> elts \<kappa> \<longrightarrow> (\<exists>\<alpha>\<in>elts \<kappa>. A \<subseteq> elts \<alpha>))"

definition weakly_inaccessible :: "V \<Rightarrow> bool" where
  "weakly_inaccessible \<kappa> \<longleftrightarrow> \<omega> < \<kappa> \<and> regular_cardinal \<kappa> \<and>
     (\<forall>\<mu>. Card \<mu> \<and> \<mu> < \<kappa> \<longrightarrow> (\<exists>\<nu>. Card \<nu> \<and> \<mu> < \<nu> \<and> \<nu> < \<kappa>))"

definition strong_limit_cardinal :: "V \<Rightarrow> bool" where
  "strong_limit_cardinal \<kappa> \<longleftrightarrow> Card \<kappa> \<and>
     (\<forall>x. vcard x < \<kappa> \<longrightarrow> vcard (VPow x) < \<kappa>)"

definition strongly_inaccessible :: "V \<Rightarrow> bool" where
  "strongly_inaccessible \<kappa> \<longleftrightarrow> \<omega> < \<kappa> \<and> regular_cardinal \<kappa> \<and> strong_limit_cardinal \<kappa>"

theorem strongly_imp_weakly_inaccessible:
  assumes "strongly_inaccessible \<kappa>"
  shows "weakly_inaccessible \<kappa>"
proof -
  have "\<exists>\<nu>. Card \<nu> \<and> \<mu> < \<nu> \<and> \<nu> < \<kappa>" if "Card \<mu>" "\<mu> < \<kappa>" for \<mu>
  proof -
    have "\<mu> < vcard (VPow \<mu>)" using \<open>Card \<mu>\<close> by (rule greater_Card)
    moreover have "vcard (VPow \<mu>) < \<kappa>"
      using assms that by (simp add: strongly_inaccessible_def strong_limit_cardinal_def Card_cardinal_eq)
    moreover have "Card (vcard (VPow \<mu>))" by (simp add: Card_def)
    ultimately show ?thesis by blast
  qed
  with assms show ?thesis unfolding weakly_inaccessible_def strongly_inaccessible_def by blast
qed

text \<open>The function space between any two ordinals below an inaccessible
  cardinal has cardinality below it. A function is coded by a set of
  Kuratowski pairs.\<close>

lemma inaccessible_function_space:
  assumes "strongly_inaccessible \<kappa>" "i \<in> elts \<kappa>" "j \<in> elts \<kappa>"
  shows "elts (VPi i (\<lambda>_. j)) \<prec> elts \<kappa>"
proof -
  let ?a = "i \<squnion> j"
  have "Card \<kappa>" and strong: "strong_limit_cardinal \<kappa>"
    using assms(1) by (auto simp: strongly_inaccessible_def regular_cardinal_def)
  then have "Ord \<kappa>" by (simp add: Card_is_Ord)
  then have "Ord i" "Ord j" "i < \<kappa>" "j < \<kappa>" using assms(2,3)
    by (auto intro: Ord_in_Ord OrdmemD)
  then have "?a < \<kappa>" by simp
  moreover have "vcard ?a \<le> ?a" by (intro lepoll_cardinal_le lepoll_refl Ord_sup \<open>Ord i\<close> \<open>Ord j\<close>)
  ultimately have "vcard ?a < \<kappa>" by (meson le_less_trans)
  with strong have "vcard (VPow (VPow (VPow ?a))) < \<kappa>" unfolding strong_limit_cardinal_def by blast
  then have width: "elts (VPow (VPow (VPow ?a))) \<prec> elts \<kappa>"
    using \<open>Card \<kappa>\<close> cardinal_eqpoll eqpoll_sym eq_lesspoll_trans lt_Card_imp_lesspoll Ord_cardinal by metis
  have "vtimes i j \<le> VPow (VPow ?a)"
    by (auto simp: less_eq_V_def elts_VSigma vpair_def)
  then have "VPow (vtimes i j) \<le> VPow (VPow (VPow ?a))" by simp
  then have pairs: "elts (VPow (vtimes i j)) \<subseteq> elts (VPow (VPow (VPow ?a)))"
    by (simp only: less_eq_V_def)
  have "elts (VPi i (\<lambda>_. j)) \<subseteq> elts (VPow (vtimes i j))"
    unfolding VPi_def by (simp only: elts_of_set) (auto split: if_splits)
  from lesspoll_trans1[OF subset_imp_lepoll[OF subset_trans[OF this pairs]] width] show ?thesis .
qed

lemma inaccessible_nat_function_family:
  assumes "strongly_inaccessible \<kappa>" "i \<in> elts \<kappa>" "F \<subseteq> elts (VPi i (\<lambda>_. \<omega>))"
  shows "F \<prec> elts \<kappa>"
proof -
  have "\<omega> \<in> elts \<kappa>" using assms(1)
    by (simp add: strongly_inaccessible_def regular_cardinal_def Ord_mem_iff_lt Card_is_Ord)
  from lesspoll_trans1[OF subset_imp_lepoll[OF assms(3)] inaccessible_function_space[OF assms(1,2) this]]
  show ?thesis .
qed

definition unbounded_in :: "V \<Rightarrow> V set \<Rightarrow> bool" where
  "unbounded_in \<kappa> C \<longleftrightarrow> (\<forall>\<alpha>\<in>elts \<kappa>. \<exists>\<beta>\<in>C. \<alpha> \<in> elts \<beta>)"

definition club_in :: "V \<Rightarrow> V set \<Rightarrow> bool" where
  "club_in \<kappa> C \<longleftrightarrow> C \<subseteq> elts \<kappa> \<and> unbounded_in \<kappa> C \<and>
     (\<forall>\<delta>\<in>elts \<kappa>. Limit \<delta> \<and> unbounded_in \<delta> (C \<inter> elts \<delta>) \<longrightarrow> \<delta> \<in> C)"

definition stationary_in :: "V \<Rightarrow> V set \<Rightarrow> bool" where
  "stationary_in \<kappa> S \<longleftrightarrow> S \<subseteq> elts \<kappa> \<and> (\<forall>C. club_in \<kappa> C \<longrightarrow> S \<inter> C \<noteq> {})"

definition mahlo_cardinal :: "V \<Rightarrow> bool" where
  "mahlo_cardinal \<kappa> \<longleftrightarrow> strongly_inaccessible \<kappa> \<and>
     stationary_in \<kappa> {\<alpha>\<in>elts \<kappa>. strongly_inaccessible \<alpha>}"

lemma mahlo_imp_strongly_inaccessible: "mahlo_cardinal \<kappa> \<Longrightarrow> strongly_inaccessible \<kappa>"
  by (simp add: mahlo_cardinal_def)

lemma two_below_limit:
  assumes "Limit \<kappa>" "x \<in> elts \<kappa>" "y \<in> elts \<kappa>"
  shows "\<exists>i\<in>elts \<kappa>. x \<in> elts i \<and> y \<in> elts i"
proof -
  have "Ord \<kappa>" using assms(1) by (rule Limit_is_Ord)
  from Ord_linear[OF Ord_in_Ord[OF this assms(2)] Ord_in_Ord[OF this assms(3)]]
  show ?thesis using assms by (metis elts_succ insertI1 insertI2 succ_in_Limit_iff)
qed

abbreviation ordinal_tail where "ordinal_tail \<kappa> \<alpha> \<equiv> {\<beta>\<in>elts \<kappa>. \<alpha> \<in> elts \<beta>}"

lemma ordinal_tail_club:
  assumes "Limit \<kappa>" "\<alpha> \<in> elts \<kappa>"
  shows "club_in \<kappa> (ordinal_tail \<kappa> \<alpha>)"
proof -
  let ?C = "ordinal_tail \<kappa> \<alpha>"
  have "unbounded_in \<kappa> ?C" using two_below_limit[OF assms] unfolding unbounded_in_def by blast
  moreover have "\<delta> \<in> ?C" if "\<delta> \<in> elts \<kappa>" "Limit \<delta>" "unbounded_in \<delta> (?C \<inter> elts \<delta>)" for \<delta>
  proof -
    have "0 \<in> elts \<delta>" using \<open>Limit \<delta>\<close> by (simp add: Limit_def)
    then obtain \<beta> where "\<alpha> \<in> elts \<beta>" "\<beta> \<in> elts \<delta>"
      using \<open>unbounded_in \<delta> (?C \<inter> elts \<delta>)\<close> unfolding unbounded_in_def by blast
    then have "\<alpha> \<in> elts \<delta>" using \<open>Limit \<delta>\<close> by (blast intro: Ord_trans Limit_is_Ord)
    with \<open>\<delta> \<in> elts \<kappa>\<close> show ?thesis by simp
  qed
  ultimately show ?thesis unfolding club_in_def by blast
qed

theorem mahlo_inaccessibles_unbounded:
  assumes "mahlo_cardinal \<kappa>" "\<alpha> \<in> elts \<kappa>"
  obtains \<beta> where "\<beta> \<in> elts \<kappa>" "\<alpha> \<in> elts \<beta>" "strongly_inaccessible \<beta>"
proof -
  have "InfCard \<kappa>" using assms(1)
    by (auto simp: mahlo_cardinal_def strongly_inaccessible_def regular_cardinal_def InfCard_def less_imp_le)
  then have "club_in \<kappa> (ordinal_tail \<kappa> \<alpha>)" using assms(2)
    by (intro ordinal_tail_club InfCard_is_Limit)
  with assms(1) show thesis unfolding mahlo_cardinal_def stationary_in_def using that by blast
qed

text \<open>The measure consists of subsets of the specified carrier. Complements
  and intersections, including the empty intersection, are relative to it.\<close>

locale cardinal_measure =
  fixes \<kappa> :: V and U :: "V set set"
  assumes cardinal: "Card \<kappa>" and uncountable: "\<omega> < \<kappa>"
    and carrier: "elts \<kappa> \<in> U" and proper: "{} \<notin> U"
    and subsets: "A \<in> U \<Longrightarrow> A \<subseteq> elts \<kappa>"
    and upward: "A \<in> U \<Longrightarrow> A \<subseteq> B \<Longrightarrow> B \<subseteq> elts \<kappa> \<Longrightarrow> B \<in> U"
    and decides: "A \<subseteq> elts \<kappa> \<Longrightarrow> A \<notin> U \<Longrightarrow> elts \<kappa> - A \<in> U"
    and nonprincipal: "i \<in> elts \<kappa> \<Longrightarrow> {i} \<notin> U"
    and complete: "F \<subseteq> U \<Longrightarrow> F \<prec> elts \<kappa> \<Longrightarrow> {i \<in> elts \<kappa>. \<forall>A\<in>F. i \<in> A} \<in> U"

definition measurable_cardinal :: "V \<Rightarrow> bool" where
  "measurable_cardinal \<kappa> \<longleftrightarrow> (\<exists>U. cardinal_measure \<kappa> U)"

end
