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
  "strong_limit_cardinal \<kappa> \<longleftrightarrow> Card \<kappa> \<and> (\<forall>x. vcard x < \<kappa> \<longrightarrow> vcard (VPow x) < \<kappa>)"

definition strongly_inaccessible :: "V \<Rightarrow> bool" where
  "strongly_inaccessible \<kappa> \<longleftrightarrow> \<omega> < \<kappa> \<and> regular_cardinal \<kappa> \<and> strong_limit_cardinal \<kappa>"

theorem strongly_imp_weakly_inaccessible:
  assumes "strongly_inaccessible \<kappa>"
  shows "weakly_inaccessible \<kappa>"
proof -
  have "\<mu> < vcard (VPow \<mu>) \<and> vcard (VPow \<mu>) < \<kappa>" if "Card \<mu>" "\<mu> < \<kappa>" for \<mu>
    using assms that greater_Card[OF \<open>Card \<mu>\<close>]
    by (simp add: strongly_inaccessible_def strong_limit_cardinal_def Card_cardinal_eq)
  with assms show ?thesis
    unfolding weakly_inaccessible_def strongly_inaccessible_def
    by (metis Card_def cardinal_idem)
qed

lemma Ord_linear_elts:
  "Ord \<kappa> \<Longrightarrow> i \<in> elts \<kappa> \<Longrightarrow> j \<in> elts \<kappa> \<Longrightarrow> i \<in> elts j \<or> i = j \<or> j \<in> elts i"
  by (intro Ord_linear) (auto intro: Ord_in_Ord)

lemma mem_Card_imp_lesspoll: "i \<in> elts \<kappa> \<Longrightarrow> Card \<kappa> \<Longrightarrow> elts i \<prec> elts \<kappa>"
  by (blast intro: lt_Card_imp_lesspoll Card_is_Ord Ord_in_Ord OrdmemD)

lemma vcard_less_iff_lesspoll:
  assumes "Card \<kappa>"
  shows "vcard x < \<kappa> \<longleftrightarrow> elts x \<prec> elts \<kappa>"
  using assms by (metis Card_cardinal_eq Ord_cardinal cardinal_eqpoll eqpoll_sym
        eq_lesspoll_trans lt_Card_imp_lesspoll lesspoll_imp_Card_less)
text \<open>The function space between any two ordinals below an inaccessible
  cardinal has cardinality below it. A function is coded by a set of
  Kuratowski pairs.\<close>

lemma inaccessible_function_space:
  assumes "strongly_inaccessible \<kappa>" "i \<in> elts \<kappa>" "j \<in> elts \<kappa>"
  shows "elts (VPi i (\<lambda>_. j)) \<prec> elts \<kappa>"
proof -
  let ?a = "i \<squnion> j"
  let ?P = "VPow (VPow (VPow ?a))"
  have "Card \<kappa>" "strong_limit_cardinal \<kappa>" using \<open>strongly_inaccessible \<kappa>\<close>
    by (auto simp: strongly_inaccessible_def regular_cardinal_def)
  then have "Ord \<kappa>" by (simp add: Card_is_Ord)
  then have "Ord i" "Ord j" "i < \<kappa>" "j < \<kappa>" using \<open>i \<in> elts \<kappa>\<close> \<open>j \<in> elts \<kappa>\<close>
    by (auto intro: Ord_in_Ord OrdmemD)
  then have "?a < \<kappa>" by simp
  moreover have "vcard ?a \<le> ?a"
    by (intro lepoll_cardinal_le lepoll_refl Ord_sup \<open>Ord i\<close> \<open>Ord j\<close>)
  ultimately have "vcard ?a < \<kappa>" by (meson le_less_trans)
  with \<open>strong_limit_cardinal \<kappa>\<close> have "vcard ?P < \<kappa>"
    unfolding strong_limit_cardinal_def by blast
  then have width: "elts ?P \<prec> elts \<kappa>" by (simp only: vcard_less_iff_lesspoll[OF \<open>Card \<kappa>\<close>])
  have "elts (VPi i (\<lambda>_. j)) \<subseteq> elts (VPow (vtimes i j))"
    unfolding VPi_def by (simp only: elts_of_set) (auto split: if_splits)
  also have "... \<subseteq> elts ?P"
  proof -
    have "vtimes i j \<le> VPow (VPow ?a)"
      by (auto simp: less_eq_V_def elts_VSigma vpair_def)
    then show ?thesis by (simp flip: less_eq_V_def)
  qed
  finally show ?thesis using width by (blast intro: subset_imp_lepoll lesspoll_trans1)
qed

lemma inaccessible_nat_function_family:
  assumes "strongly_inaccessible \<kappa>" "i \<in> elts \<kappa>" "F \<subseteq> elts (VPi i (\<lambda>_. \<omega>))"
  shows "F \<prec> elts \<kappa>"
proof -
  have "\<omega> \<in> elts \<kappa>" using \<open>strongly_inaccessible \<kappa>\<close>
    by (simp add: strongly_inaccessible_def regular_cardinal_def
            Ord_mem_iff_lt Card_is_Ord)
  then have "elts (VPi i (\<lambda>_. \<omega>)) \<prec> elts \<kappa>"
    by (rule inaccessible_function_space[OF \<open>strongly_inaccessible \<kappa>\<close> \<open>i \<in> elts \<kappa>\<close>])
  then show ?thesis using assms by (blast intro: subset_imp_lepoll lesspoll_trans1)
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
  have "x \<in> elts y \<or> x = y \<or> y \<in> elts x"
    by (rule Ord_linear_elts) (use assms Limit_is_Ord in auto)
  with assms show ?thesis by (metis elts_succ insertI1 insertI2 succ_in_Limit_iff)
qed

abbreviation ordinal_tail where "ordinal_tail \<kappa> \<alpha> \<equiv> {\<beta>\<in>elts \<kappa>. \<alpha> \<in> elts \<beta>}"

lemma ordinal_tail_club:
  assumes "Limit \<kappa>" "\<alpha> \<in> elts \<kappa>"
  shows "club_in \<kappa> (ordinal_tail \<kappa> \<alpha>)"
proof -
  let ?C = "ordinal_tail \<kappa> \<alpha>"
  have "unbounded_in \<kappa> ?C" using two_below_limit[OF assms]
    unfolding unbounded_in_def by blast
  moreover have "\<delta> \<in> ?C" if "\<delta> \<in> elts \<kappa>" "Limit \<delta>" "unbounded_in \<delta> (?C \<inter> elts \<delta>)" for \<delta>
  proof -
    have "0 \<in> elts \<delta>" using \<open>Limit \<delta>\<close> by (simp add: Limit_def)
    then obtain \<beta> where "\<alpha> \<in> elts \<beta>" "\<beta> \<in> elts \<delta>"
      using \<open>unbounded_in \<delta> (?C \<inter> elts \<delta>)\<close> unfolding unbounded_in_def by blast
    with that show ?thesis by (blast intro: Ord_trans Limit_is_Ord)
  qed
  ultimately show ?thesis unfolding club_in_def by blast
qed

theorem mahlo_inaccessibles_unbounded:
  assumes "mahlo_cardinal \<kappa>" "\<alpha> \<in> elts \<kappa>"
  obtains \<beta> where "\<beta> \<in> elts \<kappa>" "\<alpha> \<in> elts \<beta>" "strongly_inaccessible \<beta>"
proof -
  have "InfCard \<kappa>" using mahlo_imp_strongly_inaccessible[OF \<open>mahlo_cardinal \<kappa>\<close>]
    by (auto simp: strongly_inaccessible_def regular_cardinal_def InfCard_def)
  then have "club_in \<kappa> (ordinal_tail \<kappa> \<alpha>)" using \<open>\<alpha> \<in> elts \<kappa>\<close>
    by (intro ordinal_tail_club InfCard_is_Limit)
  with \<open>mahlo_cardinal \<kappa>\<close> show thesis
    unfolding mahlo_cardinal_def stationary_in_def using that by blast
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

begin

lemma infinite_cardinal: "InfCard \<kappa>"
  using cardinal uncountable by (simp add: InfCard_def less_imp_le)

lemmas ordinal = Card_is_Ord[OF cardinal]

lemma measure_Int:
  assumes "A \<in> U" "B \<in> U"
  shows "A \<inter> B \<in> U"
proof -
  have "{i \<in> elts \<kappa>. \<forall>X\<in>{A,B}. i \<in> X} \<in> U"
    by (rule complete)
       (use assms infinite_cardinal in \<open>auto simp: finite_lesspoll_infinite InfCard_iff\<close>)
  then show ?thesis by (rule upward) (use subsets[OF \<open>A \<in> U\<close>] in auto)
qed

lemma measure_intersects: "A \<in> U \<Longrightarrow> B \<in> U \<Longrightarrow> A \<inter> B \<noteq> {}"
  using measure_Int[of A B] proper by metis

lemma indexed_intersection:
  assumes "D \<prec> elts \<kappa>" "\<And>x. x \<in> D \<Longrightarrow> F x \<in> U"
  shows "{i\<in>elts \<kappa>. \<forall>x\<in>D. i \<in> F x} \<in> U"
proof -
  have "F ` D \<subseteq> U" using assms by blast
  moreover have "F ` D \<prec> elts \<kappa>" by (rule lesspoll_trans1[OF image_lepoll \<open>D \<prec> elts \<kappa>\<close>])
  ultimately have "{i\<in>elts \<kappa>. \<forall>A\<in>F ` D. i \<in> A} \<in> U" by (rule complete)
  then show ?thesis by simp
qed

lemma common_point:
  assumes "B \<in> U" "D \<prec> elts \<kappa>" "\<And>x. x \<in> D \<Longrightarrow> F x \<in> U"
  obtains i where "i \<in> B" "\<And>x. x \<in> D \<Longrightarrow> i \<in> F x"
proof -
  have "{i\<in>elts \<kappa>. \<forall>x\<in>D. i \<in> F x} \<in> U" by (rule indexed_intersection) fact+
  from measure_intersects[OF \<open>B \<in> U\<close> this] that show thesis by blast
qed

end

definition measurable_cardinal :: "V \<Rightarrow> bool" where
  "measurable_cardinal \<kappa> \<longleftrightarrow> (\<exists>U. cardinal_measure \<kappa> U)"

end
