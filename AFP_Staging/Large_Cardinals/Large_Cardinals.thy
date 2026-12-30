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

lemma vcard_VPow_cong:
  assumes "elts x \<approx> elts y"
  shows "vcard (VPow x) = vcard (VPow y)"
proof -
  have inj: "inj_on ZFC_in_HOL.set (Pow (elts a))" for a
    by (rule inj_on_subset[OF inj_on_set]) (auto intro: down)
  have "Pow (elts x) \<approx> Pow (elts y)" using assms unfolding eqpoll_def by (blast intro: bij_betw_Pow)
  then show ?thesis by (intro cardinal_cong) (simp add: elts_VPow inj)
qed

lemma strong_limit_of_power_closure:
  assumes "Ord a" and closed: "\<And>b. b \<in> elts a \<Longrightarrow> vcard (VPow b) \<in> elts a"
  shows "strong_limit_cardinal a"
proof -
  have "Card a"
  proof (rule ccontr)
    assume "\<not> Card a"
    moreover have "vcard a \<le> a" by (rule lepoll_cardinal_le[OF lepoll_refl \<open>Ord a\<close>])
    ultimately have "vcard a \<in> elts a" using \<open>Ord a\<close> by (auto simp: Card_def Ord_mem_iff_lt less_le)
    from OrdmemD[OF \<open>Ord a\<close> closed[OF this]] have "vcard (VPow (vcard a)) \<le> a" by (rule less_imp_le)
    then have "elts (vcard (VPow (vcard a))) \<subseteq> elts a" unfolding less_eq_V_def .
    from lepoll_imp_Card_le[OF subset_imp_lepoll[OF this]] have "vcard (VPow (vcard a)) \<le> vcard a" by simp
    with less_vcard_VPow[of "vcard a"] show False by simp
  qed
  moreover have "vcard (VPow x) < a" if "vcard x < a" for x
    using closed[of "vcard x"] that \<open>Ord a\<close> vcard_VPow_cong[OF cardinal_eqpoll, of x]
    by (simp add: Ord_mem_iff_lt)
  ultimately show ?thesis unfolding strong_limit_cardinal_def by blast
qed

lemma strong_limit_power_below:
  assumes "strong_limit_cardinal k" "b \<in> elts k"
  shows "vcard (VPow b) \<in> elts k"
proof -
  have ord: "Ord k" using assms(1) unfolding strong_limit_cardinal_def by (blast intro: Card_is_Ord)
  have "vcard b \<le> b" by (rule lepoll_cardinal_le[OF lepoll_refl Ord_in_Ord[OF ord assms(2)]])
  then have "vcard b < k" using OrdmemD[OF ord assms(2)] by (rule le_less_trans)
  with assms(1) ord show ?thesis unfolding strong_limit_cardinal_def by (simp add: Ord_mem_iff_lt)
qed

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

lemma unbounded_in_mono: "unbounded_in \<kappa> C \<Longrightarrow> C \<subseteq> D \<Longrightarrow> unbounded_in \<kappa> D"
  unfolding unbounded_in_def by blast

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

lemma stationary_imp_unbounded:
  assumes "Limit \<kappa>" "stationary_in \<kappa> S"
  shows "unbounded_in \<kappa> S"
  using ordinal_tail_club[OF assms(1)] assms(2)
  unfolding stationary_in_def unbounded_in_def by blast

theorem mahlo_inaccessibles_unbounded:
  assumes "mahlo_cardinal \<kappa>" "\<alpha> \<in> elts \<kappa>"
  obtains \<beta> where "\<beta> \<in> elts \<kappa>" "\<alpha> \<in> elts \<beta>" "strongly_inaccessible \<beta>"
proof -
  have "InfCard \<kappa>" using mahlo_imp_strongly_inaccessible[OF \<open>mahlo_cardinal \<kappa>\<close>]
    by (auto simp: strongly_inaccessible_def regular_cardinal_def InfCard_def)
  then have "unbounded_in \<kappa> {\<beta>\<in>elts \<kappa>. strongly_inaccessible \<beta>}"
    by (intro stationary_imp_unbounded InfCard_is_Limit) (use assms in \<open>simp add: mahlo_cardinal_def\<close>)+
  with assms(2) show thesis unfolding unbounded_in_def using that by blast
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

subsection \<open>Bounds at a regular cardinal\<close>

lemma nat_lesspoll_elts:
  assumes "\<omega> < \<kappa>" "Card \<kappa>"
  shows "(UNIV :: nat set) \<prec> elts \<kappa>"
  using lt_Card_imp_lesspoll[OF assms Ord_\<omega>]
  by (simp add: \<omega>_def inj_ord_of_nat)

locale regular_infinite_cardinal =
  fixes \<kappa> :: V
  assumes regular: "regular_cardinal \<kappa>"
begin

lemma cardinal: "Card \<kappa>" and infinite_cardinal: "InfCard \<kappa>"
  using regular by (auto simp: regular_cardinal_def InfCard_def)

lemmas ordinal = Card_is_Ord[OF cardinal]
lemmas limit = InfCard_is_Limit[OF infinite_cardinal]
lemmas below_ordinal = Ord_in_Ord[OF ordinal]
lemmas below_smaller = mem_Card_imp_lesspoll[OF _ cardinal]

lemma bounded_image:
  assumes "D \<prec> elts \<kappa>" "f ` D \<subseteq> elts \<kappa>"
  obtains i where "i \<in> elts \<kappa>" "f ` D \<subseteq> elts i"
proof -
  have "f ` D \<prec> elts \<kappa>" by (rule lesspoll_trans1[OF image_lepoll \<open>D \<prec> elts \<kappa>\<close>])
  with \<open>f ` D \<subseteq> elts \<kappa>\<close> regular that show thesis unfolding regular_cardinal_def by meson
qed

lemma small_image_Sup_below:
  assumes "I \<prec> elts \<kappa>" "f ` I \<subseteq> elts \<kappa>"
  shows "Sup (f ` I) \<in> elts \<kappa>"
proof -
  obtain b where "b \<in> elts \<kappa>" "f ` I \<subseteq> elts b" by (rule bounded_image[OF assms])
  then have "Sup (f ` I) \<le> b"
    by (intro ZFC_in_HOL.Sup_least) (meson below_ordinal OrdmemD less_imp_le subsetD)
  moreover have "Ord (Sup (f ` I))" using assms(2) by (intro Ord_Sup) (blast intro: below_ordinal)
  ultimately show ?thesis using \<open>b \<in> elts \<kappa>\<close> ordinal
    by (meson Ord_mem_iff_lt OrdmemD le_less_trans)
qed

lemma small_union_below:
  assumes "\<omega> < \<kappa>" and family: "U \<prec> elts \<kappa>"
    and sizes: "\<And>x. x \<in> U \<Longrightarrow> vcard x < \<kappa>"
  shows "vcard (Sup U) < \<kappa>"
proof -
  have "small U" using family by (meson lepoll_small lesspoll_imp_lepoll small_elts)
  then have index_size: "vcard (ZFC_in_HOL.set U) < \<kappa>"
    using family by (simp add: vcard_less_iff_lesspoll[OF cardinal])
  let ?s = "Sup (vcard ` U)"
  let ?m = "\<omega> \<squnion> vcard (ZFC_in_HOL.set U) \<squnion> ?s"
  have "vcard ` U \<subseteq> elts \<kappa>" using sizes ordinal by (simp add: Ord_mem_iff_lt image_subset_iff)
  then have "?s \<in> elts \<kappa>" by (rule small_image_Sup_below[OF family])
  then have "?s < \<kappa>" by (rule OrdmemD[OF ordinal])
  moreover have "Card ?s" by (rule Card_Union) (auto simp: Card_def)
  ultimately have "?m < \<kappa>" using assms(1) index_size by (simp add: Ord_sup Card_is_Ord)
  have "Card (vcard (ZFC_in_HOL.set U))" by (simp add: Card_def)
  then have "InfCard ?m" using \<open>Card ?s\<close> by (auto simp: InfCard_def intro: le_supI1)
  have "vcard (Sup U) \<le> vcard (ZFC_in_HOL.set U) \<otimes> ?m"
    by (rule vcard_Sup_le_cmult[OF \<open>small U\<close>])
       (meson ZFC_in_HOL.Sup_upper imageI le_supI2 replacement \<open>small U\<close>)
  also have "\<dots> \<le> ?m" by (rule cmult_InfCard_le[OF _ _ \<open>InfCard ?m\<close>]) (auto intro: le_supI1)
  finally show ?thesis using \<open>?m < \<kappa>\<close> by (rule le_less_trans)
qed

end

locale inaccessible_cardinal =
  fixes \<kappa> :: V
  assumes inaccessible: "strongly_inaccessible \<kappa>"
begin

sublocale regular_infinite_cardinal \<kappa>
  by unfold_locales (use inaccessible in \<open>simp add: strongly_inaccessible_def\<close>)

lemma uncountable: "\<omega> < \<kappa>" and strong_limit: "strong_limit_cardinal \<kappa>"
  using inaccessible by (simp_all add: strongly_inaccessible_def)

end

end
