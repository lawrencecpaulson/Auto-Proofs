section \<open>Clubs and stationary sets at a regular uncountable cardinal\<close>
theory Clubs_and_Stationary_Sets
  imports Large_Cardinals
begin

lemma short_unbounded_sequence:
  assumes "Card a" "\<omega> \<le> a" "\<not> regular_cardinal a"
  obtains d g where "d \<in> elts a" "g ` elts d \<subseteq> elts a" "\<And>b. b \<in> elts a \<Longrightarrow> \<not> g ` elts d \<subseteq> elts b"
proof -
  obtain A where "A \<subseteq> elts a" "A \<prec> elts a" and unbounded: "\<forall>b\<in>elts a. \<not> A \<subseteq> elts b"
    using assms unfolding regular_cardinal_def by blast
  then have small: "small A" by (blast intro: down)
  let ?d = "vcard (ZFC_in_HOL.set A)"
  have "?d < a" using \<open>A \<prec> elts a\<close> small by (simp add: vcard_less_iff_lesspoll[OF assms(1)])
  then have "?d \<in> elts a" using Card_is_Ord[OF assms(1)] by (simp add: Ord_mem_iff_lt)
  moreover obtain g where "g ` elts ?d = A"
    using cardinal_eqpoll[of "ZFC_in_HOL.set A"] small unfolding eqpoll_def bij_betw_def by auto
  ultimately show thesis using \<open>A \<subseteq> elts a\<close> unbounded by (intro that[of ?d g]) auto
qed

context regular_infinite_cardinal
begin

context
  assumes uncountable: "\<omega> < \<kappa>"
begin

lemma limit_closure_point_above:
  assumes "\<alpha> \<in> elts \<kappa>"
    and maps: "\<And>x. x \<in> elts \<kappa> \<Longrightarrow> f x \<in> elts \<kappa>"
  shows "\<exists>\<delta>\<in>elts \<kappa>. \<alpha> \<in> elts \<delta> \<and> Limit \<delta> \<and> f ` elts \<delta> \<subseteq> elts \<delta>"
proof -
  have "\<exists>y\<in>elts \<kappa>. x \<in> elts y \<and> f ` elts x \<subseteq> elts y" if "x \<in> elts \<kappa>" for x
  proof -
    have "f ` elts x \<subseteq> elts \<kappa>" using that ordinal by (blast intro: maps Ord_trans)
    then obtain b where "b \<in> elts \<kappa>" "f ` elts x \<subseteq> elts b"
      by (rule bounded_image[OF below_smaller[OF \<open>x \<in> elts \<kappa>\<close>]])
    obtain y where "y \<in> elts \<kappa>" "x \<in> elts y" "b \<in> elts y"
      using two_below_limit[OF limit \<open>x \<in> elts \<kappa>\<close> \<open>b \<in> elts \<kappa>\<close>] by blast
    with \<open>f ` elts x \<subseteq> elts b\<close> below_ordinal show ?thesis by (blast intro: Ord_trans)
  qed
  then obtain g where step: "\<And>x. x \<in> elts \<kappa> \<Longrightarrow> g x \<in> elts \<kappa> \<and> x \<in> elts (g x) \<and> f ` elts x \<subseteq> elts (g x)"
    by metis
  let ?s = "\<lambda>n. (g ^^ n) \<alpha>"
  let ?\<delta> = "Sup (range ?s)"
  have below: "?s n \<in> elts \<kappa>" for n by (induction n) (use assms(1) step in auto)
  have inc: "?s n \<in> elts (?s (Suc n))" for n using step[OF below[of n]] by simp
  have incl: "elts (?s n) \<subseteq> elts ?\<delta>" for n by (auto intro!: exI[of _ n])
  have mem: "?s n \<in> elts ?\<delta>" for n using incl inc by blast
  have "?\<delta> \<in> elts \<kappa>"
    by (rule small_image_Sup_below[OF nat_lesspoll_elts[OF uncountable cardinal]]) (use below in auto)
  have "\<alpha> \<in> elts ?\<delta>" using mem[of 0] by simp
  have nonzero: "?\<delta> \<noteq> 0" using \<open>\<alpha> \<in> elts ?\<delta>\<close> by (metis elts_0 empty_iff)
  have "succ x \<noteq> ?\<delta>" for x
  proof
    assume eq: "succ x = ?\<delta>"
    then have "x \<in> elts ?\<delta>" by (metis elts_succ insertI1)
    then obtain n where "x \<in> elts (?s n)" by auto
    with mem[of n] eq show False by (metis elts_succ insert_iff mem_not_refl mem_not_sym)
  qed
  then have "Limit ?\<delta>" by (rule non_succ_LimitI[OF nonzero below_ordinal[OF \<open>?\<delta> \<in> elts \<kappa>\<close>]])
  moreover have "f ` elts ?\<delta> \<subseteq> elts ?\<delta>"
  proof
    fix y assume "y \<in> f ` elts ?\<delta>"
    then obtain n where "y \<in> f ` elts (?s n)" by auto
    with step[OF below[of n]] have "y \<in> elts (?s (Suc n))" by auto
    then show "y \<in> elts ?\<delta>" by (rule subsetD[OF incl])
  qed
  ultimately show ?thesis using \<open>?\<delta> \<in> elts \<kappa>\<close> \<open>\<alpha> \<in> elts ?\<delta>\<close>
    by (intro bexI[of _ ?\<delta>]) simp_all
qed

lemma
  assumes maps: "\<And>x. x \<in> elts \<kappa> \<Longrightarrow> f x \<in> elts \<kappa>"
  shows closure_points_club: "club_in \<kappa> {\<delta>\<in>elts \<kappa>. f ` elts \<delta> \<subseteq> elts \<delta>}" (is "club_in _ ?C")
    and closed_limits_club: "club_in \<kappa> {\<delta>\<in>elts \<kappa>. Limit \<delta> \<and> f ` elts \<delta> \<subseteq> elts \<delta>}" (is "club_in _ ?L")
proof -
  have unbounded: "unbounded_in \<kappa> ?L"
    unfolding unbounded_in_def using limit_closure_point_above[where f=f, OF _ maps] by blast
  have closed: "f x \<in> elts \<delta>"
    if "\<delta> \<in> elts \<kappa>" "unbounded_in \<delta> (?C \<inter> elts \<delta>)" "x \<in> elts \<delta>" for \<delta> x
  proof -
    from that obtain b where "b \<in> elts \<delta>" "x \<in> elts b" "f ` elts b \<subseteq> elts b"
      unfolding unbounded_in_def by blast
    then show ?thesis using below_ordinal[OF that(1)] by (blast intro: Ord_trans)
  qed
  have "unbounded_in \<kappa> ?C" by (rule unbounded_in_mono[OF unbounded]) auto
  with closed show "club_in \<kappa> ?C" unfolding club_in_def by blast
  have "unbounded_in \<delta> (?C \<inter> elts \<delta>)" if "unbounded_in \<delta> (?L \<inter> elts \<delta>)" for \<delta>
    by (rule unbounded_in_mono[OF that]) auto
  with unbounded closed show "club_in \<kappa> ?L" unfolding club_in_def by blast
qed

subsection \<open>Intersections of clubs\<close>

lemma club_small_intersection:
  assumes "I \<prec> elts \<kappa>" and clubs: "\<And>i. i \<in> I \<Longrightarrow> club_in \<kappa> (C i)"
  shows "club_in \<kappa> {\<delta>\<in>elts \<kappa>. \<forall>i\<in>I. \<delta> \<in> C i}" (is "club_in _ ?D")
proof -
  obtain h where hit: "\<And>i b. i \<in> I \<Longrightarrow> b \<in> elts \<kappa> \<Longrightarrow> h i b \<in> C i \<and> b \<in> elts (h i b)"
    using clubs unfolding club_in_def unbounded_in_def by metis
  have "\<exists>y\<in>elts \<kappa>. \<forall>i\<in>I. h i b \<in> elts y" if "b \<in> elts \<kappa>" for b
  proof -
    have "(\<lambda>i. h i b) ` I \<subseteq> elts \<kappa>" using hit[OF _ that] clubs unfolding club_in_def by blast
    then obtain y where "y \<in> elts \<kappa>" "(\<lambda>i. h i b) ` I \<subseteq> elts y"
      by (rule bounded_image[OF assms(1)])
    then show ?thesis by blast
  qed
  then obtain f where bounds: "\<And>b. b \<in> elts \<kappa> \<Longrightarrow> f b \<in> elts \<kappa> \<and> (\<forall>i\<in>I. h i b \<in> elts (f b))" by metis
  have in_C: "\<delta> \<in> C i" if "\<delta> \<in> elts \<kappa>" "Limit \<delta>" "f ` elts \<delta> \<subseteq> elts \<delta>" "i \<in> I" for \<delta> i
  proof -
    have "h i b \<in> C i \<inter> elts \<delta> \<and> b \<in> elts (h i b)" if "b \<in> elts \<delta>" for b
    proof -
      have "b \<in> elts \<kappa>" using \<open>\<delta> \<in> elts \<kappa>\<close> ordinal that by (meson Ord_trans)
      with bounds[of b] \<open>i \<in> I\<close> have "h i b \<in> elts (f b)" by blast
      moreover have "f b \<in> elts \<delta>" using \<open>f ` elts \<delta> \<subseteq> elts \<delta>\<close> that by blast
      ultimately show ?thesis using hit[OF \<open>i \<in> I\<close> \<open>b \<in> elts \<kappa>\<close>] below_ordinal[OF \<open>\<delta> \<in> elts \<kappa>\<close>]
        by (blast intro: Ord_trans)
    qed
    then have "unbounded_in \<delta> (C i \<inter> elts \<delta>)" unfolding unbounded_in_def by blast
    with clubs[OF \<open>i \<in> I\<close>] that show ?thesis unfolding club_in_def by blast
  qed
  have "unbounded_in \<kappa> ?D"
  proof (unfold unbounded_in_def, intro ballI)
    fix \<alpha> assume "\<alpha> \<in> elts \<kappa>"
    from limit_closure_point_above[where f=f, OF this bounds[THEN conjunct1]]
    show "\<exists>\<delta>\<in>?D. \<alpha> \<in> elts \<delta>" using in_C by blast
  qed
  moreover have "\<delta> \<in> C i" if "\<delta> \<in> elts \<kappa>" "Limit \<delta>" "unbounded_in \<delta> (?D \<inter> elts \<delta>)" "i \<in> I" for \<delta> i
  proof -
    have "unbounded_in \<delta> (C i \<inter> elts \<delta>)" by (rule unbounded_in_mono[OF that(3)]) (use that(4) in auto)
    with clubs[OF that(4)] that(1,2) show ?thesis unfolding club_in_def by blast
  qed
  ultimately show ?thesis unfolding club_in_def by blast
qed

lemma club_Int:
  assumes "club_in \<kappa> C" "club_in \<kappa> D"
  shows "club_in \<kappa> (C \<inter> D)"
proof -
  let ?F = "\<lambda>b. if b then C else D"
  have "(UNIV :: bool set) \<prec> elts \<kappa>" using infinite_cardinal
    by (simp add: InfCard_iff finite_lesspoll_infinite)
  from club_small_intersection[OF this, where C="?F"]
  have "club_in \<kappa> {\<delta>\<in>elts \<kappa>. \<forall>b. \<delta> \<in> ?F b}" using assms by auto
  moreover have "{\<delta>\<in>elts \<kappa>. \<forall>b. \<delta> \<in> ?F b} = C \<inter> D" using assms(1) unfolding club_in_def by auto
  ultimately show ?thesis by simp
qed

lemma club_imp_stationary:
  assumes "club_in \<kappa> C"
  shows "stationary_in \<kappa> C"
proof -
  have "0 \<in> elts \<kappa>" using limit by (simp add: Limit_def)
  have "C \<inter> D \<noteq> {}" if "club_in \<kappa> D" for D
  proof -
    have "unbounded_in \<kappa> (C \<inter> D)"
      using club_Int[OF assms that] unfolding club_in_def by blast
    with \<open>0 \<in> elts \<kappa>\<close> show ?thesis unfolding unbounded_in_def by blast
  qed
  moreover have "C \<subseteq> elts \<kappa>" using assms unfolding club_in_def by blast
  ultimately show ?thesis unfolding stationary_in_def by blast
qed

lemma stationary_Int_club:
  assumes "stationary_in \<kappa> S" "club_in \<kappa> C"
  shows "stationary_in \<kappa> (S \<inter> C)"
proof -
  have "(S \<inter> C) \<inter> D \<noteq> {}" if "club_in \<kappa> D" for D
    using assms(1) club_Int[OF assms(2) that] unfolding stationary_in_def by blast
  with assms(1) show ?thesis unfolding stationary_in_def by blast
qed

theorem club_diagonal_intersection:
  assumes clubs: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> club_in \<kappa> (C i)"
  shows "club_in \<kappa> {\<delta>\<in>elts \<kappa>. \<forall>i\<in>elts \<delta>. \<delta> \<in> C i}" (is "club_in _ ?D")
proof -
  have diagonal_limit_point: "\<delta> \<in> C i"
    if "\<delta> \<in> elts \<kappa>" "Limit \<delta>"
      and step: "\<And>b. b \<in> elts \<delta> \<Longrightarrow> \<exists>y\<in>elts \<delta>. b \<in> elts y \<and> (\<forall>i\<in>elts b. y \<in> C i)"
      and "i \<in> elts \<delta>" for \<delta> i
  proof -
    have "unbounded_in \<delta> (C i \<inter> elts \<delta>)"
    proof (unfold unbounded_in_def, intro ballI)
      fix x assume "x \<in> elts \<delta>"
      then obtain b where "b \<in> elts \<delta>" "x \<in> elts b" "i \<in> elts b"
        using two_below_limit[OF \<open>Limit \<delta>\<close> _ \<open>i \<in> elts \<delta>\<close>] by blast
      from step[OF \<open>b \<in> elts \<delta>\<close>] obtain y where "y \<in> elts \<delta>" "b \<in> elts y" "y \<in> C i"
        using \<open>i \<in> elts b\<close> by blast
      then have "x \<in> elts y" using \<open>x \<in> elts b\<close> \<open>Limit \<delta>\<close> by (meson Limit_is_Ord Ord_in_Ord Ord_trans)
      with \<open>y \<in> C i\<close> \<open>y \<in> elts \<delta>\<close> show "\<exists>y\<in>C i \<inter> elts \<delta>. x \<in> elts y" by blast
    qed
    moreover have "club_in \<kappa> (C i)"
      by (rule clubs) (use \<open>i \<in> elts \<delta>\<close> \<open>\<delta> \<in> elts \<kappa>\<close> ordinal in \<open>rule Ord_trans\<close>)
    ultimately show ?thesis using \<open>\<delta> \<in> elts \<kappa>\<close> \<open>Limit \<delta>\<close> unfolding club_in_def by blast
  qed
  have "\<exists>y\<in>elts \<kappa>. b \<in> elts y \<and> (\<forall>i\<in>elts b. y \<in> C i)" if "b \<in> elts \<kappa>" for b
  proof -
    have "club_in \<kappa> {y\<in>elts \<kappa>. \<forall>i\<in>elts b. y \<in> C i}"
      by (rule club_small_intersection[OF below_smaller[OF that]])
         (use that ordinal clubs in \<open>meson Ord_trans\<close>)
    with that show ?thesis unfolding club_in_def unbounded_in_def by blast
  qed
  then obtain f where hit: "\<And>b. b \<in> elts \<kappa> \<Longrightarrow> f b \<in> elts \<kappa> \<and> b \<in> elts (f b) \<and> (\<forall>i\<in>elts b. f b \<in> C i)"
    by metis
  have "unbounded_in \<kappa> ?D"
  proof (unfold unbounded_in_def, intro ballI)
    fix \<alpha> assume "\<alpha> \<in> elts \<kappa>"
    from limit_closure_point_above[where f=f, OF this hit[THEN conjunct1]]
    obtain \<delta> where "\<delta> \<in> elts \<kappa>" "\<alpha> \<in> elts \<delta>" "Limit \<delta>"
      and closed: "f ` elts \<delta> \<subseteq> elts \<delta>" by blast
    have "\<delta> \<in> C i" if "i \<in> elts \<delta>" for i
    proof (rule diagonal_limit_point[OF \<open>\<delta> \<in> elts \<kappa>\<close> \<open>Limit \<delta>\<close> _ that])
      fix b assume "b \<in> elts \<delta>"
      then have "b \<in> elts \<kappa>" using \<open>\<delta> \<in> elts \<kappa>\<close> ordinal by (rule Ord_trans)
      from hit[OF this] closed \<open>b \<in> elts \<delta>\<close> show "\<exists>y\<in>elts \<delta>. b \<in> elts y \<and> (\<forall>i\<in>elts b. y \<in> C i)"
        by (intro bexI[of _ "f b"]) auto
    qed
    with \<open>\<delta> \<in> elts \<kappa>\<close> \<open>\<alpha> \<in> elts \<delta>\<close> show "\<exists>\<delta>\<in>?D. \<alpha> \<in> elts \<delta>" by blast
  qed
  moreover have "\<delta> \<in> C i" if "\<delta> \<in> elts \<kappa>" "Limit \<delta>" "i \<in> elts \<delta>"
      and unbounded: "unbounded_in \<delta> (?D \<inter> elts \<delta>)" for \<delta> i
  proof (rule diagonal_limit_point[OF \<open>\<delta> \<in> elts \<kappa>\<close> \<open>Limit \<delta>\<close> _ \<open>i \<in> elts \<delta>\<close>])
    fix b assume "b \<in> elts \<delta>"
    then obtain y where "y \<in> ?D" "y \<in> elts \<delta>" "b \<in> elts y"
      using unbounded unfolding unbounded_in_def by blast
    then have "\<forall>i\<in>elts b. y \<in> C i" using ordinal by (blast intro: Ord_trans Ord_in_Ord)
    with \<open>y \<in> elts \<delta>\<close> \<open>b \<in> elts y\<close> show "\<exists>y\<in>elts \<delta>. b \<in> elts y \<and> (\<forall>i\<in>elts b. y \<in> C i)" by blast
  qed
  ultimately show ?thesis unfolding club_in_def by blast
qed

lemma binary_closure_points_club:
  assumes "p ` (elts \<kappa> \<times> elts \<kappa>) \<subseteq> elts \<kappa>"
  shows "club_in \<kappa> {x\<in>elts \<kappa>. p ` (elts x \<times> elts x) \<subseteq> elts x}"
proof -
  let ?C = "\<lambda>i. {x\<in>elts \<kappa>. (\<lambda>j. p (i,j)) ` elts x \<subseteq> elts x}"
  have "club_in \<kappa> (?C i)" if "i \<in> elts \<kappa>" for i
    by (rule closure_points_club) (use that assms in blast)
  then have "club_in \<kappa> {x\<in>elts \<kappa>. \<forall>i\<in>elts x. x \<in> ?C i}" by (rule club_diagonal_intersection)
  moreover have "{x\<in>elts \<kappa>. \<forall>i\<in>elts x. x \<in> ?C i} =
      {x\<in>elts \<kappa>. p ` (elts x \<times> elts x) \<subseteq> elts x}" by blast
  ultimately show ?thesis by simp
qed

subsection \<open>Fodor's pressing-down lemma\<close>

theorem pressing_down:
  assumes "stationary_in \<kappa> S"
    and regressive: "\<And>\<delta>. \<delta> \<in> S \<Longrightarrow> \<delta> \<noteq> 0 \<Longrightarrow> f \<delta> \<in> elts \<delta>"
  shows "\<exists>i\<in>elts \<kappa>. stationary_in \<kappa> {\<delta>\<in>S. f \<delta> = i}"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then obtain C where club: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> club_in \<kappa> (C i)"
    and disjoint: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> {\<delta>\<in>S. f \<delta> = i} \<inter> C i = {}"
    using assms(1) unfolding stationary_in_def by (simp add: subset_iff) metis
  have "club_in \<kappa> (ordinal_tail \<kappa> 0)"
    by (rule ordinal_tail_club[OF limit]) (use limit in \<open>simp add: Limit_def\<close>)
  from stationary_Int_club[OF assms(1) this] club_diagonal_intersection[where C=C, OF club]
  obtain \<delta> where "\<delta> \<in> S" "0 \<in> elts \<delta>" "\<delta> \<in> elts \<kappa>" "\<forall>i\<in>elts \<delta>. \<delta> \<in> C i"
    unfolding stationary_in_def by blast
  have "\<delta> \<noteq> 0" using \<open>0 \<in> elts \<delta>\<close> by auto
  with \<open>\<delta> \<in> S\<close> have "f \<delta> \<in> elts \<delta>" by (simp add: regressive)
  with \<open>\<forall>i\<in>elts \<delta>. \<delta> \<in> C i\<close> have "\<delta> \<in> C (f \<delta>)" by blast
  with \<open>\<delta> \<in> S\<close> disjoint[OF Ord_trans[OF \<open>f \<delta> \<in> elts \<delta>\<close> \<open>\<delta> \<in> elts \<kappa>\<close> ordinal]] show False by blast
qed

end

end

subsection \<open>Mahlo cardinals\<close>

context
  fixes \<kappa> :: V
  assumes inaccessible: "strongly_inaccessible \<kappa>"
begin

interpretation inaccessible_cardinal \<kappa> by unfold_locales (rule inaccessible)

theorem inaccessible_strong_limits_club:
  "club_in \<kappa> {\<alpha>\<in>elts \<kappa>. strong_limit_cardinal \<alpha>}"
proof -
  let ?p = "\<lambda>b. vcard (VPow b)"
  have "strong_limit_cardinal \<alpha> \<longleftrightarrow> ?p ` elts \<alpha> \<subseteq> elts \<alpha>"
    if "\<alpha> \<in> elts \<kappa>" for \<alpha>
    using below_ordinal[OF that] by (auto intro: strong_limit_of_power_closure strong_limit_power_below)
  moreover have "club_in \<kappa> {\<alpha>\<in>elts \<kappa>. ?p ` elts \<alpha> \<subseteq> elts \<alpha>}"
    by (rule closure_points_club[OF uncountable strong_limit_power_below[OF strong_limit]])
  ultimately show ?thesis by (simp cong: conj_cong)
qed

theorem mahlo_iff_stationary_regular:
  "mahlo_cardinal \<kappa> \<longleftrightarrow> stationary_in \<kappa> {\<alpha>\<in>elts \<kappa>. regular_cardinal \<alpha>}"
proof
  assume "mahlo_cardinal \<kappa>"
  then show "stationary_in \<kappa> {\<alpha>\<in>elts \<kappa>. regular_cardinal \<alpha>}"
    unfolding mahlo_cardinal_def stationary_in_def strongly_inaccessible_def by blast
next
  assume reg: "stationary_in \<kappa> {\<alpha>\<in>elts \<kappa>. regular_cardinal \<alpha>}"
  have "club_in \<kappa> (ordinal_tail \<kappa> \<omega>)"
    by (rule ordinal_tail_club[OF limit]) (simp add: Ord_mem_iff_lt ordinal uncountable)
  with inaccessible_strong_limits_club have "club_in \<kappa>
      ({\<alpha>\<in>elts \<kappa>. strong_limit_cardinal \<alpha>} \<inter> ordinal_tail \<kappa> \<omega>)"
    by (rule club_Int[OF uncountable])
  from stationary_Int_club[OF uncountable reg this] show "mahlo_cardinal \<kappa>"
    using inaccessible below_ordinal OrdmemD
    unfolding mahlo_cardinal_def strongly_inaccessible_def stationary_in_def by blast
qed

end

end
