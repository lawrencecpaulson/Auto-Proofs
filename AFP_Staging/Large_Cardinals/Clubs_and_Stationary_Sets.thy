section \<open>Clubs and stationary sets at a regular uncountable cardinal\<close>
theory Clubs_and_Stationary_Sets
  imports Large_Cardinals
begin

context regular_infinite_cardinal
begin

lemma limit_closure_point_above:
  assumes "\<omega> < \<kappa>" "\<alpha> \<in> elts \<kappa>"
    and maps: "\<And>x. x \<in> elts \<kappa> \<Longrightarrow> f x \<in> elts \<kappa>"
  shows "\<exists>\<delta>\<in>elts \<kappa>. \<alpha> \<in> elts \<delta> \<and> Limit \<delta> \<and> f ` elts \<delta> \<subseteq> elts \<delta>"
proof -
  have "\<exists>y\<in>elts \<kappa>. x \<in> elts y \<and> f ` elts x \<subseteq> elts y" if "x \<in> elts \<kappa>" for x
  proof -
    obtain b where "b \<in> elts \<kappa>" "f ` elts x \<subseteq> elts b"
      by (rule bounded_image[OF below_smaller[OF \<open>x \<in> elts \<kappa>\<close>], where f=f])
         (intro image_subsetI maps, use \<open>x \<in> elts \<kappa>\<close> ordinal in \<open>meson Ord_trans\<close>)
    obtain y where "y \<in> elts \<kappa>" "x \<in> elts y" "b \<in> elts y"
      using two_below_limit[OF limit \<open>x \<in> elts \<kappa>\<close> \<open>b \<in> elts \<kappa>\<close>] by blast
    then have "elts b \<subseteq> elts y" using below_ordinal by (meson Ord_trans subsetI)
    then show ?thesis using \<open>f ` elts x \<subseteq> elts b\<close> \<open>y \<in> elts \<kappa>\<close> \<open>x \<in> elts y\<close> by blast
  qed
  then obtain g where step: "\<And>x. x \<in> elts \<kappa> \<Longrightarrow> g x \<in> elts \<kappa> \<and> x \<in> elts (g x) \<and> f ` elts x \<subseteq> elts (g x)"
    by metis
  let ?s = "\<lambda>n. (g ^^ n) \<alpha>"
  let ?\<delta> = "Sup (range ?s)"
  have below: "?s n \<in> elts \<kappa>" for n by (induction n) (use assms(2) step in auto)
  have inc: "?s n \<in> elts (?s (Suc n))" for n using step[OF below[of n]] by simp
  have incl: "elts (?s n) \<subseteq> elts ?\<delta>" for n by (auto intro!: exI[of _ n])
  have mem: "?s n \<in> elts ?\<delta>" for n using incl inc by blast
  obtain b where "b \<in> elts \<kappa>" "range ?s \<subseteq> elts b"
    by (rule bounded_image[OF nat_lesspoll_elts[OF assms(1) cardinal], where f="?s"]) (use below in auto)
  then have "?\<delta> \<le> b" using below_ordinal unfolding less_eq_V_def by (blast intro: Ord_trans)
  moreover have "Ord ?\<delta>" by (rule Ord_Sup) (use below below_ordinal in auto)
  ultimately have "?\<delta> \<in> elts \<kappa>" using \<open>b \<in> elts \<kappa>\<close> ordinal
    by (meson Ord_mem_iff_lt OrdmemD le_less_trans)
  have "\<alpha> \<in> elts ?\<delta>" using mem[of 0] by simp
  have "succ x \<in> elts ?\<delta>" if "x \<in> elts ?\<delta>" for x
  proof -
    obtain n where "x \<in> elts (?s n)" using \<open>x \<in> elts ?\<delta>\<close> by auto
    then have "succ x \<le> ?s n" using below_ordinal[OF below[of n]] by (meson succ_le_iff Ord_in_Ord OrdmemD)
    with inc[of n] below_ordinal[OF below[of "Suc n"]] have "succ x \<in> elts (?s (Suc n))"
      using Ord_succ below_ordinal[OF below[of n]] \<open>x \<in> elts (?s n)\<close>
      by (meson Ord_in_Ord Ord_mem_iff_lt OrdmemD le_less_trans)
    then show ?thesis by (rule subsetD[OF incl])
  qed
  then have "Limit ?\<delta>" using \<open>\<alpha> \<in> elts ?\<delta>\<close> \<open>Ord ?\<delta>\<close>
    unfolding Limit_def by (metis mem_0_Ord elts_0 empty_iff)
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

lemma closed_limits_club:
  assumes "\<omega> < \<kappa>" and maps: "\<And>x. x \<in> elts \<kappa> \<Longrightarrow> f x \<in> elts \<kappa>"
  shows "club_in \<kappa> {\<delta>\<in>elts \<kappa>. Limit \<delta> \<and> f ` elts \<delta> \<subseteq> elts \<delta>}" (is "club_in _ ?C")
proof -
  have "unbounded_in \<kappa> ?C"
  proof (unfold unbounded_in_def, intro ballI)
    fix \<alpha> assume "\<alpha> \<in> elts \<kappa>"
    from limit_closure_point_above[where f=f, OF assms(1) this maps]
    show "\<exists>\<delta>\<in>?C. \<alpha> \<in> elts \<delta>" by auto
  qed
  moreover have "f x \<in> elts \<delta>" if "\<delta> \<in> elts \<kappa>" "unbounded_in \<delta> (?C \<inter> elts \<delta>)" "x \<in> elts \<delta>" for \<delta> x
  proof -
    from that obtain b where "b \<in> elts \<delta>" "x \<in> elts b" "f ` elts b \<subseteq> elts b"
      unfolding unbounded_in_def by blast
    then show ?thesis using below_ordinal[OF that(1)] by (blast intro: Ord_trans)
  qed
  ultimately show ?thesis unfolding club_in_def by blast
qed

subsection \<open>Intersections of clubs\<close>

lemma club_small_intersection:
  assumes "\<omega> < \<kappa>" "I \<prec> elts \<kappa>" and clubs: "\<And>i. i \<in> I \<Longrightarrow> club_in \<kappa> (C i)"
  shows "club_in \<kappa> {\<delta>\<in>elts \<kappa>. \<forall>i\<in>I. \<delta> \<in> C i}" (is "club_in _ ?D")
proof -
  obtain h where hit: "\<And>i b. i \<in> I \<Longrightarrow> b \<in> elts \<kappa> \<Longrightarrow> h i b \<in> C i \<and> b \<in> elts (h i b)"
    using clubs unfolding club_in_def unbounded_in_def by metis
  have "\<exists>y\<in>elts \<kappa>. \<forall>i\<in>I. h i b \<in> elts y" if "b \<in> elts \<kappa>" for b
  proof -
    have "(\<lambda>i. h i b) ` I \<subseteq> elts \<kappa>" using hit[OF _ that] clubs unfolding club_in_def by blast
    then obtain y where "y \<in> elts \<kappa>" "(\<lambda>i. h i b) ` I \<subseteq> elts y"
      by (rule bounded_image[OF assms(2)])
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
    from limit_closure_point_above[where f=f, OF assms(1) this bounds[THEN conjunct1]]
    show "\<exists>\<delta>\<in>?D. \<alpha> \<in> elts \<delta>" using in_C by blast
  qed
  moreover have "\<delta> \<in> C i" if "\<delta> \<in> elts \<kappa>" "Limit \<delta>" "unbounded_in \<delta> (?D \<inter> elts \<delta>)" "i \<in> I" for \<delta> i
  proof -
    have "unbounded_in \<delta> (C i \<inter> elts \<delta>)" using that(3,4) unfolding unbounded_in_def by blast
    with clubs[OF that(4)] that(1,2) show ?thesis unfolding club_in_def by blast
  qed
  ultimately show ?thesis unfolding club_in_def by blast
qed

lemma club_Int:
  assumes "\<omega> < \<kappa>" "club_in \<kappa> C" "club_in \<kappa> D"
  shows "club_in \<kappa> (C \<inter> D)"
proof -
  let ?F = "\<lambda>b. if b then C else D"
  have "(UNIV :: bool set) \<prec> elts \<kappa>" using infinite_cardinal
    by (simp add: InfCard_iff finite_lesspoll_infinite)
  from club_small_intersection[OF assms(1) this, where C="?F"]
  have "club_in \<kappa> {\<delta>\<in>elts \<kappa>. \<forall>b. \<delta> \<in> ?F b}" using assms by auto
  moreover have "{\<delta>\<in>elts \<kappa>. \<forall>b. \<delta> \<in> ?F b} = C \<inter> D" using assms(2) unfolding club_in_def by auto
  ultimately show ?thesis by simp
qed

lemma stationary_Int_club:
  assumes "\<omega> < \<kappa>" "stationary_in \<kappa> S" "club_in \<kappa> C"
  shows "stationary_in \<kappa> (S \<inter> C)"
proof -
  have "(S \<inter> C) \<inter> D \<noteq> {}" if "club_in \<kappa> D" for D
    using assms(2) club_Int[OF assms(1,3) that] unfolding stationary_in_def by blast
  with assms(2) show ?thesis unfolding stationary_in_def by blast
qed

theorem club_diagonal_intersection:
  assumes "\<omega> < \<kappa>" and clubs: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> club_in \<kappa> (C i)"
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
      then obtain b where "b \<in> elts \<delta>" "x \<in> elts b" "i \<in> elts b" using two_below_limit[OF \<open>Limit \<delta>\<close> _ \<open>i \<in> elts \<delta>\<close>] by blast
      from step[OF \<open>b \<in> elts \<delta>\<close>] obtain y where "y \<in> elts \<delta>" "b \<in> elts y" "y \<in> C i"
        using \<open>i \<in> elts b\<close> by blast
      then have "x \<in> elts y" using \<open>x \<in> elts b\<close> \<open>Limit \<delta>\<close> by (meson Limit_is_Ord Ord_in_Ord Ord_trans)
      with \<open>y \<in> C i\<close> \<open>y \<in> elts \<delta>\<close> show "\<exists>y\<in>C i \<inter> elts \<delta>. x \<in> elts y" by blast
    qed
    with clubs[OF Ord_trans[OF \<open>i \<in> elts \<delta>\<close> \<open>\<delta> \<in> elts \<kappa>\<close> ordinal]] \<open>\<delta> \<in> elts \<kappa>\<close> \<open>Limit \<delta>\<close> show ?thesis unfolding club_in_def by blast
  qed
  have "\<exists>y\<in>elts \<kappa>. b \<in> elts y \<and> (\<forall>i\<in>elts b. y \<in> C i)" if "b \<in> elts \<kappa>" for b
  proof -
    have "club_in \<kappa> {y\<in>elts \<kappa>. \<forall>i\<in>elts b. y \<in> C i}"
      by (rule club_small_intersection[OF assms(1) below_smaller[OF that]]) (use that ordinal clubs in \<open>meson Ord_trans\<close>)
    with that show ?thesis unfolding club_in_def unbounded_in_def by blast
  qed
  then obtain f where hit: "\<And>b. b \<in> elts \<kappa> \<Longrightarrow> f b \<in> elts \<kappa> \<and> b \<in> elts (f b) \<and> (\<forall>i\<in>elts b. f b \<in> C i)" by metis
  have "unbounded_in \<kappa> ?D"
  proof (unfold unbounded_in_def, intro ballI)
    fix \<alpha> assume "\<alpha> \<in> elts \<kappa>"
    from limit_closure_point_above[where f=f, OF assms(1) this hit[THEN conjunct1]]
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
    then obtain y where "y \<in> ?D" "y \<in> elts \<delta>" "b \<in> elts y" using unbounded unfolding unbounded_in_def by blast
    then have "\<forall>i\<in>elts b. y \<in> C i" using ordinal by (blast intro: Ord_trans Ord_in_Ord)
    with \<open>y \<in> elts \<delta>\<close> \<open>b \<in> elts y\<close> show "\<exists>y\<in>elts \<delta>. b \<in> elts y \<and> (\<forall>i\<in>elts b. y \<in> C i)" by blast
  qed
  ultimately show ?thesis unfolding club_in_def by blast
qed

subsection \<open>Fodor's pressing-down lemma\<close>

theorem pressing_down:
  assumes "\<omega> < \<kappa>" "stationary_in \<kappa> S"
    and regressive: "\<And>\<delta>. \<delta> \<in> S \<Longrightarrow> \<delta> \<noteq> 0 \<Longrightarrow> f \<delta> \<in> elts \<delta>"
  shows "\<exists>i\<in>elts \<kappa>. stationary_in \<kappa> {\<delta>\<in>S. f \<delta> = i}"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then obtain C where club: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> club_in \<kappa> (C i)"
    and disjoint: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> {\<delta>\<in>S. f \<delta> = i} \<inter> C i = {}"
    using assms(2) unfolding stationary_in_def by (simp add: subset_iff) metis
  have "club_in \<kappa> (ordinal_tail \<kappa> 0)"
    by (rule ordinal_tail_club[OF limit]) (use limit in \<open>simp add: Limit_def\<close>)
  from stationary_Int_club[OF assms(1,2) this] club_diagonal_intersection[where C=C, OF assms(1) club]
  obtain \<delta> where "\<delta> \<in> S" "0 \<in> elts \<delta>" "\<delta> \<in> elts \<kappa>" "\<forall>i\<in>elts \<delta>. \<delta> \<in> C i"
    unfolding stationary_in_def by blast
  have "\<delta> \<noteq> 0" using \<open>0 \<in> elts \<delta>\<close> by auto
  with \<open>\<delta> \<in> S\<close> have "f \<delta> \<in> elts \<delta>" by (simp add: regressive)
  with \<open>\<forall>i\<in>elts \<delta>. \<delta> \<in> C i\<close> have "\<delta> \<in> C (f \<delta>)" by blast
  with \<open>\<delta> \<in> S\<close> disjoint[OF Ord_trans[OF \<open>f \<delta> \<in> elts \<delta>\<close> \<open>\<delta> \<in> elts \<kappa>\<close> ordinal]] show False by blast
qed

end

subsection \<open>Mahlo cardinals\<close>

theorem inaccessible_strong_limits_club:
  assumes "strongly_inaccessible \<kappa>"
  shows "club_in \<kappa> {\<alpha>\<in>elts \<kappa>. strong_limit_cardinal \<alpha>}" (is "club_in _ ?S")
proof -
  interpret regular_infinite_cardinal \<kappa> by unfold_locales (use assms in \<open>simp add: strongly_inaccessible_def\<close>)
  have big: "\<omega> < \<kappa>" and strong: "strong_limit_cardinal \<kappa>" using assms unfolding strongly_inaccessible_def by blast+
  let ?f = "\<lambda>b. vcard (VPow b)"
  have "unbounded_in \<kappa> ?S"
  proof (unfold unbounded_in_def, intro ballI)
    fix \<alpha> assume "\<alpha> \<in> elts \<kappa>"
    from limit_closure_point_above[where f="?f", OF big this strong_limit_power_below[OF strong]]
    obtain \<delta> where "\<delta> \<in> elts \<kappa>" "\<alpha> \<in> elts \<delta>" "?f ` elts \<delta> \<subseteq> elts \<delta>" by blast
    then have "strong_limit_cardinal \<delta>" by (intro strong_limit_of_power_closure below_ordinal) auto
    with \<open>\<delta> \<in> elts \<kappa>\<close> \<open>\<alpha> \<in> elts \<delta>\<close> show "\<exists>\<delta>\<in>?S. \<alpha> \<in> elts \<delta>" by blast
  qed
  moreover have "strong_limit_cardinal \<delta>" if "\<delta> \<in> elts \<kappa>" "unbounded_in \<delta> (?S \<inter> elts \<delta>)" for \<delta>
  proof (rule strong_limit_of_power_closure[OF below_ordinal[OF that(1)]])
    fix b assume "b \<in> elts \<delta>"
    with that(2) obtain \<alpha> where "strong_limit_cardinal \<alpha>" "\<alpha> \<in> elts \<delta>" "b \<in> elts \<alpha>"
      unfolding unbounded_in_def by blast
    then show "?f b \<in> elts \<delta>" using below_ordinal[OF that(1)] by (meson Ord_trans strong_limit_power_below)
  qed
  ultimately show ?thesis unfolding club_in_def by blast
qed

theorem mahlo_iff_stationary_regular:
  assumes "strongly_inaccessible \<kappa>"
  shows "mahlo_cardinal \<kappa> \<longleftrightarrow> stationary_in \<kappa> {\<alpha>\<in>elts \<kappa>. regular_cardinal \<alpha>}"
proof -
  interpret regular_infinite_cardinal \<kappa> by unfold_locales (use assms in \<open>simp add: strongly_inaccessible_def\<close>)
  have big: "\<omega> < \<kappa>" using assms by (simp add: strongly_inaccessible_def)
  show ?thesis
  proof
    assume "mahlo_cardinal \<kappa>"
    then show "stationary_in \<kappa> {\<alpha>\<in>elts \<kappa>. regular_cardinal \<alpha>}"
      unfolding mahlo_cardinal_def stationary_in_def strongly_inaccessible_def by blast
  next
    assume reg: "stationary_in \<kappa> {\<alpha>\<in>elts \<kappa>. regular_cardinal \<alpha>}"
    have "club_in \<kappa> (ordinal_tail \<kappa> \<omega>)"
      by (rule ordinal_tail_club[OF limit]) (simp add: Ord_mem_iff_lt ordinal big)
    from stationary_Int_club[OF big stationary_Int_club[OF big reg inaccessible_strong_limits_club[OF assms]] this]
    have "stationary_in \<kappa> {\<alpha>\<in>elts \<kappa>. strongly_inaccessible \<alpha>}"
      unfolding strongly_inaccessible_def stationary_in_def using below_ordinal OrdmemD by blast
    with assms show "mahlo_cardinal \<kappa>" unfolding mahlo_cardinal_def by blast
  qed
qed

end
