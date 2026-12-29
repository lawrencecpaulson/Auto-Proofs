section \<open>Clubs and stationary sets at a regular uncountable cardinal\<close>
theory Clubs_and_Stationary_Sets
  imports Large_Cardinals
begin

context regular_infinite_cardinal
begin

lemma limit_closure_point_above:
  assumes "\<omega> < \<kappa>" "a \<in> elts \<kappa>"
    and maps: "\<And>x. x \<in> elts \<kappa> \<Longrightarrow> f x \<in> elts \<kappa>"
  shows "\<exists>d\<in>elts \<kappa>. a \<in> elts d \<and> Limit d \<and> f ` elts d \<subseteq> elts d"
proof -
  have "\<exists>y\<in>elts \<kappa>. x \<in> elts y \<and> f ` elts x \<subseteq> elts y" if "x \<in> elts \<kappa>" for x
  proof -
    obtain b where "b \<in> elts \<kappa>" "f ` elts x \<subseteq> elts b"
      by (rule bounded_image[OF below_smaller[OF \<open>x \<in> elts \<kappa>\<close>], where f=f]) (intro image_subsetI maps, use \<open>x \<in> elts \<kappa>\<close> ordinal in \<open>meson Ord_trans\<close>)
    obtain y where "y \<in> elts \<kappa>" "x \<in> elts y" "b \<in> elts y"
      using two_below_limit[OF limit \<open>x \<in> elts \<kappa>\<close> \<open>b \<in> elts \<kappa>\<close>] by blast
    then have "elts b \<subseteq> elts y" using below_ordinal by (meson Ord_trans subsetI)
    then show ?thesis using \<open>f ` elts x \<subseteq> elts b\<close> \<open>y \<in> elts \<kappa>\<close> \<open>x \<in> elts y\<close> by blast
  qed
  then obtain g where step: "\<And>x. x \<in> elts \<kappa> \<Longrightarrow> g x \<in> elts \<kappa> \<and> x \<in> elts (g x) \<and> f ` elts x \<subseteq> elts (g x)"
    by metis
  let ?s = "\<lambda>n. (g ^^ n) a"
  let ?d = "Sup (range ?s)"
  have below: "?s n \<in> elts \<kappa>" for n by (induction n) (use assms(2) step in auto)
  have inc: "?s n \<in> elts (?s (Suc n))" for n using step[OF below[of n]] by simp
  have sm: "small (range ?s)" by simp
  have incl: "elts (?s n) \<subseteq> elts ?d" for n
    using ZFC_in_HOL.Sup_upper[OF rangeI[of ?s n] sm] unfolding less_eq_V_def .
  have mem: "?s n \<in> elts ?d" for n by (rule subsetD[OF incl[of "Suc n"] inc])
  obtain b where "b \<in> elts \<kappa>" "range ?s \<subseteq> elts b"
    by (rule bounded_image[OF nat_lesspoll_elts[OF assms(1) cardinal], where f="?s"]) (use below in auto)
  then have "?d \<le> b" using below_ordinal unfolding less_eq_V_def by (blast intro: Ord_trans)
  moreover have ord: "Ord ?d" by (rule Ord_Sup) (use below below_ordinal in auto)
  ultimately have "?d \<in> elts \<kappa>" using \<open>b \<in> elts \<kappa>\<close> ordinal
    by (meson Ord_mem_iff_lt OrdmemD le_less_trans)
  have "a \<in> elts ?d" using mem[of 0] by simp
  have "succ x \<in> elts ?d" if "x \<in> elts ?d" for x
  proof -
    obtain n where "x \<in> elts (?s n)" using \<open>x \<in> elts ?d\<close> by auto
    then have "succ x \<le> ?s n" using below_ordinal[OF below[of n]] by (meson succ_le_iff Ord_in_Ord OrdmemD)
    with inc[of n] below_ordinal[OF below[of "Suc n"]] have "succ x \<in> elts (?s (Suc n))"
      using Ord_succ below_ordinal[OF below[of n]] \<open>x \<in> elts (?s n)\<close>
      by (meson Ord_in_Ord Ord_mem_iff_lt OrdmemD le_less_trans)
    then show ?thesis by (rule subsetD[OF incl[of "Suc n"]])
  qed
  then have "Limit ?d" using \<open>a \<in> elts ?d\<close> below_ordinal[OF \<open>?d \<in> elts \<kappa>\<close>]
    unfolding Limit_def by (metis mem_0_Ord elts_0 empty_iff)
  moreover have "f ` elts ?d \<subseteq> elts ?d"
  proof
    fix y assume "y \<in> f ` elts ?d"
    then obtain n where "y \<in> f ` elts (?s n)" by auto
    with step[OF below[of n]] have "y \<in> elts (?s (Suc n))" by auto
    then show "y \<in> elts ?d" by (rule subsetD[OF incl[of "Suc n"]])
  qed
  ultimately show ?thesis using \<open>?d \<in> elts \<kappa>\<close> \<open>a \<in> elts ?d\<close>
    by (intro bexI[of _ ?d]) simp_all
qed

lemma closed_limits_club:
  assumes "\<omega> < \<kappa>" and maps: "\<And>x. x \<in> elts \<kappa> \<Longrightarrow> f x \<in> elts \<kappa>"
  shows "club_in \<kappa> {d\<in>elts \<kappa>. Limit d \<and> f ` elts d \<subseteq> elts d}" (is "club_in _ ?C")
proof -
  have "unbounded_in \<kappa> ?C"
  proof (unfold unbounded_in_def, intro ballI)
    fix a assume "a \<in> elts \<kappa>"
    from limit_closure_point_above[where f=f, OF assms(1) this maps]
    show "\<exists>d\<in>?C. a \<in> elts d" by auto
  qed
  moreover have "f x \<in> elts d" if "d \<in> elts \<kappa>" "unbounded_in d (?C \<inter> elts d)" "x \<in> elts d" for d x
  proof -
    from that obtain b where "b \<in> elts d" "x \<in> elts b" "f ` elts b \<subseteq> elts b"
      unfolding unbounded_in_def by blast
    then show ?thesis using below_ordinal[OF that(1)] by (blast intro: Ord_trans)
  qed
  ultimately show ?thesis unfolding club_in_def by blast
qed

lemma club_small_intersection:
  assumes "\<omega> < \<kappa>" "I \<prec> elts \<kappa>" and clubs: "\<And>i. i \<in> I \<Longrightarrow> club_in \<kappa> (C i)"
  shows "club_in \<kappa> {d\<in>elts \<kappa>. \<forall>i\<in>I. d \<in> C i}" (is "club_in _ ?D")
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
  have in_C: "d \<in> C i" if "d \<in> elts \<kappa>" "Limit d" "f ` elts d \<subseteq> elts d" "i \<in> I" for d i
  proof -
    have "h i b \<in> C i \<inter> elts d \<and> b \<in> elts (h i b)" if "b \<in> elts d" for b
    proof -
      have "b \<in> elts \<kappa>" using \<open>d \<in> elts \<kappa>\<close> ordinal that by (meson Ord_trans)
      with bounds[of b] \<open>i \<in> I\<close> have "h i b \<in> elts (f b)" by blast
      moreover have "f b \<in> elts d" using \<open>f ` elts d \<subseteq> elts d\<close> that by blast
      ultimately show ?thesis using hit[OF \<open>i \<in> I\<close> \<open>b \<in> elts \<kappa>\<close>] below_ordinal[OF \<open>d \<in> elts \<kappa>\<close>]
        by (blast intro: Ord_trans)
    qed
    then have "unbounded_in d (C i \<inter> elts d)" unfolding unbounded_in_def by blast
    with clubs[OF \<open>i \<in> I\<close>] that show ?thesis unfolding club_in_def by blast
  qed
  have "unbounded_in \<kappa> ?D"
  proof (unfold unbounded_in_def, intro ballI)
    fix a assume "a \<in> elts \<kappa>"
    from limit_closure_point_above[where f=f, OF assms(1) this bounds[THEN conjunct1]]
    show "\<exists>d\<in>?D. a \<in> elts d" using in_C by blast
  qed
  moreover have "d \<in> C i" if "d \<in> elts \<kappa>" "Limit d" "unbounded_in d (?D \<inter> elts d)" "i \<in> I" for d i
  proof -
    have "unbounded_in d (C i \<inter> elts d)" using that(3,4) unfolding unbounded_in_def by blast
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
  have "club_in \<kappa> {d\<in>elts \<kappa>. \<forall>b. d \<in> ?F b}" using assms by auto
  moreover have "{d\<in>elts \<kappa>. \<forall>b. d \<in> ?F b} = C \<inter> D" using assms(2) unfolding club_in_def by auto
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

lemma diagonal_limit_point:
  assumes clubs: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> club_in \<kappa> (C i)"
    and "d \<in> elts \<kappa>" "Limit d"
    and step: "\<And>b. b \<in> elts d \<Longrightarrow> \<exists>y\<in>elts d. b \<in> elts y \<and> (\<forall>i\<in>elts b. y \<in> C i)"
    and "i \<in> elts d"
  shows "d \<in> C i"
proof -
  have "unbounded_in d (C i \<inter> elts d)"
  proof (unfold unbounded_in_def, intro ballI)
    fix x assume "x \<in> elts d"
    then obtain b where "b \<in> elts d" "x \<in> elts b" "i \<in> elts b" using two_below_limit[OF assms(3) _ assms(5)] by blast
    from step[OF \<open>b \<in> elts d\<close>] obtain y where "y \<in> elts d" "b \<in> elts y" "y \<in> C i"
      using \<open>i \<in> elts b\<close> by blast
    then have "x \<in> elts y" using \<open>x \<in> elts b\<close> assms(3) by (meson Limit_is_Ord Ord_in_Ord Ord_trans)
    with \<open>y \<in> C i\<close> \<open>y \<in> elts d\<close> show "\<exists>y\<in>C i \<inter> elts d. x \<in> elts y" by blast
  qed
  with clubs[OF Ord_trans[OF assms(5,2) ordinal]] assms(2,3) show ?thesis unfolding club_in_def by blast
qed

theorem club_diagonal_intersection:
  assumes "\<omega> < \<kappa>" and clubs: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> club_in \<kappa> (C i)"
  shows "club_in \<kappa> {d\<in>elts \<kappa>. \<forall>i\<in>elts d. d \<in> C i}" (is "club_in _ ?D")
proof -
  have "\<exists>y\<in>elts \<kappa>. b \<in> elts y \<and> (\<forall>i\<in>elts b. y \<in> C i)" if "b \<in> elts \<kappa>" for b
  proof -
    have "club_in \<kappa> {y\<in>elts \<kappa>. \<forall>i\<in>elts b. y \<in> C i}"
      by (rule club_small_intersection[OF assms(1) below_smaller[OF that]]) (use that ordinal clubs in \<open>meson Ord_trans\<close>)
    with that show ?thesis unfolding club_in_def unbounded_in_def by blast
  qed
  then obtain f where hit: "\<And>b. b \<in> elts \<kappa> \<Longrightarrow> f b \<in> elts \<kappa> \<and> b \<in> elts (f b) \<and> (\<forall>i\<in>elts b. f b \<in> C i)" by metis
  have "unbounded_in \<kappa> ?D"
  proof (unfold unbounded_in_def, intro ballI)
    fix a assume "a \<in> elts \<kappa>"
    from limit_closure_point_above[where f=f, OF assms(1) this hit[THEN conjunct1]]
    obtain d where d: "d \<in> elts \<kappa>" "a \<in> elts d" "Limit d" "f ` elts d \<subseteq> elts d" by blast
    have "d \<in> C i" if "i \<in> elts d" for i
    proof (rule diagonal_limit_point[OF clubs d(1,3) _ that])
      fix b assume "b \<in> elts d"
      with hit[OF Ord_trans[OF this d(1) ordinal]] d(4) show "\<exists>y\<in>elts d. b \<in> elts y \<and> (\<forall>i\<in>elts b. y \<in> C i)"
        by (intro bexI[of _ "f b"]) auto
    qed
    with d show "\<exists>d\<in>?D. a \<in> elts d" by blast
  qed
  moreover have "d \<in> C i" if d: "d \<in> elts \<kappa>" "Limit d" "unbounded_in d (?D \<inter> elts d)" and "i \<in> elts d" for d i
  proof (rule diagonal_limit_point[OF clubs d(1,2) _ \<open>i \<in> elts d\<close>])
    fix b assume "b \<in> elts d"
    then obtain y where "y \<in> ?D" "y \<in> elts d" "b \<in> elts y" using d(3) unfolding unbounded_in_def by blast
    then have "\<forall>i\<in>elts b. y \<in> C i" using ordinal by (blast intro: Ord_trans Ord_in_Ord)
    with \<open>y \<in> elts d\<close> \<open>b \<in> elts y\<close> show "\<exists>y\<in>elts d. b \<in> elts y \<and> (\<forall>i\<in>elts b. y \<in> C i)" by blast
  qed
  ultimately show ?thesis unfolding club_in_def by blast
qed

theorem pressing_down:
  assumes "\<omega> < \<kappa>" "stationary_in \<kappa> S"
    and regressive: "\<And>d. d \<in> S \<Longrightarrow> d \<noteq> 0 \<Longrightarrow> f d \<in> elts d"
  shows "\<exists>i\<in>elts \<kappa>. stationary_in \<kappa> {d\<in>S. f d = i}"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then obtain C where club: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> club_in \<kappa> (C i)"
    and disjoint: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> {d\<in>S. f d = i} \<inter> C i = {}"
    using assms(2) unfolding stationary_in_def by (simp add: subset_iff) metis
  have "club_in \<kappa> (ordinal_tail \<kappa> 0)"
    by (rule ordinal_tail_club[OF limit]) (use limit in \<open>simp add: Limit_def\<close>)
  from stationary_Int_club[OF assms(1,2) this] club_diagonal_intersection[where C=C, OF assms(1) club]
  obtain d where "d \<in> S" "0 \<in> elts d" "d \<in> elts \<kappa>" "\<forall>i\<in>elts d. d \<in> C i"
    unfolding stationary_in_def by blast
  have "d \<noteq> 0" using \<open>0 \<in> elts d\<close> by auto
  with \<open>d \<in> S\<close> have fd: "f d \<in> elts d" by (simp add: regressive)
  with \<open>\<forall>i\<in>elts d. d \<in> C i\<close> have "d \<in> C (f d)" by blast
  with \<open>d \<in> S\<close> disjoint[OF Ord_trans[OF fd \<open>d \<in> elts \<kappa>\<close> ordinal]] show False by blast
qed

end

theorem inaccessible_strong_limits_club:
  assumes "strongly_inaccessible k"
  shows "club_in k {a\<in>elts k. strong_limit_cardinal a}" (is "club_in _ ?S")
proof -
  interpret regular_infinite_cardinal k by unfold_locales (use assms in \<open>simp add: strongly_inaccessible_def\<close>)
  have big: "\<omega> < k" and strong: "strong_limit_cardinal k" using assms unfolding strongly_inaccessible_def by blast+
  let ?f = "\<lambda>b. vcard (VPow b)"
  have "unbounded_in k ?S"
  proof (unfold unbounded_in_def, intro ballI)
    fix a assume "a \<in> elts k"
    from limit_closure_point_above[where f="?f", OF big this strong_limit_power_below[OF strong]]
    obtain d where "d \<in> elts k" "a \<in> elts d" "?f ` elts d \<subseteq> elts d" by blast
    then have "strong_limit_cardinal d" by (intro strong_limit_of_power_closure below_ordinal) auto
    with \<open>d \<in> elts k\<close> \<open>a \<in> elts d\<close> show "\<exists>d\<in>?S. a \<in> elts d" by blast
  qed
  moreover have "strong_limit_cardinal d" if "d \<in> elts k" "unbounded_in d (?S \<inter> elts d)" for d
  proof (rule strong_limit_of_power_closure[OF below_ordinal[OF that(1)]])
    fix b assume "b \<in> elts d"
    with that(2) obtain a where "strong_limit_cardinal a" "a \<in> elts d" "b \<in> elts a"
      unfolding unbounded_in_def by blast
    then show "?f b \<in> elts d" using below_ordinal[OF that(1)] by (meson Ord_trans strong_limit_power_below)
  qed
  ultimately show ?thesis unfolding club_in_def by blast
qed

theorem mahlo_iff_stationary_regular:
  assumes "strongly_inaccessible k"
  shows "mahlo_cardinal k \<longleftrightarrow> stationary_in k {a\<in>elts k. regular_cardinal a}"
proof -
  interpret regular_infinite_cardinal k by unfold_locales (use assms in \<open>simp add: strongly_inaccessible_def\<close>)
  have big: "\<omega> < k" using assms by (simp add: strongly_inaccessible_def)
  show ?thesis
  proof
    assume "mahlo_cardinal k"
    then show "stationary_in k {a\<in>elts k. regular_cardinal a}"
      unfolding mahlo_cardinal_def stationary_in_def strongly_inaccessible_def by blast
  next
    assume reg: "stationary_in k {a\<in>elts k. regular_cardinal a}"
    have "club_in k (ordinal_tail k \<omega>)"
      by (rule ordinal_tail_club[OF limit]) (simp add: Ord_mem_iff_lt ordinal big)
    from stationary_Int_club[OF big stationary_Int_club[OF big reg inaccessible_strong_limits_club[OF assms]] this]
    have "stationary_in k {a\<in>elts k. strongly_inaccessible a}"
      unfolding strongly_inaccessible_def stationary_in_def using below_ordinal OrdmemD by blast
    with assms show "mahlo_cardinal k" unfolding mahlo_cardinal_def by blast
  qed
qed

end
