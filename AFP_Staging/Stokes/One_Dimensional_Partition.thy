theory One_Dimensional_Partition
  imports One_Dimensional_Manifold
    "HOL-Analysis.Higher_Differentiability_Multi"
    Smooth_Cutoff
begin

context oriented_C1_halfline_atlas
begin

definition chartwise_C1_scalar :: "('a \<Rightarrow> real) \<Rightarrow> bool"
  where "chartwise_C1_scalar \<rho> \<longleftrightarrow> (\<forall>j\<in>I. \<forall>x\<in>C j. \<exists>U F. Ck_on 1 F U \<and>
    x \<in> U \<and> (\<forall>y\<in>U \<inter> C j. F y = \<rho> (from_chart j y)))"

lemma chartwise_C1_scalar_const:
  "chartwise_C1_scalar (\<lambda>_. c)"
  unfolding chartwise_C1_scalar_def
  by (intro ballI exI[where x=UNIV] exI[where x="\<lambda>_. c"])
     (auto intro: Ck_on_const)

lemma chartwise_C1_scalar_binary:
  fixes h :: "real \<Rightarrow> real \<Rightarrow> real"
  assumes a: "chartwise_C1_scalar a"
    and b: "chartwise_C1_scalar b"
    and closure: "\<And>U (F :: real \<Rightarrow> real) G. Ck_on 1 F U \<Longrightarrow>
        Ck_on 1 G U \<Longrightarrow> Ck_on 1 (\<lambda>y. h (F y) (G y)) U"
  shows "chartwise_C1_scalar (\<lambda>p. h (a p) (b p))"
proof -
  have A: "chartwise_C1_scalar_on I C from_chart a"
    using a by (simp add: chartwise_C1_scalar_def chartwise_C1_scalar_on_def)
  have B: "chartwise_C1_scalar_on I C from_chart b"
    using b by (simp add: chartwise_C1_scalar_def chartwise_C1_scalar_on_def)
  have "chartwise_C1_scalar_on I C from_chart (\<lambda>p. h (a p) (b p))"
    by (rule chartwise_C1_scalar_on_binary[OF A B closure])
  then show ?thesis
    by (simp add: chartwise_C1_scalar_def chartwise_C1_scalar_on_def)
qed

lemma chartwise_C1_scalar_add:
  assumes "chartwise_C1_scalar a"
    and "chartwise_C1_scalar b"
  shows "chartwise_C1_scalar (\<lambda>p. a p + b p)"
  by (rule chartwise_C1_scalar_binary[OF assms]) (rule Ck_on_add; assumption)

lemma chartwise_C1_scalar_sub:
  assumes "chartwise_C1_scalar a"
    and "chartwise_C1_scalar b"
  shows "chartwise_C1_scalar (\<lambda>p. a p - b p)"
  by (rule chartwise_C1_scalar_binary[OF assms]) (rule Ck_on_sub; assumption)

lemma chartwise_C1_scalar_mult:
  assumes "chartwise_C1_scalar a"
    and "chartwise_C1_scalar b"
  shows "chartwise_C1_scalar (\<lambda>p. a p * b p)"
  by (rule chartwise_C1_scalar_binary[OF assms]) (rule Ck_on_mult; assumption)

interpretation scalar_partition: scalar_partition_algebra chartwise_C1_scalar
  by unfold_locales
    (auto intro: chartwise_C1_scalar_const chartwise_C1_scalar_sub
      chartwise_C1_scalar_mult)

lemma chartwise_C1_scalar_of_local_cutoff:
  assumes "i \<in> I"
    and smooth: "Ck_on 1 g UNIV"
    and \<rho>: "\<And>p. \<rho> p = (if p \<in> D i then g (to_chart i p) else 0)"
    and "closed L"
    and "L \<subseteq> D i"
    and support: "{p\<in>M. \<rho> p \<noteq> 0} \<subseteq> L"
  shows "chartwise_C1_scalar \<rho>"
proof (unfold chartwise_C1_scalar_def, intro ballI)
  fix j x
  assume j: "j \<in> I" and "x \<in> C j"
  let ?p = "from_chart j x"
  show "\<exists>U F. Ck_on 1 F U \<and> x \<in> U \<and> (\<forall>y\<in>U \<inter> C j. F y = \<rho> (from_chart j y))"
  proof (cases "?p \<in> D i")
    case True
    have "x \<in> overlap j i"
      using \<open>x \<in> C j\<close> True
      by (simp add: overlap_preimage[OF j])
    obtain U F where "open U" "x \<in> U"
      and smooth_F: "Ck_on 1 F U"
      and transition_eq: "\<And>y. y \<in> U \<inter> overlap j i \<Longrightarrow> F y = transition j i y"
      using local_transition_C1[OF j \<open>i \<in> I\<close> \<open>x \<in> overlap j i\<close>] by blast
    obtain W where "open W"
      and overlap_W: "overlap j i = C j \<inter> W"
      using overlap_open[OF j \<open>i \<in> I\<close>]
      by (auto simp: openin_open)
    have "x \<in> W"
      using overlap_W \<open>x \<in> overlap j i\<close> by auto
    let ?V = "U \<inter> W"
    have "open ?V"
      by (rule open_Int[OF \<open>open U\<close> \<open>open W\<close>])
    have "x \<in> ?V"
      using \<open>x \<in> U\<close> \<open>x \<in> W\<close> by simp
    have F1: "Ck_on 1 F ?V"
      by (rule Ck_on_subset[OF smooth_F \<open>open ?V\<close>]) auto
    have gF: "Ck_on 1 (\<lambda>y. g (F y)) ?V"
      by (rule Ck_on_compose[OF smooth F1]) auto
    have eq: "g (F y) = \<rho> (from_chart j y)" if "y \<in> ?V \<inter> C j" for y
    proof -
      have "y \<in> overlap j i"
        using that overlap_W by auto
      then have trans: "F y = to_chart i (from_chart j y)"
        using transition_eq[of y] that
        by (simp add: transition_def)
      have "from_chart j y \<in> D i"
        using \<open>y \<in> overlap j i\<close> overlap_preimage[OF j] by auto
      with trans show ?thesis
        by (simp add: \<rho>)
    qed
    show ?thesis
      by (rule exI[where x="?V"], rule exI[where x="\<lambda>y. g (F y)"])
         (use gF \<open>x \<in> ?V\<close> eq in auto)
  next
    case False
    have "?p \<notin> L"
      using \<open>L \<subseteq> D i\<close> False by auto
    have "continuous_on (C j) (from_chart j)"
      by (rule homeomorphism_cont2[OF halfline_chart.homeo[OF chart[OF j]]])
    with \<open>closed L\<close> have "openin (top_of_set (C j)) (C j \<inter> (from_chart j) -` (-L))"
      by (simp only: continuous_openin_preimage_eq open_Compl)
    then obtain W where "open W"
      and overlap_W: "C j \<inter> (from_chart j) -` (-L) = C j \<inter> W"
      by (auto simp: openin_open)
    have "x \<in> W"
      using overlap_W \<open>x \<in> C j\<close> \<open>?p \<notin> L\<close> by auto
    have zero: "\<rho> (from_chart j y) = 0" if "y \<in> W \<inter> C j" for y
    proof -
      have "from_chart j y \<notin> L"
        using overlap_W that by auto
      moreover have "from_chart j y \<in> M"
        using halfline_chart.inverse_image
          [OF chart[OF j]] that
          domain_subset_carrier[OF j]
        by auto
      ultimately show ?thesis using support by auto
    qed
    have const: "Ck_on 1 (\<lambda>_. 0::real) W"
      by (rule Ck_on_const[OF \<open>open W\<close>])
    show ?thesis
      by (rule exI[where x=W], rule exI[where x="\<lambda>_. 0::real"])
         (use const \<open>x \<in> W\<close> zero in auto)
  qed
qed

lemma continuous_on_M_of_local_cutoff:
  assumes i: "i \<in> I"
    and smooth: "Ck_on 1 g UNIV"
    and \<rho>: "\<And>p. \<rho> p = (if p \<in> D i then g (to_chart i p) else 0)"
    and "closed L"
    and "L \<subseteq> D i"
    and support: "{p\<in>M. \<rho> p \<noteq> 0} \<subseteq> L"
  shows "continuous_on M \<rho>"
proof -
  let ?T = "M - L"
  have "D i \<subseteq> M"
    by (rule domain_subset_carrier[OF i])
  with \<open>L \<subseteq> D i\<close> have coverM: "D i \<union> ?T = M"
    by auto
  have openD: "openin (top_of_set M) (D i)"
    by (rule halfline_chart.open_D[OF chart[OF i]])
  have openT: "openin (top_of_set M) ?T"
    using \<open>closed L\<close>
    by (auto simp: openin_open)
  have g_cont: "continuous_on UNIV g"
    by (rule Ck_on_imp_continuous_on[OF smooth])
  have to_cont: "continuous_on (D i) (to_chart i)"
    by (rule homeomorphism_cont1[OF halfline_chart.homeo[OF chart[OF i]]])
  have "continuous_on (D i) (\<lambda>p. g (to_chart i p))"
    by (rule continuous_on_compose2[OF g_cont to_cont]) auto
  then have contD: "continuous_on (D i) \<rho>"
    by (simp add: \<rho>)
  have zeroT: "\<rho> p = 0" if "p \<in> ?T" for p
    using support that by auto
  have contT: "continuous_on ?T \<rho>"
    by (rule continuous_on_eq[where f="\<lambda>_. 0"])
       (use zeroT in \<open>auto intro: continuous_intros\<close>)
  have "continuous_on (D i \<union> ?T) \<rho>"
    by (rule continuous_on_Un_local_open)
       (use openD openT contD contT coverM in auto)
  then show ?thesis
    using coverM by simp
qed


lemma carrier_single_chart_smooth_cutoff_data:
  assumes i: "i \<in> I" and "compact K"
    and Kchart: "K \<subseteq> D i"
  obtains \<rho> :: "'a \<Rightarrow> real"
    and L :: "'a set"
    and g :: "real \<Rightarrow> real"
  where "Ck_on k g UNIV"
    "\<And>p. \<rho> p = (if p \<in> D i then g (to_chart i p) else 0)"
    "compact L"
    "L \<subseteq> D i"
    "{p\<in>M. \<rho> p \<noteq> 0} \<subseteq> L"
    "\<And>p. p \<in> K \<Longrightarrow> \<rho> p = 1"
    "\<And>p. 0 \<le> \<rho> p"
    "\<And>p. \<rho> p \<le> 1"
proof -
  have homeo: "homeomorphism (D i) (C i) (to_chart i) (from_chart i)"
    by (rule halfline_chart.homeo[OF chart[OF i]])
  then have to_cont: "continuous_on (D i) (to_chart i)"
    by (rule homeomorphism_cont1)
  have Qcompact: "compact (to_chart i ` K)"
    by (rule compact_continuous_image)
       (use to_cont \<open>compact K\<close> Kchart in
        \<open>auto intro: continuous_on_subset\<close>)
  obtain U where "open U"
    and Ci: "C i = {0..} \<inter> U"
    using halfline_chart.open_C[OF chart[OF i]]
    by (auto simp: openin_open)
  have KU: "to_chart i ` K \<subseteq> U"
    using halfline_chart.chart_image[OF chart[OF i]]
      Kchart Ci by auto
  show thesis
  proof (rule euclidean_smooth_compact_cutoff[OF Qcompact \<open>open U\<close> KU])
    fix g :: "real \<Rightarrow> real"
      and T :: "(real) set"
    assume smooth: "Ck_on k g UNIV"
      and "compact T"
      and "T \<subseteq> U"
      and gT: "{x. g x \<noteq> 0} \<subseteq> T"
      and one: "\<And>x. x \<in> to_chart i ` K \<Longrightarrow> g x = 1"
      and nonneg: "\<And>x. 0 \<le> g x"
      and le_one: "\<And>x. g x \<le> 1"
    let ?S = "T \<inter> {0..}"
    let ?L = "from_chart i ` ?S"
    let ?\<rho> = "\<lambda>p. if p \<in> D i then g (to_chart i p) else 0"
    have "compact ?S"
      by (rule compact_Int_closed[OF \<open>compact T\<close> closed_atLeast])
    have "?S \<subseteq> C i"
      using \<open>T \<subseteq> U\<close> Ci by auto
    have from_cont: "continuous_on (C i) (from_chart i)"
      by (rule homeomorphism_cont2[OF homeo])
    have "compact ?L"
      by (rule compact_continuous_image)
         (use from_cont \<open>compact ?S\<close> \<open>?S \<subseteq> C i\<close> in
          \<open>auto intro: continuous_on_subset\<close>)
    have "?L \<subseteq> D i"
      using halfline_chart.inverse_image[OF chart[OF i]]
        \<open>?S \<subseteq> C i\<close> by auto
    have support: "{p\<in>M. ?\<rho> p \<noteq> 0} \<subseteq> ?L"
    proof
      fix p
      assume p: "p \<in> {p\<in>M. ?\<rho> p \<noteq> 0}"
      then have "p \<in> D i"
        by (auto split: if_splits)
      then have "to_chart i p \<in> C i"
        using halfline_chart.chart_image
          [OF chart[OF i]] by auto
      with p \<open>p \<in> D i\<close> gT Ci have "to_chart i p \<in> ?S"
        by auto
      then have "from_chart i (to_chart i p) \<in> ?L"
        by (rule imageI)
      then show "p \<in> ?L"
        using halfline_chart.to_from
          [OF chart[OF i] \<open>p \<in> D i\<close>] by simp
    qed
    have oneK: "?\<rho> p = 1" if "p \<in> K" for p
      using one[of "to_chart i p"] Kchart that by auto
    have nonneg_\<rho>: "0 \<le> ?\<rho> p" for p
      using nonneg[of "to_chart i p"] by auto
    have le_one_\<rho>: "?\<rho> p \<le> 1" for p
      using le_one[of "to_chart i p"] by auto
    show thesis
      by (rule that[where \<rho>="?\<rho>" and L="?L" and g=g])
         (use smooth \<open>compact ?L\<close> \<open>?L \<subseteq> D i\<close> support oneK
           nonneg_\<rho> le_one_\<rho> in auto)
  qed
qed

lemma carrier_single_chart_C1_cutoff:
  assumes "i \<in> I" and "compact K"
    and "K \<subseteq> D i"
  obtains \<rho> :: "'a \<Rightarrow> real" and L where
    "continuous_on M \<rho>"
    "chartwise_C1_scalar \<rho>"
    "compact L"
    "L \<subseteq> D i"
    "{p\<in>M. \<rho> p \<noteq> 0} \<subseteq> L"
    "\<And>p. p \<in> K \<Longrightarrow> \<rho> p = 1"
    "\<And>p. 0 \<le> \<rho> p"
    "\<And>p. \<rho> p \<le> 1"
proof -
  show thesis
  proof (rule carrier_single_chart_smooth_cutoff_data
      [where k=1, OF assms])
    fix \<rho> :: "'a \<Rightarrow> real"
      and L :: "'a set"
      and g :: "real \<Rightarrow> real"
    assume smooth: "Ck_on 1 g UNIV"
      and \<rho>: "\<And>p. \<rho> p = (if p \<in> D i then g (to_chart i p) else 0)"
      and "compact L"
      and LD: "L \<subseteq> D i"
      and support: "{p\<in>M. \<rho> p \<noteq> 0} \<subseteq> L"
      and one: "\<And>p. p \<in> K \<Longrightarrow> \<rho> p = 1"
      and nonneg: "\<And>p. 0 \<le> \<rho> p"
      and le_one: "\<And>p. \<rho> p \<le> 1"
    have "closed L"
      by (rule compact_imp_closed[OF \<open>compact L\<close>])
    have cont: "continuous_on M \<rho>"
      by (rule continuous_on_M_of_local_cutoff
        [OF \<open>i \<in> I\<close> smooth \<rho> \<open>closed L\<close> LD support])
    have C1: "chartwise_C1_scalar \<rho>"
      by (rule chartwise_C1_scalar_of_local_cutoff
        [OF \<open>i \<in> I\<close> smooth \<rho> \<open>closed L\<close> LD support])
    show thesis
      by (rule that[where \<rho>=\<rho> and L=L])
         (use cont C1 \<open>compact L\<close> LD support one
           nonneg le_one in auto)
  qed
qed

text \<open>A chartwise partition consists of finitely many chart-supported
scalar functions which sum to one on the chosen set.\<close>

definition chartwise_C1_partition where
  "chartwise_C1_partition K \<phi> F \<longleftrightarrow> finite F \<and> F \<subseteq> I \<and>
    (\<forall>p\<in>K. (\<Sum>i\<in>F. \<phi> i p) = 1) \<and> (\<forall>i\<in>F. continuous_on M (\<phi> i)) \<and>
    (\<forall>i\<in>F. chartwise_C1_scalar (\<phi> i)) \<and> (\<forall>i\<in>F. \<exists>L. closed L \<and>
      {p\<in>M. \<phi> i p \<noteq> 0} \<subseteq> L \<and> L \<subseteq> D i) \<and> (\<forall>i\<in>F. \<forall>p. 0 \<le> \<phi> i p \<and> \<phi> i p \<le> 1)"

theorem compact_C1_partition_exists:
  assumes "compact K"
    and "K \<subseteq> M"
  shows "\<exists>\<phi> F. chartwise_C1_partition K \<phi> F"
proof -
  have compactin: "compactin (top_of_set M) K"
    using assms by (simp add: compactin_subtopology)
  have coverK: "K \<subseteq> (\<Union>i\<in>I. D i)"
    using \<open>K \<subseteq> M\<close> cover by auto
  have openD: "openin (top_of_set M) (D i)" if "i \<in> I" for i
    by (rule halfline_chart.open_D[OF chart[OF that]])
  obtain F Q where F: "finite F" "F \<subseteq> I"
    and coverQ: "K \<subseteq> (\<Union>i\<in>F. Q i)"
    and compactQ: "\<And>i. i \<in> F \<Longrightarrow> compactin (top_of_set M) (Q i)"
    and QD: "\<And>i. i \<in> F \<Longrightarrow> Q i \<subseteq> D i"
    using finite_compact_chart_refinement
      [OF carrier_locally_compact Hausdorff_space_top_of_set
        compactin coverK openD]
    by blast
  have cutoff: "\<exists>r L. continuous_on M r \<and>
      chartwise_C1_scalar r \<and> closed L \<and> {p\<in>M. r p \<noteq> (0::real)} \<subseteq> L \<and>
      L \<subseteq> D i \<and> (\<forall>p\<in>Q i. r p = 1) \<and> (\<forall>p. 0 \<le> r p \<and> r p \<le> 1)"
    if "i \<in> F" for i
  proof -
    have "i \<in> I"
      using \<open>F \<subseteq> I\<close> that by auto
    have "compact (Q i)"
      using compactQ[OF that]
      by (simp add: compactin_subtopology)
    show ?thesis
    proof (rule carrier_single_chart_C1_cutoff
        [OF \<open>i \<in> I\<close> \<open>compact (Q i)\<close> QD[OF that]])
      fix r :: "'a \<Rightarrow> real" and L :: "'a set"
      assume cont: "continuous_on M r"
        and C1: "chartwise_C1_scalar r"
        and "compact L"
        and "L \<subseteq> D i"
        and nonzero: "{p\<in>M. r p \<noteq> 0} \<subseteq> L"
        and one: "\<And>p. p \<in> Q i \<Longrightarrow> r p = 1"
        and nonneg: "\<And>p. 0 \<le> r p"
        and le_one: "\<And>p. r p \<le> 1"
      have "closed L"
        by (rule compact_imp_closed[OF \<open>compact L\<close>])
      show ?thesis
        apply (rule exI[where x=r])
        apply (rule exI[where x=L])
        using cont C1 \<open>closed L\<close> \<open>L \<subseteq> D i\<close> nonzero one
          nonneg le_one by auto
    qed
  qed
  show ?thesis
  proof (rule scalar_partition.finite_C1_chart_partition[OF \<open>finite F\<close> coverQ cutoff])
    fix \<phi> :: "'i \<Rightarrow> 'a \<Rightarrow> real"
    assume unity: "\<And>p. p \<in> K \<Longrightarrow> (\<Sum>i\<in>F. \<phi> i p) = 1"
      and cont: "\<And>i. i \<in> F \<Longrightarrow> continuous_on M (\<phi> i)"
      and C1: "\<And>i. i \<in> F \<Longrightarrow> chartwise_C1_scalar (\<phi> i)"
      and local: "\<And>i. i \<in> F \<Longrightarrow> \<exists>L. closed L \<and> {p\<in>M. \<phi> i p \<noteq> 0} \<subseteq> L \<and> L \<subseteq> D i"
      and bounds: "\<And>i p. i \<in> F \<Longrightarrow> 0 \<le> \<phi> i p \<and> \<phi> i p \<le> 1"
    show ?thesis
      apply (rule exI[where x=\<phi>])
      apply (rule exI[where x=F])
      using F unity cont C1 local bounds
      by (auto simp: chartwise_C1_partition_def)
  qed
qed


end

end
