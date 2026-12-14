theory Smooth_Partition
  imports Body_Local_Integration
    Smooth_Cutoff
begin

context smooth_oriented_C2_halfspace_atlas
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
    and closure: "\<And>U (F :: real \<times> 'e \<Rightarrow> real) G. Ck_on 1 F U \<Longrightarrow>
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

lemma local_coordinate_transition_C2:
  assumes j: "j \<in> I" and i: "i \<in> I"
    and x: "x \<in> coordinate_overlap j i"
  obtains U F where "open U" "x \<in> U"
    "Ck_on 2 F U"
    "\<And>y. y \<in> U \<inter> coordinate_overlap j i \<Longrightarrow> F y = coordinate_transition j i y"
proof (cases "0 < fst x")
  case True
  have xb: "x \<in> body_overlap j i"
    using x True by (auto simp: body_overlap_def
      open_halfspace_def)
  have openb: "open (body_overlap j i)"
    by (rule body_overlap_open[OF j i])
  have C2: "Ck_on 2 (coordinate_transition j i) (body_overlap j i)"
    using smooth_interior_transition[OF j i]
    by (simp add: body_overlap_def)
  show ?thesis
    by (rule that[where U="body_overlap j i" and F="coordinate_transition j i"])
       (use openb xb C2 in auto)
next
  case False
  have "x \<in> C j"
    using x by (auto simp: coordinate_overlap_def)
  then have "x \<in> closed_halfspace"
    using halfspace_chart.codomain_subset_halfspace
      [OF chart[OF j]] by auto
  with False have "fst x = 0"
    by (auto simp: closed_halfspace_def)
  have x_pair: "x = (0,snd x)"
    using \<open>fst x = 0\<close> by (cases x) auto
  with x have yface: "snd x \<in> boundary_overlap j i"
    by (auto simp: boundary_overlap_def
      coordinate_overlap_def halfspace_face_def)
  obtain U F where "open U" "(0,snd x) \<in> U"
    and smooth_F: "Ck_on 2 F U"
    and transition_eq: "\<forall>y\<in>U \<inter> C j. from_chart j y \<in> D i \<longrightarrow> F y = to_chart i (from_chart j y)"
    using transition_extension[OF j i yface] by blast
  have agree: "F y = coordinate_transition j i y"
    if "y \<in> U \<inter> coordinate_overlap j i" for y
    using transition_eq that
    by (auto simp: coordinate_overlap_def coordinate_transition_def)
  show ?thesis
    by (rule that[where U=U and F=F])
       (use \<open>open U\<close> \<open>(0,snd x) \<in> U\<close> smooth_F x_pair agree in auto)
qed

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
    have xoverlap: "x \<in> coordinate_overlap j i"
      using \<open>x \<in> C j\<close> True
      by (simp add: coordinate_overlap_def)
    obtain U F where "open U" "x \<in> U"
      and smooth_F: "Ck_on 2 F U"
      and transition_eq: "\<And>y. y \<in> U \<inter> coordinate_overlap j i \<Longrightarrow>
          F y = coordinate_transition j i y"
    proof (rule local_coordinate_transition_C2[OF j \<open>i \<in> I\<close> xoverlap])
      fix U F
      assume U: "open U" "x \<in> U" "Ck_on 2 F U"
        "\<And>y. y \<in> U \<inter> coordinate_overlap j i \<Longrightarrow> F y = coordinate_transition j i y"
      show thesis by (rule that[OF U])
    qed
    obtain W where "open W"
      and overlap_W: "coordinate_overlap j i = closed_halfspace \<inter> W"
      using coordinate_overlap_open[OF j \<open>i \<in> I\<close>]
      by (auto simp: openin_open)
    have "C j \<subseteq> closed_halfspace"
      by (rule halfspace_chart.codomain_subset_halfspace[OF chart[OF j]])
    with overlap_W have W_eq: "coordinate_overlap j i = C j \<inter> W"
      by (auto simp: coordinate_overlap_def)
    have "x \<in> W"
      using overlap_W xoverlap by auto
    let ?V = "U \<inter> W"
    have "open ?V"
      by (rule open_Int[OF \<open>open U\<close> \<open>open W\<close>])
    have "x \<in> ?V"
      using \<open>x \<in> U\<close> \<open>x \<in> W\<close> by simp
    have F1: "Ck_on 1 F ?V"
      by (rule Ck_on_mono[OF Ck_on_subset[OF smooth_F \<open>open ?V\<close> _]])
         (use \<open>open W\<close> overlap_W in auto)
    have gF: "Ck_on 1 (\<lambda>y. g (F y)) ?V"
      by (rule Ck_on_compose[OF smooth F1]) auto
    have eq: "g (F y) = \<rho> (from_chart j y)" if "y \<in> ?V \<inter> C j" for y
    proof -
      have over: "y \<in> coordinate_overlap j i"
        using that W_eq by auto
      then have "F y = to_chart i (from_chart j y)"
        using transition_eq[of y] that
        by (simp add: coordinate_transition_def)
      with over show ?thesis
        by (simp add: \<rho> coordinate_overlap_def)
    qed
    show ?thesis
      by (rule exI[where x="?V"], rule exI[where x="\<lambda>y. g (F y)"])
         (use gF \<open>x \<in> ?V\<close> eq in auto)
  next
    case False
    have "?p \<notin> L"
      using \<open>L \<subseteq> D i\<close> False by auto
    have "continuous_on (C j) (from_chart j)"
      by (rule homeomorphism_cont2[OF halfspace_chart.homeo[OF chart[OF j]]])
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
        using halfspace_chart.inverse_image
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
    by (rule halfspace_chart.open_D[OF chart[OF i]])
  have openT: "openin (top_of_set M) ?T"
    using \<open>closed L\<close>
    by (auto simp: openin_open)
  have g_cont: "continuous_on UNIV g"
    by (rule Ck_on_imp_continuous_on[OF smooth])
  have to_cont: "continuous_on (D i) (to_chart i)"
    by (rule homeomorphism_cont1[OF halfspace_chart.homeo[OF chart[OF i]]])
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
    and g :: "real \<times> 'e \<Rightarrow> real"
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
    by (rule halfspace_chart.homeo[OF chart[OF i]])
  then have to_cont: "continuous_on (D i) (to_chart i)"
    by (rule homeomorphism_cont1)
  have Qcompact: "compact (to_chart i ` K)"
    by (rule compact_continuous_image)
       (use to_cont \<open>compact K\<close> Kchart in
        \<open>auto intro: continuous_on_subset\<close>)
  obtain U where "open U"
    and Ci: "C i = closed_halfspace \<inter> U"
    using halfspace_chart.open_C[OF chart[OF i]]
    by (auto simp: openin_open)
  have KU: "to_chart i ` K \<subseteq> U"
    using halfspace_chart.chart_image[OF chart[OF i]]
      Kchart Ci by auto
  show thesis
  proof (rule euclidean_smooth_compact_cutoff[OF Qcompact \<open>open U\<close> KU])
    fix g :: "real \<times> 'e \<Rightarrow> real"
      and T :: "(real \<times> 'e) set"
    assume smooth: "Ck_on k g UNIV"
      and "compact T"
      and "T \<subseteq> U"
      and gT: "{x. g x \<noteq> 0} \<subseteq> T"
      and one: "\<And>x. x \<in> to_chart i ` K \<Longrightarrow> g x = 1"
      and nonneg: "\<And>x. 0 \<le> g x"
      and le_one: "\<And>x. g x \<le> 1"
    let ?S = "T \<inter> closed_halfspace"
    let ?L = "from_chart i ` ?S"
    let ?\<rho> = "\<lambda>p. if p \<in> D i then g (to_chart i p) else 0"
    have "compact ?S"
      by (rule compact_Int_closed[OF \<open>compact T\<close> closed_closed_halfspace])
    have "?S \<subseteq> C i"
      using \<open>T \<subseteq> U\<close> Ci by auto
    have from_cont: "continuous_on (C i) (from_chart i)"
      by (rule homeomorphism_cont2[OF homeo])
    have "compact ?L"
      by (rule compact_continuous_image)
         (use from_cont \<open>compact ?S\<close> \<open>?S \<subseteq> C i\<close> in
          \<open>auto intro: continuous_on_subset\<close>)
    have "?L \<subseteq> D i"
      using halfspace_chart.inverse_image[OF chart[OF i]]
        \<open>?S \<subseteq> C i\<close> by auto
    have support: "{p\<in>M. ?\<rho> p \<noteq> 0} \<subseteq> ?L"
    proof
      fix p
      assume p: "p \<in> {p\<in>M. ?\<rho> p \<noteq> 0}"
      then have "p \<in> D i"
        by (auto split: if_splits)
      then have "to_chart i p \<in> C i"
        using halfspace_chart.chart_image
          [OF chart[OF i]] by auto
      with p \<open>p \<in> D i\<close> gT Ci have "to_chart i p \<in> ?S"
        by auto
      then have "from_chart i (to_chart i p) \<in> ?L"
        by (rule imageI)
      then show "p \<in> ?L"
        using halfspace_chart.to_from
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
      and g :: "real \<times> 'e \<Rightarrow> real"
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

theorem body_C1_partition_exists:
  assumes "compact K"
    and "K \<subseteq> M"
    and support: "body_form_support \<alpha> \<subseteq> K"
  shows "\<exists>\<phi> F. admissible_body_partition \<alpha> \<phi> F \<and> (\<forall>p\<in>K. (\<Sum>i\<in>F. \<phi> i p) = 1) \<and>
    (\<forall>i\<in>F. chartwise_C1_scalar (\<phi> i)) \<and> (\<forall>i\<in>F. \<forall>p. 0 \<le> \<phi> i p \<and> \<phi> i p \<le> 1)"
proof -
  have compactin: "compactin (top_of_set M) K"
    using \<open>compact K\<close> \<open>K \<subseteq> M\<close> by (simp add: compactin_subtopology)
  have coverK: "K \<subseteq> (\<Union>i\<in>I. D i)"
    using \<open>K \<subseteq> M\<close> cover by auto
  have openD: "openin (top_of_set M) (D i)" if "i \<in> I" for i
    by (rule halfspace_chart.open_D[OF chart[OF that]])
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
    have "i \<in> I" using \<open>F \<subseteq> I\<close> that by auto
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
        using cont C1 \<open>closed L\<close> \<open>L \<subseteq> D i\<close> nonzero one nonneg le_one by auto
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
    have part: "admissible_body_partition \<alpha> \<phi> F"
      using F unity cont local support
      by (auto simp: admissible_body_partition_def)
    show ?thesis
      apply (rule exI[where x=\<phi>])
      apply (rule exI[where x=F])
      using part unity C1 bounds by auto
  qed
qed

lemma body_partition_restrict_boundary:
  assumes partition: "admissible_body_partition \<alpha> \<phi> F"
    and unity: "\<And>p. p \<in> boundary_form_support \<beta> \<Longrightarrow> (\<Sum>i\<in>F. \<phi> i p) = 1"
  shows "admissible_boundary_partition \<beta> \<phi> F"
proof -
  obtain T where "closed T"
    and boundary_T: "boundary_carrier = M \<inter> T"
    using boundary_carrier_closed
    by (auto simp: closedin_closed)
  have "finite F" and "F \<subseteq> I"
    using partition
    by (auto simp: admissible_body_partition_def)
  have "continuous_on boundary_carrier (\<phi> i) \<and> (\<exists>L. closed L \<and>
      {p\<in>boundary_carrier. \<phi> i p \<noteq> 0} \<subseteq> L \<and> L \<subseteq> boundary_carrier \<inter> D i)"
    if "i \<in> F" for i
  proof -
    obtain L where "closed L"
      and weight_support: "{p\<in>M. \<phi> i p \<noteq> 0} \<subseteq> L"
      and "L \<subseteq> D i"
      and cont: "continuous_on M (\<phi> i)"
      using partition \<open>i \<in> F\<close>
      by (auto simp: admissible_body_partition_def)
    have "i \<in> I"
      using \<open>F \<subseteq> I\<close> \<open>i \<in> F\<close> by auto
    have "L \<subseteq> M"
      using \<open>L \<subseteq> D i\<close> domain_subset_carrier[OF \<open>i \<in> I\<close>] by auto
    let ?S = "L \<inter> boundary_carrier"
    have "?S = L \<inter> T"
      using boundary_T \<open>L \<subseteq> M\<close> by auto
    have "closed ?S"
      unfolding \<open>?S = L \<inter> T\<close>
      by (rule closed_Int[OF \<open>closed L\<close> \<open>closed T\<close>])
    moreover have "{p\<in>boundary_carrier. \<phi> i p \<noteq> 0} \<subseteq> ?S"
      using weight_support boundary_subset_carrier by auto
    moreover have "?S \<subseteq> boundary_carrier \<inter> D i"
      using \<open>L \<subseteq> D i\<close> by auto
    moreover have "continuous_on boundary_carrier (\<phi> i)"
      by (rule continuous_on_subset[OF cont boundary_subset_carrier])
    ultimately show ?thesis
      by blast
  qed
  with \<open>finite F\<close> \<open>F \<subseteq> I\<close> unity show ?thesis
    by (auto simp: admissible_boundary_partition_def)
qed

theorem body_boundary_C1_partition_exists:
  assumes "compact K"
    and "K \<subseteq> M"
    and body_support: "body_form_support \<alpha> \<subseteq> K"
    and boundary_support: "boundary_form_support \<beta> \<subseteq> K \<inter> boundary_carrier"
  shows "\<exists>\<phi> F. admissible_body_partition \<alpha> \<phi> F \<and>
    admissible_boundary_partition \<beta> \<phi> F \<and> (\<forall>p\<in>K. (\<Sum>i\<in>F. \<phi> i p) = 1) \<and>
    (\<forall>i\<in>F. chartwise_C1_scalar (\<phi> i)) \<and> (\<forall>i\<in>F. \<forall>p. 0 \<le> \<phi> i p \<and> \<phi> i p \<le> 1)"
proof -
  obtain \<phi> F where partition: "admissible_body_partition \<alpha> \<phi> F"
    and unity: "\<forall>p\<in>K. (\<Sum>i\<in>F. \<phi> i p) = 1"
    and C1: "\<forall>i\<in>F. chartwise_C1_scalar (\<phi> i)"
    and bounds: "\<forall>i\<in>F. \<forall>p. 0 \<le> \<phi> i p \<and> \<phi> i p \<le> 1"
    using body_C1_partition_exists
      [OF \<open>compact K\<close> \<open>K \<subseteq> M\<close> body_support]
    by blast
  have "(\<Sum>i\<in>F. \<phi> i p) = 1" if "p \<in> boundary_form_support \<beta>" for p
    using unity boundary_support that by auto
  with partition have partitionB: "admissible_boundary_partition \<beta> \<phi> F"
    by (rule body_partition_restrict_boundary)
  show ?thesis
    apply (rule exI[where x=\<phi>])
    apply (rule exI[where x=F])
    using partition partitionB unity C1 bounds by auto
qed

theorem boundary_C1_partition_exists:
  assumes "compact K"
    and KB: "K \<subseteq> boundary_carrier"
    and support: "boundary_form_support \<alpha> \<subseteq> K"
  shows "\<exists>\<phi> F. admissible_boundary_partition \<alpha> \<phi> F \<and> (\<forall>p\<in>K. (\<Sum>i\<in>F. \<phi> i p) = 1) \<and>
    (\<forall>i\<in>F. chartwise_C1_scalar (\<phi> i)) \<and> (\<forall>i\<in>F. \<forall>p. 0 \<le> \<phi> i p \<and> \<phi> i p \<le> 1)"
proof -
  have "K \<subseteq> M" using KB boundary_subset_carrier by blast
  moreover have "body_form_support (\<lambda>_ _. 0) \<subseteq> K"
    by (simp add: body_form_support_def)
  moreover have "boundary_form_support \<alpha> \<subseteq> K \<inter> boundary_carrier"
    using support KB by blast
  ultimately show ?thesis
    using body_boundary_C1_partition_exists[OF \<open>compact K\<close>, where \<alpha>="\<lambda>_ _. 0" and \<beta>=\<alpha>]
    by blast
qed

end

end
