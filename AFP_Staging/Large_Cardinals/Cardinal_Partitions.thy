section \<open>Partition relations for pairs\<close>

theory Cardinal_Partitions
  imports Aronszajn_Tree Measurable_Tree_Property Ordinal_Partitions.Partitions
begin

subsection \<open>Unbounded sets\<close>

locale regular_infinite_cardinal =
  fixes \<kappa> :: V
  assumes regular: "regular_cardinal \<kappa>"
begin

lemma cardinal: "Card \<kappa>" and infinite_cardinal: "InfCard \<kappa>"
  using regular by (auto simp: regular_cardinal_def InfCard_def)

lemma ordinal: "Ord \<kappa>" and limit: "Limit \<kappa>"
  using cardinal infinite_cardinal by (auto intro: Card_is_Ord InfCard_is_Limit)

lemma below_ordinal: "i \<in> elts \<kappa> \<Longrightarrow> Ord i" using ordinal by (rule Ord_in_Ord)

lemma below_smaller: "i \<in> elts \<kappa> \<Longrightarrow> elts i \<prec> elts \<kappa>"
  using ordinal cardinal by (blast intro: lt_Card_imp_lesspoll OrdmemD Ord_in_Ord)

lemma bounded_image:
  assumes "D \<prec> elts \<kappa>" "f ` D \<subseteq> elts \<kappa>"
  obtains i where "i \<in> elts \<kappa>" "f ` D \<subseteq> elts i"
proof -
  have "f ` D \<prec> elts \<kappa>" by (rule lesspoll_trans1[OF image_lepoll assms(1)])
  then have "\<exists>i\<in>elts \<kappa>. f ` D \<subseteq> elts i" using assms(2) regular unfolding regular_cardinal_def by blast
  then show thesis using that by blast
qed

lemma unbounded_ordertype:
  assumes sub: "H \<subseteq> elts \<kappa>"
  shows "unbounded_in \<kappa> H \<longleftrightarrow> tp H = \<kappa>"
proof
  assume cofinal: "unbounded_in \<kappa> H"
  have "tp H \<le> \<kappa>" by (rule ordertype_le_Ord[OF ordinal sub])
  moreover have "\<not> tp H < \<kappa>"
  proof
    assume "tp H < \<kappa>"
    then have "elts (tp H) \<prec> elts \<kappa>" by (rule lt_Card_imp_lesspoll[OF _ cardinal Ord_ordertype])
    moreover have "H \<approx> elts (tp H)" using ordertype_eqpoll down[OF sub] eqpoll_sym by metis
    ultimately have "H \<prec> elts \<kappa>" using eq_lesspoll_trans by blast
    with regular sub obtain i where "i \<in> elts \<kappa>" "H \<subseteq> elts i" unfolding regular_cardinal_def by blast
    with cofinal show False unfolding unbounded_in_def using mem_not_sym by blast
  qed
  ultimately show "tp H = \<kappa>" by simp
next
  assume "tp H = \<kappa>"
  show "unbounded_in \<kappa> H"
    unfolding unbounded_in_def
  proof (intro ballI)
    fix i assume "i \<in> elts \<kappa>"
    show "\<exists>j\<in>H. i \<in> elts j"
    proof (rule ccontr)
      assume "\<not> (\<exists>j\<in>H. i \<in> elts j)"
      have "H \<subseteq> elts (succ i)"
      proof
        fix x assume "x \<in> H"
        then have "Ord x" using sub below_ordinal by blast
        from Ord_linear[OF this below_ordinal[OF \<open>i \<in> elts \<kappa>\<close>]] \<open>x \<in> H\<close> \<open>\<not> (\<exists>j\<in>H. i \<in> elts j)\<close>
        show "x \<in> elts (succ i)" by auto
      qed
      then have "tp H \<le> succ i" by (rule ordertype_le_Ord[OF Ord_succ[OF below_ordinal[OF \<open>i \<in> elts \<kappa>\<close>]]])
      moreover have "succ i \<in> elts \<kappa>" using limit \<open>i \<in> elts \<kappa>\<close> by (simp add: succ_in_Limit_iff)
      ultimately show False using \<open>tp H = \<kappa>\<close> OrdmemD[OF ordinal] by force
    qed
  qed
qed

lemma unbounded_fibre:
  assumes cofinal: "unbounded_in \<kappa> H" and sub: "H \<subseteq> elts \<kappa>" and size: "D \<prec> elts \<kappa>" and range: "f ` H \<subseteq> D"
  obtains d where "d \<in> D" "unbounded_in \<kappa> {x\<in>H. f x = d}"
proof (rule ccontr)
  assume "\<not> thesis"
  with that have "\<forall>d\<in>D. \<exists>i. i \<in> elts \<kappa> \<and> (\<forall>x\<in>H. f x = d \<longrightarrow> i \<notin> elts x)"
    unfolding unbounded_in_def by blast
  from bchoice[OF this] obtain b where bounds: "\<forall>d\<in>D. b d \<in> elts \<kappa> \<and> (\<forall>x\<in>H. f x = d \<longrightarrow> b d \<notin> elts x)" by blast
  obtain i where "i \<in> elts \<kappa>" "b ` D \<subseteq> elts i" by (rule bounded_image[OF size]) (use bounds in auto)
  from cofinal \<open>i \<in> elts \<kappa>\<close> obtain x where "x \<in> H" "i \<in> elts x" unfolding unbounded_in_def by blast
  have "b (f x) \<in> elts i" using \<open>b ` D \<subseteq> elts i\<close> range \<open>x \<in> H\<close> by blast
  moreover have "Ord x" using sub \<open>x \<in> H\<close> below_ordinal by blast
  ultimately have "b (f x) \<in> elts x" using \<open>i \<in> elts x\<close> Ord_trans by blast
  with bounds range \<open>x \<in> H\<close> show False by blast
qed

text \<open>Successive choices can enforce a relation with all the earlier points.
  Regularity bounds those points before the next choice is made.\<close>

lemma increasing_selection:
  assumes extend: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> \<exists>y\<in>elts \<kappa>. i \<le> y \<and> (\<forall>x\<in>elts i. R x y)"
  obtains s where "s ` elts \<kappa> \<subseteq> elts \<kappa>"
    "\<And>i j. j \<in> elts \<kappa> \<Longrightarrow> i \<in> elts j \<Longrightarrow> s i \<in> elts (s j) \<and> R (s i) (s j)"
proof -
  let ?ok = "\<lambda>A y. y \<in> elts \<kappa> \<and> (\<forall>x\<in>A. x \<in> elts y \<and> R x y)"
  let ?step = "\<lambda>h i. SOME y. ?ok (h ` elts i) y"
  define s where "s = transrec ?step"
  have selection: "s i = (SOME y. ?ok (s ` elts i) y)" for i
    unfolding s_def by (subst transrec) (simp cong: image_cong)
  have "?ok (s ` elts i) (s i)" if "i \<in> elts \<kappa>" for i
    using that
  proof (induction i rule: eps_induct)
    case (step i)
    have "s ` elts i \<subseteq> elts \<kappa>" using step.IH step.prems Ord_trans[OF _ _ ordinal] by blast
    then obtain \<delta> where "\<delta> \<in> elts \<kappa>" "s ` elts i \<subseteq> elts \<delta>"
      by (rule bounded_image[OF below_smaller[OF step.prems]])
    obtain y where "y \<in> elts \<kappa>" "\<delta> \<le> y" "\<forall>x\<in>elts \<delta>. R x y" using extend[OF \<open>\<delta> \<in> elts \<kappa>\<close>] by blast
    with \<open>s ` elts i \<subseteq> elts \<delta>\<close> have "?ok (s ` elts i) y" unfolding less_eq_V_def by blast
    from someI[where P="?ok (s ` elts i)", OF this]
    show ?case unfolding selection[of i, symmetric] .
  qed
  then show thesis by (intro that[of s]) blast+
qed

subsection \<open>Homogeneous sets from the tree property\<close>

text \<open>At level @{term i} the nodes are the restrictions of columns of the
  colouring to @{term "elts i"}. Only columns at or above the level are used.
  A branch decides a colour for every row.\<close>

lemma column_branch:
  assumes inaccessible: "strongly_inaccessible \<kappa>" and tree: "tree_property \<kappa>"
  fixes c :: "V set \<Rightarrow> nat"
  obtains g where "\<And>i. i \<in> elts \<kappa> \<Longrightarrow>
    \<exists>y\<in>elts \<kappa>. i \<le> y \<and> (\<forall>x\<in>elts i. c {x,y} = g x)"
proof -
  let ?col = "\<lambda>i y. VLambda i (\<lambda>x. ord_of_nat (c {x,y}))"
  let ?T = "\<lambda>i. ?col i ` {y\<in>elts \<kappa>. i \<le> y}"
  have "cardinal_tree \<kappa> ?T ancestor_restriction"
  proof (rule restriction_tree[OF ordinal])
    show "?T i \<noteq> {}" if "i \<in> elts \<kappa>" for i using that by auto
  next
    fix i assume "i \<in> elts \<kappa>"
    show "?T i \<prec> elts \<kappa>"
      by (rule inaccessible_nat_function_family[OF inaccessible \<open>i \<in> elts \<kappa>\<close>])
         (auto intro!: VPi_I simp: elts_\<omega>)
  next
    fix i j t assume "j \<in> elts \<kappa>" "i \<in> elts j" "t \<in> ?T j"
    then obtain y where "y \<in> elts \<kappa>" "j \<le> y" and t: "t = ?col j y" by blast
    have "i \<le> j" using below_ordinal[OF \<open>j \<in> elts \<kappa>\<close>] \<open>i \<in> elts j\<close> by (simp add: OrdmemD less_imp_le)
    then have "i \<le> y" using \<open>j \<le> y\<close> by simp
    moreover have "VLambda i (app t) = ?col i y"
      using \<open>i \<le> j\<close> unfolding t less_eq_V_def by (intro VLambda_cong_on) auto
    ultimately show "VLambda i (app t) \<in> ?T i" using \<open>y \<in> elts \<kappa>\<close> by blast
  qed
  with tree obtain b where branch: "tree_branch \<kappa> ?T ancestor_restriction b"
    unfolding tree_property_def by blast
  obtain h where agree: "\<And>i x. i \<in> elts \<kappa> \<Longrightarrow> x \<in> elts i \<Longrightarrow> h x = app (b i) x"
    by (rule branch_union[OF limit branch]) blast
  show thesis
  proof (rule that[of "inv ord_of_nat \<circ> h"])
    fix i assume "i \<in> elts \<kappa>"
    then have "b i \<in> ?T i" using branch unfolding tree_branch_def by blast
    then obtain y where "y \<in> elts \<kappa>" "i \<le> y" and node: "b i = ?col i y" by blast
    have "c {x,y} = (inv ord_of_nat \<circ> h) x" if "x \<in> elts i" for x
      using agree[OF \<open>i \<in> elts \<kappa>\<close> that] that by (simp add: node inj_ord_of_nat)
    with \<open>y \<in> elts \<kappa>\<close> \<open>i \<le> y\<close> show "\<exists>y\<in>elts \<kappa>. i \<le> y \<and> (\<forall>x\<in>elts i. c {x,y} = (inv ord_of_nat \<circ> h) x)" by blast
  qed
qed

lemma homogeneous_pairs:
  fixes c :: "V set \<Rightarrow> nat"
  assumes inaccessible: "strongly_inaccessible \<kappa>" and tree: "tree_property \<kappa>"
    and palette: "c \<in> nsets (elts \<kappa>) 2 \<rightarrow> {..<n}"
  obtains d H where "d < n" "H \<subseteq> elts \<kappa>" "tp H = \<kappa>" "c ` nsets H 2 \<subseteq> {d}"
proof -
  obtain g where columns: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> \<exists>y\<in>elts \<kappa>. i \<le> y \<and> (\<forall>x\<in>elts i. c {x,y} = g x)"
    by (rule column_branch[OF inaccessible tree, where c=c]) blast
  obtain s where range: "s ` elts \<kappa> \<subseteq> elts \<kappa>" and row:
    "\<And>i j. j \<in> elts \<kappa> \<Longrightarrow> i \<in> elts j \<Longrightarrow> s i \<in> elts (s j) \<and> c {s i,s j} = g (s i)"
    by (rule increasing_selection[where R="\<lambda>x y. c {x,y} = g x"]) (use columns in blast)+
  have increasing: "s i < s j" if "i \<in> elts \<kappa>" "j \<in> elts \<kappa>" "i < j" for i j
  proof -
    have "i \<in> elts j" using Ord_mem_iff_lt[OF below_ordinal[OF that(1)] below_ordinal[OF that(2)]] \<open>i < j\<close> by simp
    moreover have "Ord (s j)" using range \<open>j \<in> elts \<kappa>\<close> below_ordinal by blast
    ultimately show ?thesis using row[OF \<open>j \<in> elts \<kappa>\<close>] OrdmemD by blast
  qed
  have "tp (s ` elts \<kappa>) = tp (elts \<kappa>)"
    by (rule ordertype_VWF_inc_eq) (use range below_ordinal increasing in auto)
  then have "unbounded_in \<kappa> (s ` elts \<kappa>)"
    using ordinal unbounded_ordertype[OF range] by simp
  moreover have "{..<n} \<prec> elts \<kappa>" using infinite_cardinal by (simp add: InfCard_iff finite_lesspoll_infinite)
  moreover have "g ` (s ` elts \<kappa>) \<subseteq> {..<n}"
  proof (clarsimp)
    fix i assume "i \<in> elts \<kappa>"
    have "succ i \<in> elts \<kappa>" using limit \<open>i \<in> elts \<kappa>\<close> by (simp add: succ_in_Limit_iff)
    then have "s i \<in> elts (s (succ i)) \<and> c {s i,s (succ i)} = g (s i)"
      by (intro row) auto
    with palette range \<open>i \<in> elts \<kappa>\<close> \<open>succ i \<in> elts \<kappa>\<close> show "g (s i) < n"
      by (metis PiE image_subset_iff doubleton_in_nsets_2 lessThan_iff mem_not_refl)
  qed
  ultimately obtain d where "d \<in> {..<n}" and cofinal: "unbounded_in \<kappa> {x\<in>s ` elts \<kappa>. g x = d}"
    using unbounded_fibre[OF _ range] by blast
  let ?H = "{x\<in>s ` elts \<kappa>. g x = d}"
  have "?H \<subseteq> elts \<kappa>" using range by blast
  then have "tp ?H = \<kappa>" using unbounded_ordertype cofinal by blast
  moreover have "c ` nsets ?H 2 \<subseteq> {d}"
  proof
    fix a assume "a \<in> c ` nsets ?H 2"
    then obtain P where "P \<in> nsets ?H 2" "a = c P" by blast
    from nsets2_E[OF \<open>P \<in> nsets ?H 2\<close>] obtain x y where "P = {x,y}" "x \<in> ?H" "y \<in> ?H" "x \<noteq> y" .
    with \<open>a = c P\<close> obtain i j where ij: "i \<in> elts \<kappa>" "j \<in> elts \<kappa>" "s i \<noteq> s j"
      "g (s i) = d" "g (s j) = d" "a = c {s i,s j}" by blast
    have "i \<in> elts j \<or> j \<in> elts i" using ij(3) Ord_linear[OF below_ordinal[OF ij(1)] below_ordinal[OF ij(2)]] by blast
    with ij row show "a \<in> {d}" by (metis insert_commute singletonI)
  qed
  ultimately show thesis using \<open>d \<in> {..<n}\<close> \<open>?H \<subseteq> elts \<kappa>\<close> that by blast
qed

text \<open>A binary colouring of ordered pairs can be read as a colouring of
  two-element sets by taking their elements in increasing order.\<close>

lemma homogeneous_relation:
  assumes part: "partn_lst_VWF \<kappa> [\<kappa>,\<kappa>] 2"
  fixes R :: "V \<Rightarrow> V \<Rightarrow> bool"
  obtains H e where "H \<subseteq> elts \<kappa>" "unbounded_in \<kappa> H"
    "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> x \<in> elts y \<Longrightarrow> R x y = e"
proof -
  let ?c = "\<lambda>P. if (\<exists>x y. P = {x,y} \<and> x \<in> elts y \<and> R x y) then 1::nat else 0"
  have colour: "?c {x,y} = (if R x y then 1 else 0)" if "x \<in> elts y" for x y
    using that mem_not_sym by (auto simp: Set.doubleton_eq_iff)
  have "?c \<in> nsets (elts \<kappa>) 2 \<rightarrow> {..<length [\<kappa>,\<kappa>]}" by auto
  from partn_lst_E[OF part this refl] obtain t H where "t < length [\<kappa>,\<kappa>]" "H \<subseteq> elts \<kappa>"
    "tp H = [\<kappa>,\<kappa>]!t" and homogeneous: "?c ` nsets H 2 \<subseteq> {t}" .
  then have "tp H = \<kappa>" by (cases t) auto
  then have "unbounded_in \<kappa> H" using unbounded_ordertype[OF \<open>H \<subseteq> elts \<kappa>\<close>] by blast
  moreover have "R x y = (t = 1)" if "x \<in> H" "y \<in> H" "x \<in> elts y" for x y
  proof -
    have "{x,y} \<in> nsets H 2" using that by auto
    then have "?c {x,y} = t" using homogeneous by blast
    then show ?thesis by (simp add: colour[OF \<open>x \<in> elts y\<close>] split: if_splits)
  qed
  ultimately show thesis using that \<open>H \<subseteq> elts \<kappa>\<close> by blast
qed

lemma cofinal_upper_pair:
  assumes "unbounded_in \<kappa> H" "H \<subseteq> elts \<kappa>" "x \<in> elts \<kappa>" "y \<in> elts \<kappa>"
  obtains z where "z \<in> H" "x \<in> elts z" "y \<in> elts z"
proof -
  obtain i where "i \<in> elts \<kappa>" "x \<in> elts i" "y \<in> elts i"
    using two_below_limit[OF limit assms(3,4)] by blast
  obtain z where "z \<in> H" "i \<in> elts z" using assms(1) \<open>i \<in> elts \<kappa>\<close> unfolding unbounded_in_def by blast
  then have "Ord z" using assms(2) below_ordinal by blast
  with \<open>x \<in> elts i\<close> \<open>y \<in> elts i\<close> \<open>i \<in> elts z\<close> \<open>z \<in> H\<close> that Ord_trans show thesis by blast
qed

end

subsection \<open>Recovering branches from homogeneous sets\<close>

definition lex_before where
  "lex_before i u v \<longleftrightarrow> (\<exists>d\<in>elts i. (u d, v d) \<in> VWF \<and> (\<forall>a\<in>elts d. u a = v a))"

lemma lex_before_at_difference:
  assumes "Ord i" "d \<in> elts i" "u d \<noteq> v d" and prefix: "\<And>a. a \<in> elts d \<Longrightarrow> u a = v a"
  shows "lex_before i u v \<longleftrightarrow> (u d,v d) \<in> VWF"
proof
  assume "lex_before i u v"
  then obtain e where "e \<in> elts i" "(u e,v e) \<in> VWF" and earlier: "\<forall>a\<in>elts e. u a = v a"
    unfolding lex_before_def by blast
  have "e \<in> elts d \<or> e = d \<or> d \<in> elts e"
    by (rule Ord_linear[OF Ord_in_Ord[OF \<open>Ord i\<close> \<open>e \<in> elts i\<close>] Ord_in_Ord[OF \<open>Ord i\<close> \<open>d \<in> elts i\<close>]])
  then have "e = d" using earlier \<open>u d \<noteq> v d\<close> prefix \<open>(u e,v e) \<in> VWF\<close> VWF_non_refl by metis
  with \<open>(u e,v e) \<in> VWF\<close> show "(u d,v d) \<in> VWF" by simp
qed (use prefix \<open>d \<in> elts i\<close> in \<open>auto simp: lex_before_def\<close>)

text \<open>If the first and third paths have the same prefix through level
  @{term i}, a middle path with a different prefix makes the two
  lexicographic comparisons point in opposite directions.\<close>

lemma lex_before_turn:
  assumes "Ord x" "Ord y" "i \<in> elts x" "x \<in> elts y"
    and same: "\<And>a. a \<in> elts (succ i) \<Longrightarrow> u a = w a" and diff: "u i \<noteq> v i"
  shows "lex_before x u v \<noteq> lex_before y v w"
proof -
  let ?D = "{a\<in>elts (succ i). u a \<noteq> v a}"
  have "i \<in> ?D" using diff by simp
  from wfE_min[OF foundation this] obtain d where "d \<in> ?D"
    and minimal: "\<And>a. (a,d) \<in> {(a,b). a \<in> elts b} \<Longrightarrow> a \<notin> ?D" by blast
  have "Ord i" using \<open>Ord x\<close> \<open>i \<in> elts x\<close> by (rule Ord_in_Ord)
  have below: "elts d \<subseteq> elts (succ i)"
    using \<open>d \<in> ?D\<close> Ord_succ[OF \<open>Ord i\<close>] Ord_trans by blast
  have prefix: "u a = v a" if "a \<in> elts d" for a
    using that below minimal[of a] by blast
  have "d \<in> elts x" using \<open>d \<in> ?D\<close> \<open>i \<in> elts x\<close> \<open>Ord x\<close> Ord_trans by auto
  then have "d \<in> elts y" using \<open>x \<in> elts y\<close> \<open>Ord y\<close> by (rule Ord_trans)
  have "u d \<noteq> v d" "w d = u d" using \<open>d \<in> ?D\<close> same by auto
  have "lex_before x u v \<longleftrightarrow> (u d,v d) \<in> VWF"
    by (rule lex_before_at_difference[where d=d]) (use \<open>Ord x\<close> \<open>d \<in> elts x\<close> \<open>u d \<noteq> v d\<close> prefix in auto)
  moreover have "lex_before y v w \<longleftrightarrow> (v d,w d) \<in> VWF"
  proof (rule lex_before_at_difference[OF \<open>Ord y\<close> \<open>d \<in> elts y\<close>])
    show "v d \<noteq> w d" using \<open>w d = u d\<close> \<open>u d \<noteq> v d\<close> by metis
    show "v a = w a" if "a \<in> elts d" for a
      using prefix[OF that] same[OF subsetD[OF below that]] by simp
  qed
  moreover have "(u d,v d) \<in> VWF \<or> (v d,u d) \<in> VWF"
    using total_VWF \<open>u d \<noteq> v d\<close> unfolding total_on_def by blast
  ultimately show ?thesis using \<open>w d = u d\<close> VWF_asym by metis
qed

lemma (in cardinal_tree) common_ancestor_prefix:
  assumes "x \<in> elts \<kappa>" "z \<in> elts \<kappa>" "i \<in> elts x" "i \<in> elts z"
    "u \<in> T x" "v \<in> T z" "p i x u = p i z v" "d \<in> elts (succ i)"
  shows "p d x u = p d z v"
proof (cases "d = i")
  case False
  then have "d \<in> elts i" using assms(8) by simp
  from compose[OF assms(1,3) this assms(5)] compose[OF assms(2,4) this assms(6)]
  show ?thesis by (simp add: assms(7))
qed (simp add: assms)

lemma (in regular_infinite_cardinal) partition_pairs_tree_property:
  assumes partition: "partn_lst_VWF \<kappa> [\<kappa>,\<kappa>] 2"
  shows "tree_property \<kappa>"
  unfolding tree_property_def
proof (intro allI impI)
  fix T p assume "cardinal_tree \<kappa> T p"
  then interpret t: cardinal_tree \<kappa> T p .
  obtain a where node: "\<And>i. i \<in> elts \<kappa> \<Longrightarrow> a i \<in> T i" by (rule t.choose_nodes) blast
  let ?path = "\<lambda>x i. p i x (a x)"
  let ?R = "\<lambda>x y. lex_before x (?path x) (?path y)"
  obtain H e where sub: "H \<subseteq> elts \<kappa>" and cofinal: "unbounded_in \<kappa> H"
    and comparison: "\<And>x y. x \<in> H \<Longrightarrow> y \<in> H \<Longrightarrow> x \<in> elts y \<Longrightarrow> ?R x y = e"
    by (rule homogeneous_relation[OF partition, where R="?R"]) blast
  have convex: "?path y i = ?path x i"
    if "x \<in> H" "y \<in> H" "z \<in> H" "i \<in> elts x" "x \<in> elts y" "y \<in> elts z" "?path x i = ?path z i"
    for i x y z
  proof (rule ccontr)
    assume "?path y i \<noteq> ?path x i"
    then have diff: "?path x i \<noteq> ?path y i" by (rule not_sym)
    have "x \<in> elts \<kappa>" "y \<in> elts \<kappa>" "z \<in> elts \<kappa>" using sub that by blast+
    have "i \<in> elts z" using that below_ordinal[OF \<open>y \<in> elts \<kappa>\<close>] below_ordinal[OF \<open>z \<in> elts \<kappa>\<close>] Ord_trans by blast
    have prefix: "?path x d = ?path z d" if "d \<in> elts (succ i)" for d
      by (rule t.common_ancestor_prefix[OF \<open>x \<in> elts \<kappa>\<close> \<open>z \<in> elts \<kappa>\<close> \<open>i \<in> elts x\<close> \<open>i \<in> elts z\<close>
            node[OF \<open>x \<in> elts \<kappa>\<close>] node[OF \<open>z \<in> elts \<kappa>\<close>] \<open>?path x i = ?path z i\<close> that])
    have "?R x y \<noteq> ?R y z"
      by (rule lex_before_turn[where u="?path x" and v="?path y" and w="?path z",
            OF below_ordinal[OF \<open>x \<in> elts \<kappa>\<close>] below_ordinal[OF \<open>y \<in> elts \<kappa>\<close>]
            \<open>i \<in> elts x\<close> \<open>x \<in> elts y\<close> prefix diff])
    with comparison[OF \<open>x \<in> H\<close> \<open>y \<in> H\<close> \<open>x \<in> elts y\<close>] comparison[OF \<open>y \<in> H\<close> \<open>z \<in> H\<close> \<open>y \<in> elts z\<close>]
    show False by simp
  qed
  let ?stable = "\<lambda>i v. \<exists>r\<in>H. i \<in> elts r \<and> (\<forall>y\<in>H. r \<in> elts y \<longrightarrow> ?path y i = v)"
  have "\<exists>v. v \<in> T i \<and> ?stable i v" if "i \<in> elts \<kappa>" for i
  proof -
    let ?S = "H \<inter> ordinal_tail \<kappa> i"
    have "unbounded_in \<kappa> ?S" unfolding unbounded_in_def
      using cofinal_upper_pair[OF cofinal sub \<open>i \<in> elts \<kappa>\<close>] sub by blast
    moreover have "?S \<subseteq> elts \<kappa>" by blast
    moreover have "(\<lambda>x. ?path x i) ` ?S \<subseteq> T i" using node t.ancestor by blast
    ultimately obtain v where "v \<in> T i" and often: "unbounded_in \<kappa> {x\<in>?S. ?path x i = v}"
      by (rule unbounded_fibre[OF _ _ t.width[OF \<open>i \<in> elts \<kappa>\<close>]])
    obtain r where "r \<in> ?S" "?path r i = v" using often \<open>i \<in> elts \<kappa>\<close> unfolding unbounded_in_def by blast
    have "?path y i = v" if "y \<in> H" "r \<in> elts y" for y
    proof -
      have "y \<in> elts \<kappa>" using sub \<open>y \<in> H\<close> by blast
      then obtain z where "z \<in> ?S" "y \<in> elts z" "?path z i = v"
        using often unfolding unbounded_in_def by blast
      have "?path y i = ?path r i"
        by (rule convex[where z=z]) (use \<open>r \<in> ?S\<close> \<open>z \<in> ?S\<close> \<open>y \<in> elts z\<close>
              \<open>?path r i = v\<close> \<open>?path z i = v\<close> that in auto)
      with \<open>?path r i = v\<close> show ?thesis by simp
    qed
    with \<open>v \<in> T i\<close> \<open>r \<in> ?S\<close> show ?thesis by blast
  qed
  then have "\<forall>i\<in>elts \<kappa>. \<exists>v. v \<in> T i \<and> ?stable i v" by blast
  from bchoice[OF this] obtain b where stable: "\<forall>i\<in>elts \<kappa>. b i \<in> T i \<and> ?stable i (b i)" by blast
  have "p i j (b j) = b i" if "j \<in> elts \<kappa>" "i \<in> elts j" for i j
  proof -
    have "i \<in> elts \<kappa>" using that ordinal Ord_trans by blast
    from bspec[OF stable \<open>i \<in> elts \<kappa>\<close>] obtain r where "r \<in> H"
      and ri: "\<forall>y\<in>H. r \<in> elts y \<longrightarrow> ?path y i = b i" by blast
    from bspec[OF stable \<open>j \<in> elts \<kappa>\<close>] obtain s where "s \<in> H" "j \<in> elts s"
      and sj: "\<forall>y\<in>H. s \<in> elts y \<longrightarrow> ?path y j = b j" by blast
    obtain y where "y \<in> H" "r \<in> elts y" "s \<in> elts y"
      by (rule cofinal_upper_pair[OF cofinal sub subsetD[OF sub \<open>r \<in> H\<close>] subsetD[OF sub \<open>s \<in> H\<close>]]) blast
    have "y \<in> elts \<kappa>" using \<open>y \<in> H\<close> sub by blast
    have "j \<in> elts y" using \<open>j \<in> elts s\<close> \<open>s \<in> elts y\<close> below_ordinal[OF \<open>y \<in> elts \<kappa>\<close>] by (rule Ord_trans)
    from t.compose[OF \<open>y \<in> elts \<kappa>\<close> this \<open>i \<in> elts j\<close> node[OF \<open>y \<in> elts \<kappa>\<close>]]
    have "p i j (?path y j) = ?path y i" .
    moreover have "?path y i = b i" "?path y j = b j" using ri sj \<open>y \<in> H\<close> \<open>s \<in> elts y\<close> \<open>r \<in> elts y\<close> by auto
    ultimately show ?thesis by simp
  qed
  with stable show "\<exists>b. tree_branch \<kappa> T p b" unfolding tree_branch_def by blast
qed

subsection \<open>Partition relations at particular cardinals\<close>

theorem weakly_compact_partition_pairs:
  assumes "weakly_compact_cardinal \<kappa>"
  shows "partn_lst_VWF \<kappa> (replicate n \<kappa>) 2"
proof -
  have "strongly_inaccessible \<kappa>" "tree_property \<kappa>" using assms by (auto simp: weakly_compact_cardinal_def)
  interpret regular_infinite_cardinal \<kappa> by unfold_locales (use \<open>strongly_inaccessible \<kappa>\<close> in \<open>simp add: strongly_inaccessible_def\<close>)
  show ?thesis unfolding partn_lst_def
    by (simp only: length_replicate)
       (metis homogeneous_pairs[OF \<open>strongly_inaccessible \<kappa>\<close> \<open>tree_property \<kappa>\<close>] nth_replicate)
qed

theorem weakly_compact_iff_partition_pairs:
  assumes "strongly_inaccessible \<kappa>"
  shows "weakly_compact_cardinal \<kappa> \<longleftrightarrow> partn_lst_VWF \<kappa> [\<kappa>,\<kappa>] 2"
proof
  assume "weakly_compact_cardinal \<kappa>"
  from weakly_compact_partition_pairs[OF this, where n=2]
  show "partn_lst_VWF \<kappa> [\<kappa>,\<kappa>] 2" by (simp add: numeral_2_eq_2)
next
  assume "partn_lst_VWF \<kappa> [\<kappa>,\<kappa>] 2"
  interpret regular_infinite_cardinal \<kappa> by unfold_locales (use assms in \<open>simp add: strongly_inaccessible_def\<close>)
  show "weakly_compact_cardinal \<kappa>"
    using partition_pairs_tree_property[OF \<open>partn_lst_VWF \<kappa> [\<kappa>,\<kappa>] 2\<close>] assms
    by (simp add: weakly_compact_cardinal_def)
qed

corollary measurable_partition_pairs:
  "measurable_cardinal \<kappa> \<Longrightarrow> partn_lst_VWF \<kappa> [\<kappa>,\<kappa>] 2"
  using weakly_compact_partition_pairs[where n=2] measurable_imp_weakly_compact
  by (simp add: numeral_2_eq_2)

corollary omega1_fails_partition_pairs: "\<not> partn_lst_VWF \<omega>1 [\<omega>1,\<omega>1] 2"
proof -
  interpret regular_infinite_cardinal \<omega>1 by unfold_locales (rule regular_cardinal_omega1)
  show ?thesis using partition_pairs_tree_property omega1_fails_tree_property by blast
qed

end
