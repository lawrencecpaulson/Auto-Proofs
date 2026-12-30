section \<open>Functions and order types computed in the constructible universe\<close>

theory Constructible_Functions
  imports Constructible_Skolem
begin

lemma ordinal_in_L: "Ord a \<Longrightarrow> a \<in> L_class"
  by (simp add: ordinals_constructible)

lemma VLambda_row: "\<langle>x,y\<rangle> \<in> elts (VLambda A f) \<longleftrightarrow> x \<in> elts A \<and> y=f x"
  by (auto simp: VLambda_def)

definition relation_set where
  "relation_set A B P = ZFC_in_HOL.set {z \<in> elts (vtimes A B).
     \<exists>x y. z=\<langle>x,y\<rangle> \<and> P x y}"

lemma relation_set_row [simp]:
  "\<langle>x,y\<rangle> \<in> elts (relation_set A B P) \<longleftrightarrow> x \<in> elts A \<and> y \<in> elts B \<and> P x y"
  by (auto simp: relation_set_def elts_VSigma)

lemma relation_set_graph:
  assumes "\<And>x. x \<in> elts A \<Longrightarrow> f x \<in> elts B"
  shows "relation_set A B (\<lambda>x y. y=f x) = VLambda A f"
  unfolding relation_set_def VLambda_def using assms
  by (intro arg_cong[where f=ZFC_in_HOL.set]) (auto simp: elts_VSigma)

lemma relation_set_cong:
  assumes "\<And>x y. \<lbrakk>x \<in> elts A; y \<in> elts B\<rbrakk> \<Longrightarrow> P x y = Q x y"
  shows "relation_set A B P = relation_set A B Q"
  unfolding relation_set_def by (intro arg_cong[where f=ZFC_in_HOL.set]) (use assms in \<open>auto simp: elts_VSigma\<close>)

definition first_order_relation where
  "first_order_relation P \<longleftrightarrow>
    first_order (\<lambda>M e. \<exists>x \<in> M. \<exists>y \<in> M. e 0 = \<langle>x,y\<rangle> \<and> P M x y (e \<circ> Suc))"

lemmas [first_order_intros] = first_order_relation_def[THEN iffD2]

context transitive_ZF
begin

lemma separate_parameters:
  assumes fo: "first_order (\<lambda>M e. P M (e 0) (e \<circ> Suc))" and "A \<in> M" "range g \<subseteq> M"
  shows "ZFC_in_HOL.set {z \<in> elts A. P M z g} \<in> M"
proof -
  let ?e = "case_nat A g"
  have env: "range ?e \<subseteq> M" using assms(2,3) by (auto simp: image_subset_iff split: nat.splits)
  have "(?e(0:=z)) \<circ> Suc = g" for z by (rule HOL.ext) simp
  with separate_formula[OF fo assms(2) env, where v=0] show ?thesis by simp
qed

lemma definable_relation_closed:
  assumes fo: "first_order_relation P"
    and "A \<in> M" "B \<in> M" "range g \<subseteq> M"
  shows "relation_set A B (\<lambda>x y. P M x y g) \<in> M"
proof -
  have "ZFC_in_HOL.set {z \<in> elts (vtimes A B). \<exists>x \<in> M. \<exists>y \<in> M. z=\<langle>x,y\<rangle> \<and> P M x y g} \<in> M"
    by (rule separate_parameters[OF fo[unfolded first_order_relation_def] product_closed[OF assms(2,3)] assms(4)])
  moreover have "{z \<in> elts (vtimes A B). \<exists>x \<in> M. \<exists>y \<in> M. z=\<langle>x,y\<rangle> \<and> P M x y g}
     = {z \<in> elts (vtimes A B). \<exists>x y. z=\<langle>x,y\<rangle> \<and> P M x y g}"
    using transitive[OF assms(2)] transitive[OF assms(3)] by (auto simp: elts_VSigma)
  ultimately show ?thesis unfolding relation_set_def by simp
qed

lemmas relation_set_closed = definable_relation_closed[unfolded first_order_relation_def]

end

abbreviation coded_rel where "coded_rel R \<equiv> {(x,y). \<langle>x,y\<rangle> \<in> elts R}"

text \<open>A partial collapse relates a point to a set exactly when the
  members of that set are matched with predecessors of the point in both
  directions. Well-foundedness makes every row of a partial collapse unique.\<close>

definition collapse_row where
  "collapse_row M D R F x a \<longleftrightarrow>
   (\<forall>y \<in> M. y \<in> elts D \<and> \<langle>y,x\<rangle> \<in> elts R \<longrightarrow> (\<exists>b \<in> M. b \<in> elts a \<and> \<langle>y,b\<rangle> \<in> elts F)) \<and>
   (\<forall>b \<in> M. b \<in> elts a \<longrightarrow> (\<exists>y \<in> M. y \<in> elts D \<and> \<langle>y,x\<rangle> \<in> elts R \<and> \<langle>y,b\<rangle> \<in> elts F))"

definition partial_collapse where
  "partial_collapse M D R F \<longleftrightarrow> (\<forall>x \<in> M. \<forall>a \<in> M.
    \<langle>x,a\<rangle> \<in> elts F \<longrightarrow> x \<in> elts D \<and> collapse_row M D R F x a)"

lemma fo_collapse_row [first_order_intros]:
  "first_order (\<lambda>M e. collapse_row M (e d) (e r) (e f) (e i) (e j))"
  unfolding collapse_row_def by synthesize_formula

lemma fo_partial_collapse [first_order_intros]:
  "first_order (\<lambda>M e. partial_collapse M (e d) (e r) (e f))"
  unfolding partial_collapse_def by synthesize_formula

lemma partial_collapse_insert:
  assumes "partial_collapse M D R F" "x \<in> elts D"
    "collapse_row M D R (vinsert \<langle>x,a\<rangle> F) x a"
  shows "partial_collapse M D R (vinsert \<langle>x,a\<rangle> F)"
proof -
  have mono: "collapse_row M D R (vinsert \<langle>x,a\<rangle> F) y b" if "collapse_row M D R F y b" for y b
    using that unfolding collapse_row_def by (simp only: elts_vinsert insert_iff) blast
  show ?thesis unfolding partial_collapse_def
    using assms(1)[unfolded partial_collapse_def] assms(2,3) mono
    by (simp only: elts_vinsert insert_iff vpair_iff, blast)
qed

locale constructible_wf_relation =
  fixes D R :: V
  assumes domain: "D \<in> L_class" and relation: "R \<in> L_class"
    and wf: "wf (coded_rel R)"
begin

abbreviation collapse where "collapse \<equiv> ordermap (elts D) (coded_rel R)"

lemma collapse_elts:
  "elts (collapse x) = collapse ` {y \<in> elts D. \<langle>y,x\<rangle> \<in> elts R}"
  by (subst ordermap[OF wf]) simp

lemma collapse_row_iff:
  assumes "a \<in> L_class"
  shows "collapse_row L_class D R F x a \<longleftrightarrow>
    ((\<forall>y \<in> elts D. \<langle>y,x\<rangle> \<in> elts R \<longrightarrow> (\<exists>b \<in> elts a. \<langle>y,b\<rangle> \<in> elts F)) \<and>
     (\<forall>b \<in> elts a. \<exists>y \<in> elts D. \<langle>y,x\<rangle> \<in> elts R \<and> \<langle>y,b\<rangle> \<in> elts F))"
  using L_transitive[OF domain] L_transitive[OF assms] unfolding collapse_row_def by blast

lemma partial_collapse_sound:
  assumes "partial_collapse L_class D R F" "F \<in> L_class" "\<langle>x,a\<rangle> \<in> elts F"
  shows "a=collapse x"
  using wf assms(3)
proof (induction x arbitrary: a rule: wf_induct_rule)
  case (less x)
  then have "x \<in> L_class" "a \<in> L_class"
    using L_transitive[OF assms(2)] transitive_ZF.pair_components[OF constructible.transitive_ZF_axioms] by blast+
  with less.prems assms(1) have row: "collapse_row L_class D R F x a"
    unfolding partial_collapse_def by blast
  have ih: "b=collapse y" if "\<langle>y,x\<rangle> \<in> elts R" "\<langle>y,b\<rangle> \<in> elts F" for y b
    by (rule less.IH[OF _ that(2)]) (simp add: that)
  have "elts a = collapse ` {y \<in> elts D. \<langle>y,x\<rangle> \<in> elts R}"
    using row[unfolded collapse_row_iff[OF \<open>a\<in>L_class\<close>]] ih by blast
  then show ?case using collapse_elts[of x] by (metis set_of_elts)
qed

theorem collapse_graph_constructible:
  assumes "B \<in> L_class" and bound: "\<And>x. x \<in> elts D \<Longrightarrow> collapse x \<in> elts B"
  shows "VLambda D collapse \<in> L_class"
proof -
  let ?P = "\<lambda>M x a g. \<exists>F \<in> M. partial_collapse M (g 0) (g 1) F \<and> \<langle>x,a\<rangle> \<in> elts F"
  let ?g = "case_nat D (\<lambda>_. R)"
  let ?G = "relation_set D B (\<lambda>x a. ?P L_class x a ?g)"
  have fo: "first_order_relation ?P" by synthesize_formula
  have closed: "?G \<in> L_class" by (rule constructible.definable_relation_closed[OF fo domain assms(1)])
    (use domain relation in \<open>auto simp: image_subset_iff split: nat.splits\<close>)
  have sound: "a = collapse x" if "\<langle>x,a\<rangle> \<in> elts ?G" for x a
    using that partial_collapse_sound by auto
  have partial: "partial_collapse L_class D R ?G"
  proof (subst partial_collapse_def, intro ballI impI conjI)
    fix x a assume x: "x \<in> L_class" and a: "a \<in> L_class" and row: "\<langle>x,a\<rangle> \<in> elts ?G"
    then show "x \<in> elts D" by simp
    from row obtain F where "F \<in> L_class" "partial_collapse L_class D R F" "\<langle>x,a\<rangle> \<in> elts F" by auto
    then have sub: "\<langle>y,b\<rangle> \<in> elts ?G" if "\<langle>y,b\<rangle> \<in> elts F" for y b
    proof -
      have "y \<in> L_class" "b \<in> L_class" using that L_transitive[OF \<open>F\<in>L_class\<close>] transitive_ZF.pair_components[OF constructible.transitive_ZF_axioms] by blast+
      then have "y \<in> elts D" using \<open>partial_collapse L_class D R F\<close> that unfolding partial_collapse_def by blast
      then have "b \<in> elts B" using bound partial_collapse_sound[OF \<open>partial_collapse L_class D R F\<close> \<open>F\<in>L_class\<close> that] by simp
      with \<open>y\<in>elts D\<close> that \<open>F\<in>L_class\<close> \<open>partial_collapse L_class D R F\<close> show ?thesis by auto
    qed
    have "collapse_row L_class D R F x a" using \<open>partial_collapse L_class D R F\<close> \<open>\<langle>x,a\<rangle>\<in>elts F\<close> x a unfolding partial_collapse_def by blast
    then show "collapse_row L_class D R ?G x a" using sub unfolding collapse_row_def by blast
  qed
  have total: "\<langle>x,collapse x\<rangle> \<in> elts ?G" if "x \<in> elts D" for x using wf that
  proof (induction x rule: wf_induct_rule)
    case (less x)
    let ?F = "vinsert \<langle>x,collapse x\<rangle> ?G"
    have x: "x \<in> L_class" and a: "collapse x \<in> L_class" using L_transitive[OF domain] L_transitive[OF assms(1)] bound less.prems by blast+
    have "?F \<in> L_class" by (intro constructible.vinsert_closed constructible.pair_closed x a closed)
    have rows: "collapse_row L_class D R ?F x (collapse x)"
      using less.IH L_transitive[OF domain] L_transitive[OF assms(1)] bound
      unfolding collapse_row_def by (auto simp: collapse_elts[of x]; fastforce)
    have "partial_collapse L_class D R ?F" by (rule partial_collapse_insert[OF partial less.prems rows])
    with \<open>?F\<in>L_class\<close> less.prems bound[OF less.prems] show ?case
      by (simp only: relation_set_row nat.case, intro conjI bexI[of _ ?F], simp_all)
  qed
  have "?G = relation_set D B (\<lambda>x a. a=collapse x)"
    by (rule relation_set_cong) (use sound total in \<open>fastforce simp only: relation_set_row\<close>)
  also have "\<dots> = VLambda D collapse" by (rule relation_set_graph[OF bound])
  finally have "?G = VLambda D collapse" .
  with closed show ?thesis by simp
qed

corollary ordermap_constructible:
  assumes "trans (coded_rel R)"
  shows "VLambda D collapse \<in> L_class"
  by (rule collapse_graph_constructible[where B="ordertype (elts D) (coded_rel R)"])
     (auto intro: ordinals_constructible[simplified] wf_Ord_ordertype wf assms)

end

subsection \<open>Internal cardinal comparison\<close>

text \<open>A relation may assign several labels to an element, with each label
  used by at most one element. Taking the least label in the definable
  well-order of the constructible universe gives an injection whose graph
  is constructible. This allows a word to name an element without requiring
  a unique description of that element.\<close>

definition labels where
  "labels A B P \<longleftrightarrow> (\<forall>x \<in> elts A. \<exists>i \<in> elts B. P x i) \<and>
     (\<forall>i \<in> elts B. \<forall>x \<in> elts A. \<forall>y \<in> elts A. P x i \<and> P y i \<longrightarrow> x=y)"

lemma labels_unique:
  "\<lbrakk>labels A B P; i \<in> elts B; x \<in> elts A; y \<in> elts A; P x i; P y i\<rbrakk> \<Longrightarrow> x=y"
  unfolding labels_def by blast

definition L_lepoll where
  "L_lepoll A B \<longleftrightarrow> (\<exists>R \<in> L_class. labels A B (\<lambda>x i. \<langle>x,i\<rangle> \<in> elts R))"

lemma L_lepollI:
  assumes "relation_set A B P \<in> L_class" "labels A B P"
  shows "L_lepoll A B"
  unfolding L_lepoll_def using assms by (intro bexI[where x="relation_set A B P"]) (auto simp: labels_def)

lemmas L_lepoll_by_labels = L_lepollI[OF constructible.definable_relation_closed]

lemma L_lepoll_subset:
  assumes "A \<in> L_class" "B \<in> L_class" "A \<le> B"
  shows "L_lepoll A B"
proof (rule L_lepollI[where P="(=)"])
  have fo: "first_order_relation (\<lambda>M x y _. x=y)" by synthesize_formula
  show "relation_set A B (=) \<in> L_class"
    by (rule constructible.definable_relation_closed[where P="\<lambda>_ x y _. x=y" and g="\<lambda>_. A", OF fo assms(1,2)])
       (use assms(1) in auto)
  show "labels A B (=)" using assms(3) by (auto simp: labels_def less_eq_V_def)
qed

lemma L_lepoll_trans:
  assumes "A \<in> L_class" "B \<in> L_class" "C \<in> L_class" "L_lepoll A B" "L_lepoll B C"
  shows "L_lepoll A C"
proof -
  obtain R S where R: "R \<in> L_class" "labels A B (\<lambda>x i. \<langle>x,i\<rangle> \<in> elts R)"
    and S: "S \<in> L_class" "labels B C (\<lambda>x i. \<langle>x,i\<rangle> \<in> elts S)"
    using assms(4,5) unfolding L_lepoll_def by blast
  let ?P = "\<lambda>M x i g. \<exists>y \<in> M. y \<in> elts (g 0) \<and> \<langle>x,y\<rangle> \<in> elts (g 1) \<and> \<langle>y,i\<rangle> \<in> elts (g 2)"
  let ?g = "prefix_env [B,R,S] (\<lambda>_. B)"
  have fo: "first_order_relation ?P" by synthesize_formula
  have "relation_set A C (\<lambda>x i. ?P L_class x i ?g) \<in> L_class"
    by (rule constructible.definable_relation_closed[OF fo assms(1,3) range_prefix_env]) (use assms R S in auto)
  moreover have "labels A C (\<lambda>x i. ?P L_class x i ?g)"
    using R(2) S(2) L_transitive[OF assms(2)] unfolding labels_def by (simp; blast)
  ultimately show ?thesis by (rule L_lepollI)
qed

lemma L_lepoll_mono_right:
  assumes "A \<in> L_class" "B \<in> L_class" "C \<in> L_class" "L_lepoll A B" "B \<le> C"
  shows "L_lepoll A C"
  by (rule L_lepoll_trans[OF assms(1-4) L_lepoll_subset[OF assms(2,3,5)]])

lemma L_lepoll_iff_injection:
  assumes "A \<in> L_class" "B \<in> L_class"
  shows "L_lepoll A B \<longleftrightarrow> (\<exists>f. inj_on f (elts A) \<and> f ` elts A \<subseteq> elts B \<and> VLambda A f \<in> L_class)"
proof
  assume "L_lepoll A B"
  then obtain R where R: "R \<in> L_class" "labels A B (\<lambda>x i. \<langle>x,i\<rangle> \<in> elts R)" unfolding L_lepoll_def by blast
  let ?S = "\<lambda>x. {i \<in> elts B. \<langle>x,i\<rangle> \<in> elts R}"
  let ?f = "\<lambda>x. L_least (?S x)"
  have nz: "?S x \<noteq> {}" if "x \<in> elts A" for x using R(2) that unfolding labels_def by blast
  have selected: "?f x \<in> ?S x" if "x \<in> elts A" for x by (rule L_least(1)[OF nz[OF that]])
  let ?P = "\<lambda>M x y g. \<langle>x,y\<rangle> \<in> elts (g 0) \<and> (\<forall>z \<in> M. z \<in> elts (g 1) \<and> \<langle>x,z\<rangle> \<in> elts (g 0) \<longrightarrow> \<not>constructible_less M z y)"
  let ?g = "case_nat R (\<lambda>_. B)"
  have fo: "first_order_relation ?P" by synthesize_formula
  have "relation_set A B (\<lambda>x y. ?P L_class x y ?g) \<in> L_class"
    by (rule constructible.definable_relation_closed[OF fo assms])
       (use R(1) assms(2) in \<open>auto simp: image_subset_iff split: nat.splits\<close>)
  moreover have "relation_set A B (\<lambda>x y. ?P L_class x y ?g) = relation_set A B (\<lambda>x y. y=?f x)"
  proof (rule relation_set_cong)
    fix x y assume "x \<in> elts A" "y \<in> elts B"
    have "?S x \<subseteq> L_class" using L_transitive[OF assms(2)] by blast
    from L_least_iff[OF this nz[OF \<open>x\<in>elts A\<close>], of y] L_transitive[OF assms(2)] \<open>y\<in>elts B\<close>
    show "?P L_class x y ?g = (y=?f x)" unfolding L_order_def by auto
  qed
  moreover have "relation_set A B (\<lambda>x y. y=?f x) = VLambda A ?f"
    by (rule relation_set_graph) (use selected in blast)
  ultimately have "VLambda A ?f \<in> L_class" by simp
  moreover have "inj_on ?f (elts A)"
  proof (rule inj_onI)
    fix x y assume "x \<in> elts A" "y \<in> elts A" "?f x=?f y"
    show "x=y" by (rule labels_unique[OF R(2) _ \<open>x\<in>elts A\<close> \<open>y\<in>elts A\<close>, where i="?f x"])
      (use selected[OF \<open>x\<in>elts A\<close>] selected[OF \<open>y\<in>elts A\<close>] \<open>?f x=?f y\<close> in auto)
  qed
  ultimately show "\<exists>f. inj_on f (elts A) \<and> f ` elts A \<subseteq> elts B \<and> VLambda A f \<in> L_class"
    using selected by (intro exI[of _ ?f]) blast
next
  assume "\<exists>f. inj_on f (elts A) \<and> f ` elts A \<subseteq> elts B \<and> VLambda A f \<in> L_class"
  then obtain f where f: "inj_on f (elts A)" "f ` elts A \<subseteq> elts B" "VLambda A f \<in> L_class" by blast
  then show "L_lepoll A B" unfolding L_lepoll_def
    by (intro bexI[of _ "VLambda A f"]) (auto simp: labels_def VLambda_def inj_on_def, force)
qed

lemma L_lepoll_imp_lepoll:
  assumes "A \<in> L_class" "B \<in> L_class" "L_lepoll A B"
  shows "elts A \<lesssim> elts B"
  using assms L_lepoll_iff_injection unfolding lepoll_def by blast

lemma L_lepoll_succ:
  assumes "Ord a" "\<omega> \<le> a"
  shows "L_lepoll (succ a) a"
proof -
  let ?f = "\<lambda>x. if x=a then 0 else if x \<in> elts \<omega> then succ x else x"
  have a: "a \<in> L_class" by (rule ordinal_in_L[OF assms(1)])
  have notin: "a \<notin> elts \<omega>" using assms by (metis Ord_\<omega> OrdmemD less_le_not_le)
  have into: "?f x \<in> elts a" if "x \<in> elts (succ a)" for x
    using that assms by (auto intro: vsubsetD[OF assms(2)])
  have inj: "inj_on ?f (elts (succ a))" using notin by (auto simp: inj_on_def split: if_splits)
  let ?P = "\<lambda>M x y g. (x=g 0 \<and> y=0) \<or> (x \<noteq> g 0 \<and> ((x \<in> elts (g 1) \<and> y=succ x) \<or> (x \<notin> elts (g 1) \<and> y=x)))"
  let ?g = "case_nat a (\<lambda>_. \<omega>)"
  have fo: "first_order_relation ?P" by synthesize_formula
  have "relation_set (succ a) a (\<lambda>x y. ?P L_class x y ?g) \<in> L_class"
    by (rule constructible.definable_relation_closed[OF fo ordinal_in_L[OF Ord_succ[OF assms(1)]] a])
       (use a constructible.omega_closed in \<open>auto simp: image_subset_iff split: nat.splits\<close>)
  moreover have "relation_set (succ a) a (\<lambda>x y. ?P L_class x y ?g) = VLambda (succ a) ?f"
    by (rule trans[OF relation_set_cong relation_set_graph[OF into]]) auto
  ultimately have "VLambda (succ a) ?f \<in> L_class" by simp
  moreover have "?f ` elts (succ a) \<subseteq> elts a" by (rule image_subsetI, rule into)
  ultimately show ?thesis unfolding L_lepoll_iff_injection[OF ordinal_in_L[OF Ord_succ[OF assms(1)]] a]
    using inj by blast
qed

text \<open>The Hartogs ordinal uses injections belonging to the constructible
  universe. In particular, its value at an infinite ordinal is the successor
  cardinal computed in that inner model.\<close>

definition L_hartogs where
  "L_hartogs A = (LEAST b. Ord b \<and> \<not> L_lepoll b A)"

lemma L_hartogs:
  assumes "A \<in> L_class"
  shows "Ord (L_hartogs A)" "\<not> L_lepoll (L_hartogs A) A"
proof -
  let ?b = "csucc (vcard A)"
  have card: "Card (vcard A)" by (simp add: Card_def)
  have "Ord ?b" using Card_csucc[OF card] by (rule Card_is_Ord)
  have "\<not> L_lepoll ?b A"
  proof
    assume "L_lepoll ?b A"
    from L_lepoll_imp_lepoll[OF ordinal_in_L[OF \<open>Ord ?b\<close>] assms this]
    have "vcard ?b \<le> vcard A" by (rule lepoll_imp_Card_le)
    with Card_cardinal_eq[OF Card_csucc[OF card]] less_csucc[OF card] show False by simp
  qed
  show "Ord (L_hartogs A)" unfolding L_hartogs_def
    by (rule Ord_Least[where k="?b"]) fact+
  show "\<not> L_lepoll (L_hartogs A) A" unfolding L_hartogs_def
    by (rule Ord_LeastI[where k="?b"]) fact+
qed

lemma L_hartogs_le:
  assumes "Ord b" "\<not> L_lepoll b A"
  shows "L_hartogs A \<le> b"
  unfolding L_hartogs_def by (rule Ord_Least_le) (fact assms)+

lemma L_lepoll_ordinal_iff:
  assumes "Ord b" "A \<in> L_class"
  shows "L_lepoll b A \<longleftrightarrow> b \<in> elts (L_hartogs A)"
proof
  assume "L_lepoll b A"
  have "Ord (L_hartogs A)" by (rule L_hartogs(1)[OF assms(2)])
  then have h: "L_hartogs A \<in> L_class" by (rule ordinal_in_L)
  have "\<not> L_hartogs A \<le> b"
  proof
    assume "L_hartogs A \<le> b"
    then have "L_lepoll (L_hartogs A) b" by (rule L_lepoll_subset[OF h ordinal_in_L[OF assms(1)]])
    then have "L_lepoll (L_hartogs A) A"
      by (rule L_lepoll_trans[OF h ordinal_in_L[OF assms(1)] assms(2) _ \<open>L_lepoll b A\<close>])
    with L_hartogs(2)[OF assms(2)] show False by contradiction
  qed
  then show "b \<in> elts (L_hartogs A)"
    by (simp add: Ord_not_le Ord_mem_iff_lt assms \<open>Ord (L_hartogs A)\<close>)
next
  assume "b \<in> elts (L_hartogs A)"
  then have "b < L_hartogs A" by (rule OrdmemD[OF L_hartogs(1)[OF assms(2)]])
  then show "L_lepoll b A" using L_hartogs_le[OF assms(1), of A] by force
qed

lemma L_hartogs_eq_iff:
  assumes "A \<in> L_class"
  shows "h = L_hartogs A \<longleftrightarrow>
    Ord h \<and> \<not> L_lepoll h A \<and> (\<forall>b \<in> elts h. L_lepoll b A)"
proof
  assume "h = L_hartogs A"
  with L_hartogs[OF assms] L_lepoll_ordinal_iff[OF _ assms] Ord_in_Ord
  show "Ord h \<and> \<not> L_lepoll h A \<and> (\<forall>b \<in> elts h. L_lepoll b A)" by blast
next
  assume "Ord h \<and> \<not> L_lepoll h A \<and> (\<forall>b \<in> elts h. L_lepoll b A)"
  then show "h = L_hartogs A"
    using Ord_linear[of h "L_hartogs A"] L_hartogs[OF assms]
      L_lepoll_ordinal_iff[of h A] assms by blast
qed

end
