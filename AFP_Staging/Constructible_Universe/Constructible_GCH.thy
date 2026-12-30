section \<open>The generalized continuum hypothesis in the constructible universe\<close>

theory Constructible_GCH
  imports Constructible_Hull_Codes
begin

lemma L_lepoll_from_image:
  assumes "D \<in> L_class" "B \<in> L_class" "VLambda D f \<in> L_class" "elts B \<subseteq> f ` elts D"
  shows "L_lepoll B D"
proof -
  let ?P = "\<lambda>M y x g. \<langle>x,y\<rangle> \<in> elts (g 0)"
  have fo: "first_order (\<lambda>M e. \<exists>x \<in> M. \<exists>y \<in> M. e 0=\<langle>x,y\<rangle> \<and> ?P M x y (e \<circ> Suc))"
    by (simp only: comp_apply; synthesize_formula)
  have cl: "relation_set B D (\<lambda>y x. \<langle>x,y\<rangle> \<in> elts (VLambda D f)) \<in> L_class"
    by (rule constructible.relation_set_closed[where g="\<lambda>_. VLambda D f", OF fo assms(2,1)]) (use assms(3) in simp)
  show ?thesis by (rule L_lepollI[OF cl]) (use assms(4) in \<open>unfold labels_def, simp only: VLambda_row, blast\<close>)
qed

lemma constructible_ordinal_enumeration:
  assumes A: "A \<in> L_class" and ord: "elts A \<subseteq> ON"
  obtains f where "bij_betw f (elts A) (elts (ordertype (elts A) VWF))" "VLambda A f \<in> L_class"
proof -
  let ?R = "relation_set A A (\<lambda>x y. x \<in> elts y)"
  have fo: "first_order (\<lambda>M e. \<exists>x \<in> M. \<exists>y \<in> M. e 0=\<langle>x,y\<rangle> \<and> x \<in> elts y)" by synthesize_formula
  have R: "?R \<in> L_class" by (rule constructible.relation_set_closed[where P="\<lambda>M x y _. x \<in> elts y" and g="\<lambda>_.A", OF fo A A]) (use A in simp)
  have on: "Ord x" if "x \<in> elts A" for x using ord that by blast
  have rel: "(x,y) \<in> coded_rel ?R \<longleftrightarrow> x \<in> elts A \<and> y \<in> elts A \<and> (x,y) \<in> VWF" for x y
  proof (cases "x \<in> elts A \<and> y \<in> elts A")
    case True then have xy: "Ord x" "Ord y" by (auto intro: on)
    show ?thesis by (simp add: Ord_mem_iff_lt[OF xy] VWF_iff_Ord_less[OF xy])
  qed auto
  have wf: "wf (coded_rel ?R)" by (rule wf_subset[OF wf_VWF], rule subrelI, subst (asm) rel, blast)
  have tr: "trans (coded_rel ?R)" by (rule transI) (simp only: rel, meson transD[OF trans_VWF])
  have to: "total_on (elts A) (coded_rel ?R)" using total_on_VWF[of "elts A"] unfolding total_on_def by (simp only: rel) blast
  interpret C: constructible_wf_relation A ?R by unfold_locales fact+
  have eq: "ordertype (elts A) (coded_rel ?R) = ordertype (elts A) VWF"
    by (rule ordertype_eqI[where f=id, OF wf to small_elts wf_VWF]) (simp_all only: bij_betw_id id_apply rel, blast)
  show thesis by (rule that[OF _ C.ordermap_constructible[OF tr]]) (simp only: eq[symmetric] ordermap_bij[OF wf to small_elts])
qed

lemma internal_early_appearance:
  assumes o: "Ord \<kappa>" and inf: "\<omega> \<le> \<kappa>" and x: "x \<in> L_class" "x \<le> \<kappa>"
  obtains b where "Limit b" "b \<in> elts (L_hartogs \<kappa>)" "x \<in> elts (Llevel b)"
proof -
  have \<kappa>: "\<kappa> \<in> L_class" by (rule ordinal_in_L[OF o])
  obtain a H where h: "elementary_level a" "H \<in> L_class" "elementary_substructure (elts H) (elts (Llevel a))"
    "elts \<kappa> \<subseteq> elts H" "x \<in> elts H" "L_lepoll H \<kappa>" by (rule constructible_small_hull[OF o inf x(1)])
  let ?S = "elts H \<inter> elts a" and ?B = "ZFC_in_HOL.set (elts H \<inter> elts a)"
  let ?b = "ordertype ?S VWF"
  have b: "Limit ?b" and image: "ordermap (elts H) universe_membership ` elts H = elts (Llevel ?b)"
    using restricted_condensation[OF h(1,3)] by blast+
  have a: "Ord a" using h(1) unfolding elementary_level_def by blast
  have fo: "first_order (\<lambda>M e. e 0 \<in> elts ((e \<circ> Suc) 0))" by (simp only: comp_apply; synthesize_formula)
  have B: "?B \<in> L_class"
    using constructible.separate_parameters[where P="\<lambda>M x g. x \<in> elts (g 0)" and g="\<lambda>_.a", OF fo h(2)] ordinal_in_L[OF a]
    by (simp add: Int_def)
  have eB: "elts ?B = ?S" by (simp add: Int_def)
  have ord: "elts ?B \<subseteq> ON" using eB Ord_in_Ord[OF a] by blast
  obtain f where f: "bij_betw f (elts ?B) (elts (ordertype (elts ?B) VWF))" "VLambda ?B f \<in> L_class"
    by (rule constructible_ordinal_enumeration[OF B ord])
  have bL: "?b \<in> L_class" by (rule ordinal_in_L[OF Limit_is_Ord[OF b]])
  have le: "L_lepoll ?b ?B" by (rule L_lepoll_from_image[OF B bL f(2)]) (use f(1)[unfolded bij_betw_def] in \<open>simp only: eB\<close>)
  have "L_lepoll ?b H" by (rule L_lepoll_trans[OF bL B h(2) le L_lepoll_subset[OF B h(2)]]) (auto simp only: less_eq_V_def eB Int_lower1)
  then have "L_lepoll ?b \<kappa>" by (rule L_lepoll_trans[OF bL h(2) \<kappa> _ h(6)])
  then have below: "?b \<in> elts (L_hartogs \<kappa>)" by (simp only: L_lepoll_ordinal_iff[OF Limit_is_Ord[OF b] \<kappa>])
  have "ordermap (elts H) universe_membership x=x" by (rule collapse_fixes_members)
    (use x(2) h(4) collapse_fixes_transitive[OF Ord_is_Transset[OF o] h(4)] in \<open>auto simp: less_eq_V_def\<close>)
  with image imageI[OF h(5), where f="ordermap (elts H) universe_membership"] show thesis by (intro that[OF b below]) simp
qed

definition L_powerset where
  "L_powerset A = ZFC_in_HOL.set {x \<in> L_class. x \<le> A}"

lemma L_powerset:
  assumes "A \<in> L_class"
  shows "L_powerset A \<in> L_class" "elts (L_powerset A) = {x \<in> L_class. x \<le> A}"
  using constructible.internal_powerset[OF assms] unfolding L_powerset_def by (metis set_of_elts)+

lemma L_hartogs_limit:
  assumes o: "Ord \<kappa>" and inf: "\<omega> \<le> \<kappa>"
  shows "Limit (L_hartogs \<kappa>)" "\<kappa> < L_hartogs \<kappa>"
proof -
  let ?h = "L_hartogs \<kappa>"
  have \<kappa>: "\<kappa> \<in> L_class" by (rule ordinal_in_L[OF o])
  have h: "Ord ?h" "\<not>L_lepoll ?h \<kappa>" by (rule L_hartogs[OF \<kappa>])+
  have "\<kappa> \<in> elts ?h" by (simp only: L_lepoll_ordinal_iff[OF o \<kappa>, symmetric] L_lepoll_subset[OF \<kappa> \<kappa> order_refl])
  then show lt: "\<kappa> < ?h" by (rule OrdmemD[OF h(1)])
  show "Limit ?h"
  proof (rule non_succ_LimitI[OF _ h(1)], goal_cases zero succ)
    show "?h \<noteq> 0" using lt by auto
  next
    case (succ a) show ?case
    proof
      assume eq: "succ a=?h"
      have a: "a \<in> elts ?h" by (simp add: eq[symmetric])
      have "Ord a" by (rule Ord_in_Ord[OF h(1) a])
      then have ak: "L_lepoll a \<kappa>" using L_lepoll_ordinal_iff[of a \<kappa>] \<open>\<kappa> \<in> L_class\<close> a by simp
      have "\<kappa> \<le> a" using \<open>\<kappa>\<in>elts ?h\<close> eq in_succ_iff[OF \<open>Ord a\<close>, of \<kappa>] by auto
      then have "\<omega> \<le> a" by (rule order_trans[OF inf])
      then have "L_lepoll ?h a" using L_lepoll_succ[OF \<open>Ord a\<close>] eq by simp
      then have "L_lepoll ?h \<kappa>" by (rule L_lepoll_trans[OF ordinal_in_L[OF h(1)] ordinal_in_L[OF \<open>Ord a\<close>] \<kappa> _ ak])
      with h(2) show False by contradiction
    qed
  qed
qed

theorem constructible_powerset_le_successor:
  assumes o: "Ord \<kappa>" and inf: "\<omega> \<le> \<kappa>"
  shows "L_lepoll (L_powerset \<kappa>) (L_hartogs \<kappa>)"
proof -
  let ?h = "L_hartogs \<kappa>"
  have \<kappa>: "\<kappa> \<in> L_class" by (rule ordinal_in_L[OF o])
  have h: "Ord ?h" by (rule L_hartogs(1)[OF \<kappa>])
  have P: "L_powerset \<kappa> \<in> L_class" by (rule L_powerset(1)[OF \<kappa>])
  have lev: "Llevel ?h \<in> L_class" by (rule constructible.Llevel_closed[OF h ordinal_in_L[OF h]])
  have "L_powerset \<kappa> \<le> Llevel ?h"
  proof (rule vsubsetI)
    fix x assume "x \<in> elts (L_powerset \<kappa>)"
    then have x: "x \<in> L_class" "x \<le> \<kappa>" by (simp_all add: L_powerset(2)[OF \<kappa>])
    obtain b where b: "b \<in> elts ?h" "x \<in> elts (Llevel b)" by (rule internal_early_appearance[OF o inf x]) blast
    show "x \<in> elts (Llevel ?h)" by (rule vsubsetD[OF Llevel_mono[OF less_imp_le[OF OrdmemD[OF h b(1)]]] b(2)])
  qed
  then have "L_lepoll (L_powerset \<kappa>) (Llevel ?h)" by (rule L_lepoll_subset[OF P lev])
  then show ?thesis by (rule L_lepoll_trans[OF P lev ordinal_in_L[OF h] _ L_level_lepoll_internal[OF L_hartogs_limit(1)[OF assms]]])
    (rule order_trans[OF inf less_imp_le[OF L_hartogs_limit(2)[OF assms]]])
qed

subsection \<open>Cantor's theorem and the successor cardinal\<close>

lemma L_Cantor:
  assumes \<kappa>: "\<kappa> \<in> L_class"
  shows "\<not>L_lepoll (L_powerset \<kappa>) \<kappa>"
proof
  let ?P = "L_powerset \<kappa>"
  assume "L_lepoll ?P \<kappa>"
  then obtain f where f: "inj_on f (elts ?P)" "f ` elts ?P \<subseteq> elts \<kappa>" "VLambda ?P f \<in> L_class"
    using L_lepoll_iff_injection[OF L_powerset(1)[OF \<kappa>] \<kappa>] by blast
  let ?test = "\<lambda>M i g. \<exists>s \<in> M. s \<in> elts (g 0) \<and> \<langle>s,i\<rangle> \<in> elts (g 1) \<and> i \<notin> elts s"
  let ?g = "prefix_env [?P,VLambda ?P f] (\<lambda>_.\<kappa>)"
  define D where "D = ZFC_in_HOL.set {i \<in> elts \<kappa>. ?test L_class i ?g}"
  have fo: "first_order (\<lambda>M e. ?test M (e 0) (e \<circ> Suc))" by (simp only: comp_apply; synthesize_formula)
  have d: "D \<in> L_class" unfolding D_def by (rule constructible.separate_parameters[OF fo \<kappa> range_prefix_env]) (use \<kappa> f(3) L_powerset(1)[OF \<kappa>] in auto)
  have "D \<le> \<kappa>" unfolding D_def by (auto simp: less_eq_V_def)
  with d have dp: "D \<in> elts ?P" by (simp only: L_powerset(2)[OF \<kappa>] mem_Collect_eq)
  have fk: "f D \<in> elts \<kappa>" using dp f(2) by blast
  have unique: "s=D" if "s \<in> elts ?P" "f s=f D" for s using f(1) that dp unfolding inj_on_def by blast
  have "f D \<in> elts D \<longleftrightarrow> ?test L_class (f D) ?g" by (subst (2) D_def, simp only: elts_of_set small_Collect small_elts if_True mem_Collect_eq fk simp_thms)
  also have "\<dots> \<longleftrightarrow> f D \<notin> elts D"
  proof
    assume "?test L_class (f D) ?g"
    then obtain s where s: "s \<in> elts ?P" "\<langle>s,f D\<rangle> \<in> elts (VLambda ?P f)" "f D \<notin> elts s"
      by (simp only: prefix_env.simps nat.case One_nat_def; blast)
    have "f s=f D" using s(2) by (simp add: VLambda_row)
    from unique[OF s(1) this] s(3) show "f D \<notin> elts D" by simp
  next
    assume "f D \<notin> elts D"
    then show "?test L_class (f D) ?g" by (rule_tac bexI[of _ D]) (simp_all only: prefix_env.simps nat.case One_nat_def VLambda_row dp d simp_thms)
  qed
  finally show False by blast
qed

lemma L_injection_range:
  assumes A: "A \<in> L_class" and B: "B \<in> L_class" and into: "f ` elts A \<subseteq> elts B" and F: "VLambda A f \<in> L_class"
  shows "ZFC_in_HOL.set (f ` elts A) \<in> L_class"
proof -
  let ?P = "\<lambda>M y g. \<exists>x \<in> M. \<langle>x,y\<rangle> \<in> elts (g 0)"
  have fo: "first_order (\<lambda>M e. ?P M (e 0) (e \<circ> Suc))" by (simp only: comp_apply; synthesize_formula)
  have "ZFC_in_HOL.set {y \<in> elts B. ?P L_class y (\<lambda>_. VLambda A f)} \<in> L_class"
    by (rule constructible.separate_parameters[OF fo B]) (use F in simp)
  moreover have "{y \<in> elts B. ?P L_class y (\<lambda>_. VLambda A f)}=f ` elts A"
    using into L_transitive[OF A] by (simp only: VLambda_row) blast
  ultimately show ?thesis by simp
qed

lemma L_compose_maps:
  assumes "A \<in> L_class" "C \<in> L_class" "VLambda A f \<in> L_class" "VLambda B g \<in> L_class"
    "f ` elts A \<subseteq> elts B" "g ` elts B \<subseteq> elts C" "B \<in> L_class"
  shows "VLambda A (g \<circ> f) \<in> L_class"
proof -
  let ?P = "\<lambda>M x y h. \<exists>z \<in> M. \<langle>x,z\<rangle> \<in> elts (h 0) \<and> \<langle>z,y\<rangle> \<in> elts (h 1)"
  let ?e = "case_nat (VLambda A f) (\<lambda>_.VLambda B g)"
  have fo: "first_order (\<lambda>M e. \<exists>x \<in> M. \<exists>y \<in> M. e 0=\<langle>x,y\<rangle> \<and> ?P M x y (e \<circ> Suc))" by (simp only: comp_apply; synthesize_formula)
  have "relation_set A C (\<lambda>x y. ?P L_class x y ?e) \<in> L_class"
    by (rule constructible.relation_set_closed[OF fo assms(1,2)]) (use assms(3,4) in \<open>auto simp: image_subset_iff split: nat.splits\<close>)
  moreover have "relation_set A C (\<lambda>x y. ?P L_class x y ?e)=VLambda A (g \<circ> f)"
    by (rule trans[OF relation_set_cong relation_set_graph]) (use assms(5,6) L_transitive[OF assms(7)] in \<open>auto simp: VLambda_row\<close>)
  ultimately show ?thesis by simp
qed

text \<open>The image of the constructible injection into the Hartogs ordinal
  is a constructible set of ordinals. Its increasing enumeration also
  belongs to the model. If its order type were smaller than the Hartogs
  ordinal, Cantor's diagonal argument inside the model would give a
  contradiction.\<close>

theorem constructible_GCH_bijection:
  assumes o: "Ord \<kappa>" and "\<omega> \<le> \<kappa>"
  obtains f where "bij_betw f (elts (L_powerset \<kappa>)) (elts (L_hartogs \<kappa>))" "VLambda (L_powerset \<kappa>) f \<in> L_class"
proof -
  let ?P = "L_powerset \<kappa>" and ?h = "L_hartogs \<kappa>"
  have \<kappa>: "\<kappa> \<in> L_class" by (rule ordinal_in_L[OF o])
  have h: "Ord ?h" by (rule L_hartogs(1)[OF \<kappa>])
  have hL: "?h \<in> L_class" by (rule ordinal_in_L[OF h])
  have P: "?P \<in> L_class" by (rule L_powerset(1)[OF \<kappa>])
  obtain f where f: "inj_on f (elts ?P)" "f ` elts ?P \<subseteq> elts ?h" "VLambda ?P f \<in> L_class"
    using constructible_powerset_le_successor[OF assms] L_lepoll_iff_injection[OF P hL] by blast
  let ?B = "ZFC_in_HOL.set (f ` elts ?P)" and ?b = "ordertype (f ` elts ?P) VWF"
  have B: "?B \<in> L_class" by (rule L_injection_range[OF P hL f(2,3)])
  have eb: "elts ?B=f ` elts ?P" by simp
  have ord: "elts ?B \<subseteq> ON" using f(2) Ord_in_Ord[OF h] by auto
  obtain g where g: "bij_betw g (elts ?B) (elts (ordertype (elts ?B) VWF))" "VLambda ?B g \<in> L_class"
    by (rule constructible_ordinal_enumeration[OF B ord])
  have bij: "bij_betw (g \<circ> f) (elts ?P) (elts ?b)"
    by (rule bij_betw_trans[where B="elts ?B"]) (simp add: bij_betw_def f(1), use g(1) in \<open>simp only: eb\<close>)
  have ob: "Ord ?b" by simp
  have bL: "?b \<in> L_class" by (rule ordinal_in_L[OF ob])
  have cl: "VLambda ?P (g \<circ> f) \<in> L_class" by (rule L_compose_maps[OF P bL f(3) g(2) _ _ B])
    (use g(1)[unfolded bij_betw_def] in auto)
  have "?b=?h"
  proof (rule ccontr)
    assume "?b \<noteq> ?h"
    with ordertype_le_Ord[OF h f(2)] have "?b \<in> elts ?h" by (simp add: Ord_mem_iff_lt[OF ob h] order_less_le)
    then have "L_lepoll ?b \<kappa>" by (simp only: L_lepoll_ordinal_iff[OF ob \<kappa>])
    moreover have "L_lepoll ?P ?b" unfolding L_lepoll_iff_injection[OF P bL]
      by (intro exI[of _ "g \<circ> f"]) (use cl bij[unfolded bij_betw_def] in auto)
    ultimately have "L_lepoll ?P \<kappa>" by (intro L_lepoll_trans[OF P bL \<kappa>]) assumption+
    with L_Cantor[OF \<kappa>] show False by contradiction
  qed
  with bij cl show thesis by (intro that[where f="g \<circ> f"]) auto
qed

corollary constructible_CH_bijection:
  obtains f where "bij_betw f (elts (L_powerset \<omega>)) (elts (L_hartogs \<omega>))" "VLambda (L_powerset \<omega>) f \<in> L_class"
  by (rule constructible_GCH_bijection[OF Ord_\<omega> order_refl that])

subsection \<open>The first-order sentence\<close>

definition cardinal_le_in where
  "cardinal_le_in M A B \<longleftrightarrow> (\<exists>R \<in> M.
    (\<forall>x \<in> M. x \<in> elts A \<longrightarrow> (\<exists>i \<in> M. i \<in> elts B \<and> reads M R x i)) \<and>
    (\<forall>i \<in> M. i \<in> elts B \<longrightarrow> (\<forall>x \<in> M. x \<in> elts A \<longrightarrow> (\<forall>y \<in> M. y \<in> elts A \<longrightarrow>
         \<langle>x,i\<rangle> \<in> elts R \<and> \<langle>y,i\<rangle> \<in> elts R \<longrightarrow> x=y))))"

lemma fo_cardinal_le [first_order_intros]: "first_order (\<lambda>M e. cardinal_le_in M (e i) (e j))"
  unfolding cardinal_le_in_def by synthesize_formula

lemma cardinal_le_in_L:
  assumes "A \<in> L_class" "B \<in> L_class"
  shows "cardinal_le_in L_class A B \<longleftrightarrow> L_lepoll A B"
proof
  assume "cardinal_le_in L_class A B"
  then obtain R where R: "R \<in> L_class"
    "\<forall>x \<in> L_class. x \<in> elts A \<longrightarrow> (\<exists>i \<in> L_class. i \<in> elts B \<and> reads L_class R x i)"
    "\<forall>i \<in> L_class. i \<in> elts B \<longrightarrow> (\<forall>x \<in> L_class. x \<in> elts A \<longrightarrow> (\<forall>y \<in> L_class. y \<in> elts A \<longrightarrow>
        \<langle>x,i\<rangle> \<in> elts R \<and> \<langle>y,i\<rangle> \<in> elts R \<longrightarrow> x=y))" unfolding cardinal_le_in_def by blast
  show "L_lepoll A B" unfolding L_lepoll_def labels_def
    by (rule bexI[OF _ R(1)], rule conjI)
       (use R(2) L_transitive[OF assms(1)] in \<open>unfold reads_def, blast\<close>,
        use R(3) L_transitive[OF assms(1)] L_transitive[OF assms(2)] in blast)
next
  assume "L_lepoll A B"
  then obtain f where f: "inj_on f (elts A)" "f ` elts A \<subseteq> elts B" "VLambda A f \<in> L_class"
    using L_lepoll_iff_injection[OF assms] by blast
  have row: "reads L_class (VLambda A f) x (f x)" if "x \<in> elts A" for x
    using that by (simp add: reads_def VLambda_row)
  show "cardinal_le_in L_class A B" unfolding cardinal_le_in_def
    by (rule bexI[OF _ f(3)], intro conjI)
       (use row f(2) L_transitive[OF assms(2)] in blast,
        use f(1) in \<open>simp only: VLambda_row inj_on_def, blast\<close>)
qed

definition hartogs_in where
  "hartogs_in M \<kappa> h \<longleftrightarrow> Ord h \<and> \<not>cardinal_le_in M h \<kappa> \<and>
    (\<forall>b \<in> M. b \<in> elts h \<longrightarrow> cardinal_le_in M b \<kappa>)"

lemma fo_hartogs_in [first_order_intros]: "first_order (\<lambda>M e. hartogs_in M (e i) (e j))"
  unfolding hartogs_in_def by synthesize_formula

lemma hartogs_in_L:
  assumes \<kappa>: "\<kappa> \<in> L_class"
  shows "hartogs_in L_class \<kappa> (L_hartogs \<kappa>)"
proof -
  have o: "Ord (L_hartogs \<kappa>)" by (rule L_hartogs(1)[OF \<kappa>])
  have "cardinal_le_in L_class b \<kappa>" if "b \<in> elts (L_hartogs \<kappa>)" for b
    using L_lepoll_ordinal_iff[OF Ord_in_Ord[OF o that] \<kappa>] cardinal_le_in_L[OF ordinal_in_L[OF Ord_in_Ord[OF o that]] \<kappa>] that by simp
  then show ?thesis unfolding hartogs_in_def using o L_hartogs(2)[OF \<kappa>] cardinal_le_in_L[OF ordinal_in_L[OF o] \<kappa>] by blast
qed

lemma hartogs_in_L_iff:
  assumes \<kappa>: "\<kappa> \<in> L_class" and h: "h \<in> L_class"
  shows "hartogs_in L_class \<kappa> h \<longleftrightarrow> h=L_hartogs \<kappa>"
proof
  assume H: "hartogs_in L_class \<kappa> h"
  then have o: "Ord h" and fail: "\<not>cardinal_le_in L_class h \<kappa>" unfolding hartogs_in_def by blast+
  have a: "Ord (L_hartogs \<kappa>)" by (rule L_hartogs(1)[OF \<kappa>])
  have "h \<notin> elts (L_hartogs \<kappa>)" using fail cardinal_le_in_L[OF h \<kappa>] L_lepoll_ordinal_iff[OF o \<kappa>] by simp
  moreover have "L_hartogs \<kappa> \<notin> elts h" using H L_hartogs(2)[OF \<kappa>] cardinal_le_in_L[OF ordinal_in_L[OF a] \<kappa>]
    ordinal_in_L[OF a] unfolding hartogs_in_def by blast
  ultimately show "h=L_hartogs \<kappa>" using Ord_linear[OF o a] by blast
qed (simp add: hartogs_in_L[OF \<kappa>])

definition GCH_at where
  "GCH_at M \<kappa> \<longleftrightarrow> ((Ord \<kappa> \<and> (\<exists>w \<in> M. w=\<omega> \<and> w \<le> \<kappa>)) \<longrightarrow>
    (\<exists>P \<in> M. (\<forall>x \<in> M. x \<in> elts P \<longleftrightarrow> x \<le> \<kappa>) \<and> (\<exists>h \<in> M. hartogs_in M \<kappa> h \<and>
       cardinal_le_in M P h \<and> cardinal_le_in M h P)))"

lemma fo_GCH_at: "first_order (\<lambda>M e. GCH_at M (e i))" unfolding GCH_at_def by synthesize_formula

definition GCH_fm where "GCH_fm = universal_sentence GCH_at"

lemma GCH_sentence: "free_variables GCH_fm = {}" unfolding GCH_fm_def by (rule universal_sentence_closed)

theorem L_satisfies_GCH: "set_satisfies L_class e GCH_fm"
proof (unfold GCH_fm_def constructible.universal_sentence_iff[OF fo_GCH_at] GCH_at_def, intro ballI impI)
  fix \<kappa> assume \<kappa>: "\<kappa> \<in> L_class" and "Ord \<kappa> \<and> (\<exists>w \<in> L_class. w=\<omega> \<and> w \<le> \<kappa>)"
  then have "Ord \<kappa>" "\<omega> \<le> \<kappa>" by auto
  let ?P = "L_powerset \<kappa>" and ?h = "L_hartogs \<kappa>"
  have P: "?P \<in> L_class" and h: "?h \<in> L_class" by (rule L_powerset(1)[OF \<kappa>], rule ordinal_in_L[OF L_hartogs(1)[OF \<kappa>]])
  obtain f where f: "bij_betw f (elts ?P) (elts ?h)" "VLambda ?P f \<in> L_class" by (rule constructible_GCH_bijection[OF \<open>Ord \<kappa>\<close> \<open>\<omega> \<le> \<kappa>\<close>])
  have rev: "L_lepoll ?h ?P" by (rule L_lepoll_from_image[OF P h f(2)]) (use f(1) in \<open>simp add: bij_betw_def\<close>)
  show "\<exists>P \<in> L_class. (\<forall>x \<in> L_class. (x \<in> elts P) = (x \<le> \<kappa>)) \<and> (\<exists>h \<in> L_class. hartogs_in L_class \<kappa> h \<and> cardinal_le_in L_class P h \<and> cardinal_le_in L_class h P)"
  proof (rule bexI[OF _ P], rule conjI)
    show "\<forall>x \<in> L_class. (x \<in> elts ?P)=(x \<le> \<kappa>)" by (simp add: L_powerset(2)[OF \<kappa>])
    show "\<exists>h \<in> L_class. hartogs_in L_class \<kappa> h \<and> cardinal_le_in L_class ?P h \<and> cardinal_le_in L_class h ?P"
      by (rule bexI[OF _ h]) (simp only: hartogs_in_L[OF \<kappa>] cardinal_le_in_L[OF P h] cardinal_le_in_L[OF h P] constructible_powerset_le_successor[OF \<open>Ord \<kappa>\<close> \<open>\<omega> \<le> \<kappa>\<close>] rev simp_thms)
  qed
qed

subsection \<open>Ambient cardinal arithmetic\<close>

theorem constructible_subset_in_small_level:
  assumes card: "InfCard \<kappa>" and x: "x \<in> L_class" "x \<le> \<kappa>"
  obtains b where "Limit b" "b < csucc \<kappa>" "x \<in> elts (Llevel b)"
proof -
  have c: "Card \<kappa>" and inf: "\<omega> \<le> \<kappa>" using card by (auto simp: InfCard_def)
  have o: "Ord \<kappa>" by (rule Card_is_Ord[OF c])
  have \<kappa>: "\<kappa> \<in> L_class" by (rule ordinal_in_L[OF o])
  obtain b where b: "Limit b" "b \<in> elts (L_hartogs \<kappa>)" "x \<in> elts (Llevel b)" by (rule internal_early_appearance[OF o inf x])
  have "Ord b" by (rule Limit_is_Ord[OF b(1)])
  with b(2) have "L_lepoll b \<kappa>" by (simp add: L_lepoll_ordinal_iff[OF _ \<kappa>])
  then have "elts b \<lesssim> elts \<kappa>" by (rule L_lepoll_imp_lepoll[OF ordinal_in_L[OF \<open>Ord b\<close>] \<kappa>])
  then have "b < csucc \<kappa>" using lt_csucc_iff[OF \<open>Ord b\<close> c] lepoll_cardinal_le[OF _ o] by blast
  then show thesis by (rule that[OF b(1) _ b(3)])
qed

corollary constructible_powerset_stage:
  assumes "InfCard \<kappa>"
  shows "{x \<in> L_class. x \<le> \<kappa>} = {x \<in> elts (Llevel (csucc \<kappa>)). x \<le> \<kappa>}"
proof -
  have "Ord (csucc \<kappa>)" using assms Card_csucc Card_is_Ord unfolding InfCard_def by blast
  have "x \<in> elts (Llevel (csucc \<kappa>))" if "x \<in> L_class" "x \<le> \<kappa>" for x
  proof -
    obtain b where "b < csucc \<kappa>" "x \<in> elts (Llevel b)"
      by (rule constructible_subset_in_small_level[OF assms \<open>x \<in> L_class\<close> \<open>x \<le> \<kappa>\<close>]) blast
    then show ?thesis using Llevel_mono[OF less_imp_le[OF \<open>b < csucc \<kappa>\<close>]] by auto
  qed
  with Llevel_subset[OF \<open>Ord (csucc \<kappa>)\<close>] show ?thesis by blast
qed

theorem V_equals_L_imp_GCH:
  assumes "V_equals_L" "InfCard \<kappa>"
  shows "vcard (VPow \<kappa>) = csucc \<kappa>"
proof -
  have card: "Card \<kappa>" using assms(2) by (simp add: InfCard_def)
  have "elts (VPow \<kappa>) \<subseteq> elts (Llevel (csucc \<kappa>))"
    using constructible_powerset_stage[OF assms(2)] assms(1) unfolding V_equals_L_def by auto
  then have "elts (VPow \<kappa>) \<lesssim> elts (Llevel (csucc \<kappa>))" by (rule subset_imp_lepoll)
  also have "\<dots> \<approx> elts (csucc \<kappa>)" by (rule infinite_Llevel_eqpoll)
    (use InfCard_csucc[OF assms(2), unfolded InfCard_iff] in \<open>auto intro: Card_is_Ord\<close>)
  finally have "vcard (VPow \<kappa>) \<le> csucc \<kappa>" by (rule lepoll_cardinal_le) (simp add: card Card_is_Ord)
  moreover have "\<kappa> < vcard (VPow \<kappa>)" by (rule greater_Card[OF card])
  moreover have "Card (vcard (VPow \<kappa>))" by (simp add: Card_def)
  ultimately show ?thesis using csucc_le[of "vcard (VPow \<kappa>)" \<kappa>] Card_is_Ord[OF card]
    by (auto simp: Ord_mem_iff_lt)
qed

end
