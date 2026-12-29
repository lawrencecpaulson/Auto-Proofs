section \<open>Choice in the constructible universe\<close>

theory Constructible_Choice
  imports Constructible_Wellorder
begin

definition L_least where
  "L_least S = some_elem (minimal_elements L_order S)"

lemma L_least:
  assumes "S \<noteq> {}"
  shows "L_least S \<in> S" "\<And>y. y\<in>S \<Longrightarrow> (y,L_least S)\<notin>L_order"
  using choose_minimal_mem[OF L_wellorder(1) assms]
  unfolding L_least_def minimal_elements_def by auto

lemma L_least_iff:
  assumes "S\<subseteq>L_class" "S\<noteq>{}"
  shows "x\<in>S \<and> (\<forall>y\<in>S. (y,x)\<notin>L_order) \<longleftrightarrow> x=L_least S"
  using minimal_element_iff[OF L_wellorder(1) assms(2) L_wellorder(3) assms(1), of x]
  by (simp add: L_least_def minimal_elements_def)

definition least_member where
  "least_member M A x \<longleftrightarrow> x\<in>elts A \<and> (\<forall>y\<in>M. y\<in>elts A \<longrightarrow> \<not>constructible_less M y x)"

lemma fo_least_member [first_order_intros]: "first_order (\<lambda>M e. least_member M (e a) (e i))"
  unfolding least_member_def by synthesize_formula

lemma least_member_iff:
  assumes "A\<in>L_class" "elts A \<noteq> {}"
  shows "least_member L_class A x \<longleftrightarrow> x=L_least (elts A)"
  unfolding least_member_def L_least_iff[OF L_transitive[OF assms(1)] assms(2), symmetric] L_order_def
  using L_transitive[OF assms(1)] by blast

definition choice_graph where
  "choice_graph M A F \<longleftrightarrow>
    (\<forall>p\<in>M. p\<in>elts F \<longrightarrow> (\<exists>u\<in>M. u\<in>elts A \<and> (\<exists>v\<in>M. v\<in>elts u \<and> p=\<langle>u,v\<rangle>))) \<and>
    (\<forall>u\<in>M. u\<in>elts A \<longrightarrow> (\<exists>v\<in>M. v\<in>elts u \<and> reads M F u v))"

definition choice_at where
  "choice_at M A \<longleftrightarrow> ((\<forall>u\<in>M. u\<in>elts A \<longrightarrow> (\<exists>v\<in>M. v\<in>elts u)) \<longrightarrow> (\<exists>F\<in>M. choice_graph M A F))"

lemma fo_choice_at: "first_order (\<lambda>M e. choice_at M (e i))"
  unfolding choice_at_def choice_graph_def by synthesize_formula

lemma (in transitive_ZF) choice_graph_iff:
  assumes "A\<in>M" "F\<in>M"
  shows "choice_graph M A F \<longleftrightarrow> (\<exists>f. (\<forall>u\<in>elts A. f u\<in>elts u) \<and> elts F=(\<lambda>u. \<langle>u,f u\<rangle>) ` elts A)"
    (is "?lhs \<longleftrightarrow> ?rhs")
proof
  assume graph: ?lhs
  then have "\<forall>u\<in>elts A. \<exists>v. v\<in>elts u \<and> reads M F u v"
    unfolding choice_graph_def using transitive[OF assms(1)] by blast
  from bchoice[OF this] obtain f where f: "\<And>u. u\<in>elts A \<Longrightarrow> f u\<in>elts u \<and> reads M F u (f u)" by blast
  have "elts F=(\<lambda>u. \<langle>u,f u\<rangle>) ` elts A"
  proof (rule equalityI)
    show "elts F \<subseteq> (\<lambda>u. \<langle>u,f u\<rangle>) ` elts A"
    proof
      fix p assume "p\<in>elts F"
      with graph transitive[OF assms(2)] obtain u v where "u\<in>elts A" "v\<in>M" "p=\<langle>u,v\<rangle>" unfolding choice_graph_def by blast
      with f[OF \<open>u\<in>elts A\<close>] \<open>p\<in>elts F\<close> show "p\<in>(\<lambda>u. \<langle>u,f u\<rangle>) ` elts A" unfolding reads_def by force
    qed
  qed (use f in \<open>auto simp: reads_def\<close>)
  with f show ?rhs by blast
next
  assume ?rhs
  then obtain f where f: "\<forall>u\<in>elts A. f u\<in>elts u" "elts F=(\<lambda>u. \<langle>u,f u\<rangle>) ` elts A" by blast
  have "f u \<in> M" if "u\<in>elts A" for u using that f(1) transitive[OF assms(1)] transitive by blast
  then show ?lhs unfolding choice_graph_def reads_def f(2) using transitive[OF assms(1)] f(1) by auto
qed

definition choice_fm where "choice_fm = universal_sentence choice_at"

lemma choice_sentence: "free_variables choice_fm = {}" unfolding choice_fm_def by (rule universal_sentence_closed)

lemma (in transitive_ZF) choice_fm_iff:
  "set_satisfies M e choice_fm \<longleftrightarrow> (\<forall>A\<in>M. (\<forall>u\<in>elts A. elts u\<noteq>{}) \<longrightarrow> (\<exists>F\<in>M. choice_graph M A F))"
proof -
  have "(\<forall>u\<in>M. u\<in>elts A \<longrightarrow> (\<exists>v\<in>M. v\<in>elts u)) \<longleftrightarrow> (\<forall>u\<in>elts A. elts u\<noteq>{})" if "A\<in>M" for A
    using transitive[OF that] transitive by blast
  then show ?thesis unfolding choice_fm_def universal_sentence_iff[OF fo_choice_at] choice_at_def by blast
qed

theorem constructible_choice_function:
  assumes "A\<in>L_class" and nonempty: "\<And>u. u\<in>elts A \<Longrightarrow> elts u\<noteq>{}"
  obtains F where "F\<in>L_class" "elts F = (\<lambda>u. \<langle>u,L_least (elts u)\<rangle>) ` elts A"
    "\<And>u. u\<in>elts A \<Longrightarrow> L_least (elts u)\<in>elts u"
proof -
  let ?f = "\<lambda>u. \<langle>u,L_least (elts u)\<rangle>"
  have inside: "u\<in>L_class" if "u\<in>elts A" for u using assms(1) that L_transitive by blast
  have pick: "L_least (elts u)\<in>elts u" if "u\<in>elts A" for u by (intro L_least nonempty that)
  have cl: "L_least (elts u)\<in>L_class" if "u\<in>elts A" for u using pick[OF that] L_transitive[OF inside[OF that]] by blast
  have "first_order (\<lambda>M e. \<exists>v\<in>M. least_member M (e 0) v \<and> e 1=\<langle>e 0,v\<rangle>)" by synthesize_formula
  then have "ZFC_in_HOL.set (?f ` elts A)\<in>L_class"
    by (rule constructible.replace_binary[OF _ assms(1)]) (auto simp: constructible.pair_closed[OF inside cl, simplified] least_member_iff[OF inside nonempty] cl[simplified])
  with pick show thesis by (rule_tac that[where F="ZFC_in_HOL.set (?f ` elts A)"]) auto
qed

theorem L_satisfies_AC: "set_satisfies L_class e choice_fm"
proof (unfold constructible.choice_fm_iff, intro ballI impI)
  fix A assume "A\<in>L_class" and nz: "\<forall>u\<in>elts A. elts u\<noteq>{}"
  obtain F where "F\<in>L_class" "elts F=(\<lambda>u. \<langle>u,L_least (elts u)\<rangle>) ` elts A"
    "\<And>u. u\<in>elts A \<Longrightarrow> L_least (elts u)\<in>elts u"
    by (rule constructible_choice_function[OF \<open>A\<in>L_class\<close>]) (use nz in auto)
  then have "choice_graph L_class A F" unfolding constructible.choice_graph_iff[OF \<open>A\<in>L_class\<close> \<open>F\<in>L_class\<close>]
    by (intro exI[of _ "\<lambda>u. L_least (elts u)"]) auto
  with \<open>F\<in>L_class\<close> show "\<exists>F\<in>L_class. choice_graph L_class A F" by blast
qed

lemma (in transitive_ZF) choice_function_iff:
  assumes "A \<in> M"
  shows "(\<exists>F\<in>M. choice_graph M A F) \<longleftrightarrow>
         (\<exists>f. (\<forall>u\<in>elts A. f u\<in>elts u) \<and> ZFC_in_HOL.set ((\<lambda>u. \<langle>u,f u\<rangle>) ` elts A) \<in> M)"
proof -
  have "(\<exists>F\<in>M. elts F = g ` elts A) \<longleftrightarrow> ZFC_in_HOL.set (g ` elts A) \<in> M" for g
    by (metis elts_of_set replacement small_elts set_of_elts)
  then show ?thesis using choice_graph_iff[OF assms] by metis
qed

lemma (in transitive_ZF) choice_iff_ZFC: "set_satisfies M e choice_fm \<longleftrightarrow> transitive_ZFC M"
  by (simp add: choice_fm_iff choice_function_iff transitive_ZFC_def
      transitive_ZFC_axioms_def transitive_ZF_axioms Ball_def)

lemma (in transitive_ZFC) choice: "set_satisfies M e choice_fm"
  using choice_iff_ZFC transitive_ZFC_axioms by blast

interpretation constructible: transitive_ZFC L_class
  using constructible.choice_iff_ZFC L_satisfies_AC by blast

theorem L_is_inner_model: "transitive_ZFC L_class \<and> ON \<subseteq> L_class \<and> set_satisfies L_class e V_equals_L_fm"
  using constructible.transitive_ZFC_axioms ordinals_constructible L_satisfies_V_equals_L by blast


theorem constructible_wellorders:
  assumes "A\<in>L_class"
  obtains R where "R\<in>L_class" "elts R = (\<lambda>(x,y). \<langle>x,y\<rangle>) ` (L_order \<inter> (elts A \<times> elts A))"
proof -
  let ?S = "(\<lambda>(x,y). \<langle>x,y\<rangle>) ` (L_order \<inter> (elts A \<times> elts A))"
  have eq: "?S = {z\<in>elts (vtimes A A). \<exists>x\<in>L_class. \<exists>y\<in>L_class. z=\<langle>x,y\<rangle> \<and> constructible_less L_class x y}"
    by (auto simp: elts_VSigma L_order_def image_iff)
  have fo: "first_order (\<lambda>M e. \<exists>x\<in>M. \<exists>y\<in>M. e 0=\<langle>x,y\<rangle> \<and> constructible_less M x y)" by synthesize_formula
  have "ZFC_in_HOL.set ?S\<in>L_class" unfolding eq
    using transitive_ZF.separate_formula[OF constructible.transitive_ZF_axioms fo transitive_ZF.product_closed[OF constructible.transitive_ZF_axioms assms assms],
      where e="\<lambda>_. A" and v=0] assms by simp
  moreover have "small ?S" unfolding eq by simp
  ultimately show thesis by (rule_tac that[where R="ZFC_in_HOL.set ?S"]) auto
qed

end
