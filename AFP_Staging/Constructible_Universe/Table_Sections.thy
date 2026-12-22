section \<open>Definable subsets in transitive models\<close>

theory Table_Sections
  imports Definability_Stages
begin

subsection \<open>Definable subsets in a transitive model\<close>

lemma extensionality_on:
  assumes "elts a \<subseteq> M" "elts b \<subseteq> M"
  shows "(\<forall>x\<in>M. x \<in> elts a \<longleftrightarrow> x \<in> elts b) \<longleftrightarrow> a = b"
  using assms by (auto intro: ZFC_in_HOL.ext)

locale transitive_separation =
  fixes M :: "V set"
  assumes transitive: "A \<in> M \<Longrightarrow> elts A \<subseteq> M"
    and separation: "\<lbrakk>A \<in> M; range e \<subseteq> M\<rbrakk> \<Longrightarrow>
      ZFC_in_HOL.set {x \<in> elts A. set_satisfies M (e(v := x)) p} \<in> M"
begin

text \<open>Only the variables occurring free need the values supplied by the
  parameter list. The set being separated supplies a default inside the model.\<close>

theorem definable_subset_closed:
  assumes "A \<in> M" "X \<in> elts (Def A)"
  shows "X \<in> M"
proof -
  obtain p bs where "defines_subset A p bs X" using assms by (auto simp: mem_Def_iff)
  then have params: "list.set bs \<subseteq> elts A" and support: "free_variables p \<subseteq> {..<Suc (length bs)}"
    and X: "elts X = {x \<in> elts A. set_satisfies (elts A) ((!) (x # bs)) p}"
    by (simp_all add: defines_subset_def)
  let ?b = "\<lambda>i. if i < length bs then bs!i else A"
  let ?e = "case_nat A (case_nat A ?b)"
  have "range ?e \<subseteq> M"
  proof
    fix a assume "a \<in> range ?e"
    then obtain n where "a = ?e n" by blast
    moreover have "?e n \<in> M"
      using params transitive[OF \<open>A \<in> M\<close>] \<open>A \<in> M\<close>
      by (cases n; simp; rename_tac i; case_tac i) (auto intro: nth_mem)
    ultimately show "a \<in> M" by simp
  qed
  then have closed: "ZFC_in_HOL.set {x \<in> elts A. set_satisfies M
                          (?e(1 := x)) (relativize p)} \<in> M"
    by (rule separation[OF \<open>A \<in> M\<close>])
  have update: "?e(1 := x) = case_nat A (case_nat x ?b)" for x
    by (rule HOL.ext, rename_tac n, case_tac n) (auto split: nat.splits)
  have agree: "set_satisfies (elts A) (case_nat x ?b) p =
               set_satisfies (elts A) ((!) (x # bs)) p" for x
  proof (rule satisfies_cong)
    fix i assume "i \<in> free_variables p"
    with support have "i < Suc (length bs)" by blast
    then show "case_nat x ?b i = (x # bs)!i" by (cases i) auto
  qed
  from closed show ?thesis
    by (simp only: update relativize_to_set[OF \<open>A \<in> M\<close> transitive] agree X[symmetric] set_of_elts)
qed

end

interpretation universe: transitive_separation UNIV
  by unfold_locales simp_all

subsection \<open>Collecting sections inside a transitive model\<close>

abbreviation fm_or where "fm_or p q \<equiv> Neg (Conj (Neg p) (Neg q))"
abbreviation fm_iff where "fm_iff p q \<equiv> Conj (fm_or (Neg p) q) (fm_or (Neg q) p)"

lemma satisfies_bounded_exists:
  assumes "i \<noteq> j" "elts (e j) \<subseteq> M"
  shows "set_satisfies M e (fm_bex i j p) \<longleftrightarrow>
         (\<exists>a \<in> elts (e j). set_satisfies M (e(i := a)) p)"
  using assms by auto

lemma satisfies_bounded_all:
  assumes "i \<noteq> j" "elts (e j) \<subseteq> M"
  shows "set_satisfies M e (fm_ball i j p) \<longleftrightarrow>
         (\<forall>a \<in> elts (e j). set_satisfies M (e(i := a)) p)"
  using assms by auto

lemma satisfies_iff_connective:
  "Membership_Logic.satisfies D r e (fm_iff p q) \<longleftrightarrow>
    (Membership_Logic.satisfies D r e p \<longleftrightarrow> Membership_Logic.satisfies D r e q)"
  by auto

definition doubleton_fm where
  "doubleton_fm z i j w =
     Conj (Member i z) (Conj (Member j z) (fm_ball w z (fm_or (Equal w i) (Equal w j))))"

lemma bounded_doubleton: "w \<noteq> z \<Longrightarrow> bounded (doubleton_fm z i j w)"
  unfolding doubleton_fm_def by (intro bounded.intros)

lemma satisfies_doubleton:
  assumes "w \<notin> {z,i,j}"
  shows "set_satisfies UNIV e (doubleton_fm z i j w) \<longleftrightarrow>
         e z = ZFC_in_HOL.set {e i,e j}"
proof -
  have "e z = ZFC_in_HOL.set {e i,e j} \<longleftrightarrow> elts (e z) = {e i,e j}"
    by (metis elts_of_set small_upair set_of_elts)
  with assms show ?thesis by (auto simp: doubleton_fm_def)
qed

text \<open>Variable 3 holds the relation, 4 the parameter tuple and 5 the
  element being tested. The witnesses are the Kuratowski pair and its two
  members, all bounded by sets already supplied.\<close>

definition pair_member_fm where
  "pair_member_fm = fm_bex 6 3 (fm_bex 7 6 (fm_bex 8 6
    (Conj (doubleton_fm 7 5 5 9) (Conj (doubleton_fm 8 5 4 9) (doubleton_fm 6 7 8 9)))))"

lemma bounded_pair_member: "bounded pair_member_fm"
  unfolding pair_member_fm_def by (auto intro!: bounded.intros bounded_doubleton)

lemma satisfies_pair_member:
  "set_satisfies UNIV e pair_member_fm \<longleftrightarrow>
   \<langle>e 5,e 4\<rangle> \<in> elts (e 3)"
  unfolding pair_member_fm_def
  by (simp add: satisfies_doubleton vpair_def')

definition section_fm where
  "section_fm = fm_bex 3 2 (Membership_Logic.Exists 4 (fm_ball 5 1 (fm_iff (Member 5 0) pair_member_fm)))"

definition section_collection_fm where
  "section_collection_fm = Neg (Membership_Logic.Exists 0 (Neg (fm_iff (Member 0 10)
                         (Conj (fm_ball 5 0 (Member 5 1)) section_fm))))"

context transitive_separation
begin

lemma satisfies_section:
  assumes "range e \<subseteq> M"
  shows "set_satisfies M e section_fm \<longleftrightarrow>
    (\<exists>R \<in> elts (e 2). \<exists>b \<in> M. \<forall>x \<in> elts (e 1). x \<in> elts (e 0) \<longleftrightarrow> \<langle>x,b\<rangle> \<in> elts R)"
proof -
  have pair: "set_satisfies M (e(3 := R, 4 := b, 5 := x)) pair_member_fm
              \<longleftrightarrow> \<langle>x,b\<rangle> \<in> elts R" if "R \<in> M" "b \<in> M" "x \<in> M" for R b x
  proof -
    have "range (e(3 := R, 4 := b, 5 := x)) \<subseteq> M"
      using that assms by (auto simp: image_subset_iff)
    from bounded_absolute[OF bounded_pair_member this transitive] show ?thesis
      by (simp add: satisfies_pair_member)
  qed
  have domain: "elts (e i) \<subseteq> M" for i using assms transitive by blast
  have pointwise: "set_satisfies M (e(3 := R, 4 := b))
                    (fm_ball 5 1 (fm_iff (Member 5 0) pair_member_fm)) \<longleftrightarrow>
                 (\<forall>x \<in> elts (e 1). x \<in> elts (e 0) \<longleftrightarrow> \<langle>x,b\<rangle> \<in> elts R)"
    if "R \<in> elts (e 2)" "b \<in> M" for R b
  proof -
    have "R \<in> M" using that domain[of 2] by blast
    then have rows: "set_satisfies M (e(3 := R, 4 := b, 5 := x))
                     pair_member_fm \<longleftrightarrow> \<langle>x,b\<rangle> \<in> elts R" if "x \<in> elts (e 1)" for x
      using that domain[of 1] \<open>b \<in> M\<close> by (intro pair) auto
    show ?thesis
      apply (subst satisfies_bounded_all)
        apply simp
       apply (simp add: domain)
      apply (rule ball_cong)
       apply simp
      apply (simp only: satisfies_iff_connective Membership_Logic.satisfies.simps(2) rows)
      by simp
  qed
  show ?thesis unfolding section_fm_def
    apply (subst satisfies_bounded_exists)
      apply simp
     apply (rule domain)
    apply (intro bex_cong refl)
    apply (simp only: Membership_Logic.satisfies.simps(5))
    using pointwise by blast
qed

end

locale transitive_pairing = transitive_separation +
  assumes zero_closed: "0 \<in> M"
    and pair_closed: "x \<in> M \<Longrightarrow> y \<in> M \<Longrightarrow> \<langle>x,y\<rangle> \<in> M"
begin

lemma tuple_code_closed: "list.set bs \<subseteq> M \<Longrightarrow> tuple_code bs \<in> M"
  by (induction bs) (auto intro: zero_closed pair_closed)

theorem section_fm_Def:
  assumes "range e \<subseteq> M" and A: "e 1 = A" and tables: "e 2 = definable_tables A"
    and subset: "e 0 \<le> A"
  shows "set_satisfies M e section_fm \<longleftrightarrow> e 0 \<in> elts (Def A)"
proof (unfold satisfies_section[OF assms(1)] A tables, rule iffI)
  assume "\<exists>R \<in> elts (definable_tables A). \<exists>b \<in> M. \<forall>x \<in> elts A.
              x \<in> elts (e 0) \<longleftrightarrow> \<langle>x,b\<rangle> \<in> elts R"
  then obtain R b where "R \<in> elts (definable_tables A)" and
    rows: "\<And>x. x \<in> elts A \<Longrightarrow> x \<in> elts (e 0) \<longleftrightarrow> \<langle>x,b\<rangle> \<in> elts R" by blast
  show "e 0 \<in> elts (Def A)"
  proof (cases "e 0 = 0")
    case True then show ?thesis by (simp add: empty_in_Def)
  next
    case False
    then obtain x where "x \<in> elts (e 0)" using eq0_iff by blast
    with rows subset have "\<langle>x,b\<rangle> \<in> elts R" by blast
    with \<open>R \<in> elts (definable_tables A)\<close> obtain bs k where "b = tuple_code bs" "list.set bs \<subseteq> elts A"
      "(Suc (length bs),R) \<in> table_stage A k" by (rule nonempty_table_section)
    moreover have "e 0 = table_section A R bs"
      using rows subset \<open>b = tuple_code bs\<close> by (intro ZFC_in_HOL.ext) (auto simp: table_section_def)
    ultimately show ?thesis unfolding Def_iff_stage_section by blast
  qed
next
  assume "e 0 \<in> elts (Def A)"
  then obtain bs k R where "list.set bs \<subseteq> elts A" "(Suc (length bs),R) \<in> table_stage A k"
    and X: "e 0 = table_section A R bs" by (auto simp: Def_iff_stage_section)
  then have "R \<in> elts (definable_tables A)" using mem_definable_tables by blast
  moreover have "tuple_code bs \<in> M"
    using \<open>list.set bs \<subseteq> elts A\<close> transitive assms(1) A by (intro tuple_code_closed) blast
  moreover have "\<forall>x \<in> elts A. x \<in> elts (e 0) \<longleftrightarrow> \<langle>x,tuple_code bs\<rangle> \<in> elts R"
    by (simp add: X table_section_def)
  ultimately show "\<exists>R \<in> elts (definable_tables A). \<exists>b \<in> M. \<forall>x \<in> elts A.
              x \<in> elts (e 0) \<longleftrightarrow> \<langle>x,b\<rangle> \<in> elts R" by blast
qed

theorem section_collection_absolute:
  assumes "range e \<subseteq> M" "e 1 = A" "e 2 = definable_tables A"
  shows "set_satisfies M e section_collection_fm \<longleftrightarrow> e 10 = Def A"
proof -
  have domain: "elts X \<subseteq> M" if "X \<in> M" for X using that by (rule transitive)
  have member: "set_satisfies M (e(0 := X)) (Conj (fm_ball 5 0 (Member 5 1)) section_fm)
                \<longleftrightarrow> X \<in> elts (Def A)" if "X \<in> M" for X
  proof -
    have env: "range (e(0 := X)) \<subseteq> M" using that assms by (auto simp: image_subset_iff)
    have subset_test: "set_satisfies M (e(0 := X)) (fm_ball 5 0 (Member 5 1)) \<longleftrightarrow> X \<le> A"
      by (subst satisfies_bounded_all) (use that assms(2) domain in \<open>auto simp: less_eq_V_def\<close>)
    have "X \<in> elts (Def A) \<Longrightarrow> X \<le> A" using Def_le_VPow[of A] by blast
    with section_fm_Def[OF env, where A=A] assms subset_test show ?thesis by auto
  qed
  have "A \<in> M" "e 10 \<in> M" using assms by auto
  have "elts (Def A) \<subseteq> M" using definable_subset_closed[OF \<open>A \<in> M\<close>] by blast
  then have "(\<forall>X \<in> M. X \<in> elts (e 10) \<longleftrightarrow> X \<in> elts (Def A)) \<longleftrightarrow> e 10 = Def A"
    by (rule extensionality_on[OF domain[OF \<open>e 10 \<in> M\<close>]])
  moreover have "set_satisfies M (e(0 := X)) (fm_iff (Member 0 10)
                    (Conj (fm_ball 5 0 (Member 5 1)) section_fm)) \<longleftrightarrow>
                 (X \<in> elts (e 10) \<longleftrightarrow> X \<in> elts (Def A))" if "X \<in> M" for X
    by (simp only: satisfies_iff_connective member[OF that] Membership_Logic.satisfies.simps(2)) simp
  ultimately show ?thesis unfolding section_collection_fm_def
    by (simp only: Membership_Logic.satisfies.simps(3,5)) blast
qed

theorem Def_closed_from_tables:
  assumes "A \<in> M" "definable_tables A \<in> M" "P \<in> M"
    and powerset: "elts P = {X \<in> M. X \<le> A}"
  shows "Def A \<in> M"
proof -
  let ?e = "(\<lambda>_. A)(2 := definable_tables A)"
  have env: "range ?e \<subseteq> M" using assms by (auto simp: image_subset_iff)
  have agrees: "set_satisfies M (?e(0 := X)) section_fm \<longleftrightarrow> X \<in> elts (Def A)"
    if "X \<in> elts P" for X
    using section_fm_Def[where e="?e(0 := X)" and A=A] that assms
    by (simp add: image_subset_iff)
  have "elts (Def A) \<subseteq> elts P"
    using definable_subset_closed[OF \<open>A \<in> M\<close>] Def_le_VPow[of A] by (auto simp: powerset)
  then have "{X \<in> elts P. set_satisfies M (?e(0 := X)) section_fm} = elts (Def A)"
    using agrees by blast
  with separation[OF \<open>P \<in> M\<close> env, where v=0 and p=section_fm] show ?thesis by simp
qed

end

subsection \<open>Replacement for the finite stages\<close>

text \<open>The output of a first-order graph belongs to the model and is
  characterised there by the formula. The valuation supplies its parameters.\<close>

definition computes_in where
  "computes_in M p e i j x y \<longleftrightarrow>
     y \<in> M \<and> (\<forall>z \<in> M. set_satisfies M (e(i := x, j := z)) p
                         \<longleftrightarrow> z = y)"

text \<open>Extensionality and Foundation are inherited by a transitive class.
  Ordered pairing and transitivity give unordered pairs by the Kuratowski
  definition. The powerset axiom collects the subsets which belong to the
  class. Both schemata range over first-order formulas with parameters.\<close>

locale transitive_ZF = transitive_pairing +
  assumes omega_closed: "\<omega> \<in> M"
    and union_closed: "A \<in> M \<Longrightarrow> Sup (elts A) \<in> M"
    and internal_powerset: "A \<in> M \<Longrightarrow> \<exists>P \<in> M. elts P = {X \<in> M. X \<le> A}"
    and replace: "\<lbrakk>A \<in> M; range e \<subseteq> M; i \<noteq> j;
          \<And>x. x \<in> elts A \<Longrightarrow> computes_in M p e i j x (f x)\<rbrakk>
         \<Longrightarrow> ZFC_in_HOL.set (f ` elts A) \<in> M"
begin

lemma replace_omega:
  assumes "range e \<subseteq> M" "i \<noteq> j"
    and graph: "\<And>k. computes_in M p e i j (ord_of_nat k) (f k)"
  shows "ZFC_in_HOL.set (range f) \<in> M"
proof -
  let ?g = "f \<circ> inv ord_of_nat"
  have "computes_in M p e i j x (?g x)" if "x \<in> elts \<omega>" for x
    using that graph by (auto simp: elts_\<omega> inj_ord_of_nat)
  then have "ZFC_in_HOL.set (?g ` elts \<omega>) \<in> M"
    by (rule replace[OF omega_closed assms(1,2)])
  moreover have "?g ` elts \<omega> = range f"
    by (auto simp: \<omega>_def image_image inj_ord_of_nat)
  ultimately show ?thesis by simp
qed

end

interpretation universe: transitive_ZF UNIV
proof
  show "\<exists>P \<in> UNIV. elts P = {X \<in> UNIV. X \<le> A}" for A
    by (intro bexI[of _ "VPow A"]) auto
qed simp_all

theorem (in transitive_ZF) Def_closed_from_stage_graph:
  assumes "A \<in> M" "range e \<subseteq> M" "i \<noteq> j"
    and graph: "\<And>k. computes_in M p e i j (ord_of_nat k) (stage_tables A k)"
  shows "Def A \<in> M"
proof -
  have "ZFC_in_HOL.set (range (stage_tables A)) \<in> M"
    by (rule replace_omega[OF assms(2,3) graph])
  then have "definable_tables A \<in> M"
    using union_closed[of "ZFC_in_HOL.set (range (stage_tables A))"]
    by (simp add: definable_tables_def)
  with \<open>A \<in> M\<close> internal_powerset show ?thesis using Def_closed_from_tables by blast
qed

end
