section \<open>Transitive models of the first-order theory of ZF\<close>

theory Elementary_Models
  imports Finite_Iteration Large_Cardinals.Mostowski_Collapse
begin

text \<open>A nonempty transitive class satisfying the first-order theory
  of a transitive ZF model inherits the closure properties of that model,
  including all instances of Separation and Replacement.\<close>

locale transitive_elementary_theory = N: transitive_ZF N for N +
  fixes M :: "V set"
  assumes transitive: "\<And>a. a \<in> M \<Longrightarrow> elts a \<subseteq> M"
    and inhabited: "M \<noteq> {}"
    and transfer: "\<And>p e. (\<And>g. range g \<subseteq> N \<Longrightarrow> set_satisfies N g p) \<Longrightarrow>
      range e \<subseteq> M \<Longrightarrow> set_satisfies M e p"
begin

context
begin

text \<open>A new bound variable occupies the first slot, leaving the
  original parameters available to the formula under the quantifier.\<close>

private abbreviation bind_ex where
  "bind_ex p \<equiv> call_formula (Membership_Logic.Exists 0 p) [0] 0"
private abbreviation bind_all where "bind_all p \<equiv> Neg (bind_ex (Neg p))"

private lemma satisfies_bind_ex [simp]:
  "set_satisfies D e (bind_ex p) \<longleftrightarrow> (\<exists>x\<in>D. set_satisfies D (case_nat x e) p)"
proof -
  have "(case_nat (e 0) e)(0:=x) = case_nat x e" for x by (rule HOL.ext) (rename_tac k, case_tac k, simp_all)
  then show ?thesis by (simp add: satisfies_call_zero)
qed

private definition collect_fm where
  "collect_fm p = bind_ex (bind_all (fm_iff (Member 0 1)
       (rename_formula p (case_nat 0 (\<lambda>n. Suc (Suc n))))))"

private lemma satisfies_collect:
  assumes trans: "\<And>a. a \<in> D \<Longrightarrow> elts a \<subseteq> D"
  shows "set_satisfies D e (collect_fm p) \<longleftrightarrow>
    (\<exists>B\<in>D. elts B = {x\<in>D. set_satisfies D (case_nat x e) p})"
proof -
  have "case_nat x (case_nat B e) \<circ> case_nat 0 (\<lambda>n. Suc (Suc n)) = case_nat x e" for x B
    by (rule HOL.ext) (rename_tac k, case_tac k, simp_all)
  then have "set_satisfies D e (collect_fm p) \<longleftrightarrow>
      (\<exists>B\<in>D. \<forall>x\<in>D. x \<in> elts B \<longleftrightarrow> set_satisfies D (case_nat x e) p)"
    by (simp add: collect_fm_def satisfies_rename_formula iff_conv_conj_imp)
  moreover have "elts B = {x\<in>D. set_satisfies D (case_nat x e) p} \<longleftrightarrow>
      (\<forall>x\<in>D. x \<in> elts B \<longleftrightarrow> set_satisfies D (case_nat x e) p)" if "B \<in> D" for B
    using trans[OF that] by blast
  ultimately show ?thesis by (simp cong: bex_cong)
qed

private lemma collect:
  assumes "\<And>g. range g \<subseteq> N \<Longrightarrow> \<exists>B\<in>N. elts B = {x\<in>N. set_satisfies N (case_nat x g) p}"
    and "range e \<subseteq> M"
  shows "\<exists>B\<in>M. elts B = {x\<in>M. set_satisfies M (case_nat x e) p}"
proof -
  have "set_satisfies N g (collect_fm p)" if "range g \<subseteq> N" for g
    using satisfies_collect[where D=N and e=g and p=p, OF N.transitive] assms(1)[OF that] by blast
  from transfer[OF this assms(2)] show ?thesis
    using satisfies_collect[where D=M and e=e and p=p, OF transitive] by blast
qed

private lemma empty_in_model: "0 \<in> M"
proof -
  obtain a where "a \<in> M" using inhabited by blast
  have "\<exists>B\<in>M. elts B = {x\<in>M. set_satisfies M (case_nat x (\<lambda>_. a)) (Neg (Equal 0 0))}"
    by (rule collect) (use N.zero_closed \<open>a \<in> M\<close> in auto)
  then show ?thesis by auto
qed

private lemma doubleton_in_model:
  assumes "a \<in> M" "b \<in> M"
  shows "ZFC_in_HOL.set {a,b} \<in> M"
proof -
  let ?p = "fm_or (Equal 0 1) (Equal 0 2)"
  have "\<exists>B\<in>M. elts B = {x\<in>M. set_satisfies M (case_nat x (case_nat a (\<lambda>_. b))) ?p}"
  proof (rule collect)
    fix g :: "nat \<Rightarrow> V" assume "range g \<subseteq> N"
    then have "g 0 \<in> N" "g 1 \<in> N" by blast+
    then show "\<exists>B\<in>N. elts B = {x\<in>N. set_satisfies N (case_nat x g) ?p}"
      using N.doubleton_closed[of "g 0" "g 1"] by (intro bexI[of _ "ZFC_in_HOL.set {g 0,g 1}"]) auto
  qed (use assms in \<open>auto simp: image_subset_iff split: nat.splits\<close>)
  moreover have "{x\<in>M. set_satisfies M (case_nat x (case_nat a (\<lambda>_. b))) ?p} = {a,b}"
    using assms by auto
  ultimately show ?thesis by (metis set_of_elts)
qed

private lemma union_in_model:
  assumes "A \<in> M" shows "Sup (elts A) \<in> M"
proof -
  let ?p = "bind_ex (Conj (Member 0 2) (Member 1 0))"
  have union: "{x\<in>D. set_satisfies D (case_nat x g) ?p} = elts (Sup (elts (g 0)))"
    if "\<And>a. a \<in> D \<Longrightarrow> elts a \<subseteq> D" "g 0 \<in> D" for D g
    using that by auto
  have "\<exists>B\<in>M. elts B = {x\<in>M. set_satisfies M (case_nat x (\<lambda>_. A)) ?p}"
  proof (rule collect)
    fix g :: "nat \<Rightarrow> V" assume "range g \<subseteq> N"
    then have "g 0 \<in> N" by blast
    then show "\<exists>B\<in>N. elts B = {x\<in>N. set_satisfies N (case_nat x g) ?p}"
      by (intro bexI[of _ "Sup (elts (g 0))"]) (simp_all only: union[OF N.transitive] N.union_closed)
  qed (simp add: assms)
  then show ?thesis using union[OF transitive, of "\<lambda>_. A"] assms by (metis set_of_elts)
qed

private lemma powerset_in_model:
  assumes "A \<in> M" shows "\<exists>B\<in>M. elts B = {x\<in>M. x \<le> A}"
proof -
  let ?p = "bind_all (fm_imp (Member 0 1) (Member 0 2))"
  have subsets: "{x\<in>D. set_satisfies D (case_nat x g) ?p} = {x\<in>D. x \<le> g 0}"
    if "\<And>a. a \<in> D \<Longrightarrow> elts a \<subseteq> D" for D g
    using that by (auto simp: less_eq_V_def)
  have "\<exists>B\<in>M. elts B = {x\<in>M. set_satisfies M (case_nat x (\<lambda>_. A)) ?p}"
    by (rule collect) (simp only: subsets[OF N.transitive], blast intro: N.internal_powerset, simp add: assms)
  then show ?thesis by (simp only: subsets[OF transitive])
qed

private lemma separation_in_model:
  assumes "A \<in> M" "range e \<subseteq> M"
  shows "ZFC_in_HOL.set {x\<in>elts A. set_satisfies M (e(v:=x)) p} \<in> M"
proof -
  let ?test = "Conj (Member 0 1) (rename_formula p (((+) 2)(v:=0)))"
  have reads: "case_nat x (case_nat A e) \<circ> (((+) 2)(v:=0)) = e(v:=x)" for x A and e :: "nat \<Rightarrow> V"
    by (rule HOL.ext) (simp add: comp_def numeral_2_eq_2)
  have members: "{x\<in>D. set_satisfies D (case_nat x (case_nat A e)) ?test}
       = {x\<in>elts A. set_satisfies D (e(v:=x)) p}" if "elts A \<subseteq> D" for D A e
    using that by (auto simp: satisfies_rename_formula reads)
  have "\<exists>B\<in>M. elts B = {x\<in>M. set_satisfies M (case_nat x (case_nat A e)) ?test}"
  proof (rule collect)
    fix g :: "nat \<Rightarrow> V" assume "range g \<subseteq> N"
    then have "g 0 \<in> N" "range (g \<circ> Suc) \<subseteq> N" by auto
    moreover have "case_nat (g 0) (g \<circ> Suc) = g"
      by (rule HOL.ext) (rename_tac k, case_tac k, simp_all)
    ultimately show "\<exists>B\<in>N. elts B = {x\<in>N. set_satisfies N (case_nat x g) ?test}"
      using members[OF N.transitive[OF \<open>g 0 \<in> N\<close>], of "g \<circ> Suc"]
            N.separation[OF \<open>g 0 \<in> N\<close> \<open>range (g \<circ> Suc) \<subseteq> N\<close>, where v=v and p=p]
      by (intro bexI[of _ "ZFC_in_HOL.set {x\<in>elts (g 0). set_satisfies N ((g \<circ> Suc)(v:=x)) p}"]) simp_all
  qed (use assms in \<open>auto simp: image_subset_iff split: nat.splits\<close>)
  then show ?thesis using members[OF transitive[OF assms(1)], of e] by (metis set_of_elts)
qed

private lemma omega_in_model: "\<omega> \<in> M"
proof -
  let ?p = "Conj ordinal_formula (Conj (Membership_Logic.Exists 1 (Member 1 0))
     (fm_ball 1 0 (fm_bex 2 0 (Member 1 2))))"
  have limit_test: "set_satisfies D g ?p \<longleftrightarrow> Limit (g 0)"
    if trans: "\<And>a. a \<in> D \<Longrightarrow> elts a \<subseteq> D" and env: "range g \<subseteq> D" for D g
  proof -
    have dom: "elts (g 0) \<subseteq> D" by (rule trans) (use env in blast)
    have "set_satisfies D g ?p \<longleftrightarrow>
       Ord (g 0) \<and> elts (g 0) \<noteq> {} \<and> (\<forall>x\<in>elts (g 0). \<exists>y\<in>elts (g 0). x \<in> elts y)"
      using dom ordinal_formula_absolute[OF env trans] by (simp only: Membership_Logic.satisfies.simps fun_upd_apply; auto; fastforce)
    also have "\<dots> \<longleftrightarrow> Limit (g 0)"
    proof
      assume rhs: "Ord (g 0) \<and> elts (g 0) \<noteq> {} \<and> (\<forall>x\<in>elts (g 0). \<exists>y\<in>elts (g 0). x \<in> elts y)"
      then show "Limit (g 0)"
        by (intro non_succ_LimitI) (auto, metis elts_succ insertE insertI1 mem_not_refl mem_not_sym)
    qed (auto simp: Limit_def, metis elts_succ insertI1)
    finally show ?thesis .
  qed
  have "set_satisfies N g (bind_ex ?p)" if "range g \<subseteq> N" for g
  proof -
    have "range (case_nat \<omega> g) \<subseteq> N" using N.omega_closed that by (auto simp: image_subset_iff split: nat.splits)
    then show ?thesis using limit_test[OF N.transitive, of "case_nat \<omega> g"] N.omega_closed
      by (simp only: satisfies_bind_ex) (intro bexI[of _ \<omega>], simp_all)
  qed
  from transfer[OF this, where e="\<lambda>_. 0"] empty_in_model obtain w where "w \<in> M" "set_satisfies M (case_nat w (\<lambda>_. 0)) ?p"
    by auto
  then have "Limit w" using limit_test[OF transitive, of "case_nat w (\<lambda>_. 0)"] empty_in_model
    by (auto simp: image_subset_iff split: nat.splits)
  then have "w \<notin> elts \<omega>" by (auto simp: elts_\<omega>)
  with Ord_linear[OF Ord_\<omega> Limit_is_Ord[OF \<open>Limit w\<close>]] \<open>w \<in> M\<close> transitive show ?thesis by blast
qed

text \<open>The first parameter of a Replacement instance is its domain. In
  the graph formula the input and output precede the parameter valuation.
  This keeps both slots distinct from the quantifiers of the instance.\<close>

private abbreviation graph_value where
  "graph_value D p e x y \<equiv> set_satisfies D (prefix_env [x,y] e) p"

private abbreviation functional_graph where
  "functional_graph D p e A \<equiv> \<forall>x\<in>elts A. \<exists>!y. y \<in> D \<and> graph_value D p e x y"

private abbreviation graph_image where
  "graph_image D p e A \<equiv> {y\<in>D. \<exists>x\<in>elts A. graph_value D p e x y}"

private definition functional_graph_fm where
  "functional_graph_fm p = bind_all (fm_imp (Member 0 1)
    (bind_ex (Conj (call_formula p [1,0] 2)
      (bind_all (fm_imp (call_formula p [2,0] 3) (Equal 0 1))))))"

private definition replacement_instance where
  "replacement_instance p = fm_imp (functional_graph_fm p)
      (collect_fm (bind_ex (Conj (Member 0 2) p)))"

private lemma satisfies_replacement:
  assumes trans: "\<And>a. a \<in> D \<Longrightarrow> elts a \<subseteq> D" and "e 0 \<in> D"
  shows "set_satisfies D e (replacement_instance p) \<longleftrightarrow>
    (functional_graph D p e (e 0) \<longrightarrow>
      (\<exists>B\<in>D. elts B = graph_image D p e (e 0)))"
proof -
  have dom: "elts (e 0) \<subseteq> D" by (rule trans[OF assms(2)])
  have uniq: "(\<exists>y\<in>D. P y \<and> (\<forall>z\<in>D. P z \<longrightarrow> z=y)) \<longleftrightarrow> (\<exists>!y. y \<in> D \<and> P y)" for P by blast
  have bounded: "(\<forall>x\<in>D. x \<in> elts (e 0) \<longrightarrow> P x) \<longleftrightarrow> (\<forall>x\<in>elts (e 0). P x)" for P
    using dom by blast
  have total: "set_satisfies D e (functional_graph_fm p) \<longleftrightarrow>
      functional_graph D p e (e 0)"
    by (simp add: functional_graph_fm_def satisfies_call_formula eval_nat_numeral uniq bounded)
  have members: "{y\<in>D. set_satisfies D (case_nat y e) (bind_ex (Conj (Member 0 2) p))}
      = graph_image D p e (e 0)" using dom by auto
  have imp: "set_satisfies D e (fm_imp a b) \<longleftrightarrow> (set_satisfies D e a \<longrightarrow> set_satisfies D e b)" for a b by simp
  show ?thesis unfolding replacement_instance_def
    by (simp only: imp total satisfies_collect[OF trans] members)
qed

private lemma replacement_valid:
  assumes "range g \<subseteq> N"
  shows "set_satisfies N g (replacement_instance p)"
proof -
  have "g 0 \<in> N" using assms by blast
  have collected: "\<exists>B\<in>N. elts B = graph_image N p g (g 0)"
    if total: "functional_graph N p g (g 0)"
  proof -
    from total have "\<forall>x\<in>elts (g 0). \<exists>y. y \<in> N \<and> graph_value N p g x y" by blast
    from bchoice[OF this] obtain f where f: "\<forall>x\<in>elts (g 0). f x \<in> N \<and> graph_value N p g x (f x)" ..
    let ?h = "prefix_env [g 0,g 0] g"
    have read: "?h(0:=x, 1:=y) = prefix_env [x,y] g" for x y
      by (rule HOL.ext) (rename_tac k, case_tac k, simp, rename_tac k, case_tac k, simp_all)
    have env: "range ?h \<subseteq> N" by (rule range_prefix_env[OF _ assms]) (simp add: \<open>g 0 \<in> N\<close>)
    have "ZFC_in_HOL.set (f ` elts (g 0)) \<in> N"
    proof (rule N.replace[OF \<open>g 0 \<in> N\<close> env, where i=0 and j=1 and p=p])
      show "computes_in N p ?h 0 1 x (f x)" if "x \<in> elts (g 0)" for x
        using bspec[OF total that] bspec[OF f that] unfolding computes_in_def read by blast
    qed simp
    moreover have "graph_image N p g (g 0) = f ` elts (g 0)"
      using total f by blast
    ultimately show "\<exists>B\<in>N. elts B = graph_image N p g (g 0)"
      by (intro bexI[of _ "ZFC_in_HOL.set (f ` elts (g 0))"]) simp_all
  qed
  show ?thesis using collected satisfies_replacement[where D=N and e=g and p=p] N.transitive \<open>g 0 \<in> N\<close> by blast
qed

private lemma replacement_in_model:
  assumes "A \<in> M" "range e \<subseteq> M"
    and graph: "\<And>x. x \<in> elts A \<Longrightarrow> computes_in M p e i j x (f x)"
  shows "ZFC_in_HOL.set (f ` elts A) \<in> M"
proof -
  let ?g = "case_nat A e"
  let ?q = "rename_formula p (((+) 3)(i:=0,j:=1))"
  have read: "prefix_env [x,y] ?g \<circ> (((+) 3)(i:=0,j:=1)) = e(i:=x,j:=y)" for x y
    by (rule HOL.ext) (simp add: comp_def eval_nat_numeral)
  have unique: "f x \<in> M" "\<And>y. y \<in> M \<Longrightarrow> graph_value M ?q ?g x y \<longleftrightarrow> y=f x" if "x \<in> elts A" for x
    using graph[OF that] by (auto simp only: computes_in_def satisfies_rename_formula read)
  have env: "range ?g \<subseteq> M" using assms(1,2) by (auto simp: image_subset_iff split: nat.splits)
  have domain: "?g 0 \<in> M" by (simp add: assms)
  have "set_satisfies M ?g (replacement_instance ?q)" by (rule transfer[OF _ env], rule replacement_valid)
  then have
    "functional_graph M ?q ?g A \<longrightarrow>
     (\<exists>B\<in>M. elts B = graph_image M ?q ?g A)"
    by (simp only: satisfies_replacement[where e="?g" and p="?q", OF transitive domain] nat.case)
  moreover have "functional_graph M ?q ?g A" using unique by blast
  ultimately obtain B where "B \<in> M" "elts B = graph_image M ?q ?g A" by blast
  moreover have "graph_image M ?q ?g A = f ` elts A" using unique by blast
  ultimately have "elts B = f ` elts A" by simp
  with \<open>B \<in> M\<close> show ?thesis by (metis set_of_elts)
qed

private lemma pair_in_model:
  assumes "x \<in> M" "y \<in> M"
  shows "\<langle>x,y\<rangle> \<in> M"
  unfolding vpair_def' by (intro doubleton_in_model assms)

theorem model_ZF: "transitive_ZF M"
proof unfold_locales
  show "ZFC_in_HOL.set (f ` elts A) \<in> M"
    if "A \<in> M" "range e \<subseteq> M" "i \<noteq> j"
      "\<And>x. x \<in> elts A \<Longrightarrow> computes_in M p e i j x (f x)" for A e i j p f
    by (rule replacement_in_model[OF that(1,2,4)])
qed (auto dest: transitive[THEN subsetD] intro: separation_in_model empty_in_model
       pair_in_model omega_in_model union_in_model powerset_in_model)

end

end

subsection \<open>Collapsing an elementary substructure\<close>

definition elementary_substructure :: "V set \<Rightarrow> V set \<Rightarrow> bool" where
  "elementary_substructure X N \<longleftrightarrow> X \<noteq> {} \<and> X \<subseteq> N \<and>
    (\<forall>p e. range e \<subseteq> X \<longrightarrow> set_satisfies X e p = set_satisfies N e p)"

lemma Tarski_Vaught_membership:
  assumes "X \<noteq> {}" "X \<subseteq> D"
    and witnesses: "\<And>e i p. range e \<subseteq> X \<Longrightarrow> (\<exists>y\<in>D. set_satisfies D (e(i:=y)) p)
        \<Longrightarrow> \<exists>y\<in>X. set_satisfies D (e(i:=y)) p"
  shows "elementary_substructure X D"
  unfolding elementary_substructure_def
  using assms(1,2) satisfies_Tarski_Vaught[OF assms(2,3)] by blast

locale elementary_ZF_submodel = N: transitive_ZF N for N +
  fixes X :: "V set"
  assumes elementary: "elementary_substructure X N"
begin

lemma subset: "X \<subseteq> N" and nonempty: "X \<noteq> {}"
  using elementary unfolding elementary_substructure_def by blast+

lemma satisfies: "range e \<subseteq> X \<Longrightarrow> set_satisfies X e p = set_satisfies N e p"
  using elementary unfolding elementary_substructure_def by blast

sublocale C: set_like_collapse X universe_membership
proof
  show "wf universe_membership" by (rule foundation)
  show "small {u \<in> X. (u,x) \<in> universe_membership}" for x by (rule down[of _ x]) auto
  fix x y assume "x \<in> X" "y \<in> X"
    and same: "\<And>u. u \<in> X \<Longrightarrow> (u,x) \<in> universe_membership \<longleftrightarrow> (u,y) \<in> universe_membership"
  let ?e = "(\<lambda>_. y)(0:=x)"
  have "range ?e \<subseteq> X" using \<open>x \<in> X\<close> \<open>y \<in> X\<close> by (auto simp: image_subset_iff)
  moreover have "set_satisfies X ?e same_members_fm" using same by (simp add: satisfies_same_members)
  ultimately have "set_satisfies N ?e same_members_fm" using satisfies by blast
  moreover have "x \<in> N" "y \<in> N" using subset \<open>x \<in> X\<close> \<open>y \<in> X\<close> by blast+
  ultimately show "x = y" by (simp add: satisfies_same_members N.model_extensionality)
qed

lemma collapse_elementary:
  "range e \<subseteq> X \<Longrightarrow> set_satisfies (C.collapse ` X) (C.collapse \<circ> e) p = set_satisfies N e p"
  using C.collapse_satisfies satisfies by blast

lemma collapse_valid:
  assumes valid: "\<And>g. range g \<subseteq> N \<Longrightarrow> set_satisfies N g p"
    and env: "range e \<subseteq> C.collapse ` X"
  shows "set_satisfies (C.collapse ` X) e p"
proof -
  let ?g = "inv_into X C.collapse \<circ> e"
  have inside: "e i \<in> C.collapse ` X" for i using env by blast
  have "range ?g \<subseteq> X" by (auto intro: inv_into_into[OF inside])
  moreover have "range ?g \<subseteq> N" using calculation subset by blast
  moreover have "C.collapse \<circ> ?g = e" by (simp add: fun_eq_iff f_inv_into_f[OF inside])
  ultimately show ?thesis using collapse_elementary[of ?g p] valid[of ?g] by simp
qed

sublocale collapsed: transitive_ZF "C.collapse ` X"
proof -
  interpret transitive_elementary_theory N "C.collapse ` X"
    by (intro transitive_elementary_theory.intro N.transitive_ZF_axioms transitive_elementary_theory_axioms.intro)
       (use C.collapse_transitive nonempty collapse_valid in auto)
  show "transitive_ZF (C.collapse ` X)" by (rule model_ZF)
qed

lemma collapse_ordinal_iff:
  assumes "x \<in> X"
  shows "Ord (C.collapse x) \<longleftrightarrow> Ord x"
proof -
  let ?e = "\<lambda>_::nat. x"
  have env: "range ?e \<subseteq> X" using assms by simp
  have "range ?e \<subseteq> N" using env subset by blast
  moreover have "range (C.collapse \<circ> ?e) \<subseteq> C.collapse ` X" using env by auto
  ultimately show ?thesis using collapse_elementary[OF env, of ordinal_formula]
    by (simp add: ordinal_formula_absolute N.transitive C.collapse_transitive)
qed

end

end
