section \<open>Constructible elementary hulls\<close>

theory Constructible_Hull_Codes
  imports Constructible_Tuple_Cardinals Constructible_Condensation
begin

definition pushes_value where
  "pushes_value M C x \<longleftrightarrow> (\<exists>w \<in> M. w=\<omega> \<and> (\<exists>N \<in> M. formula_test length_fm M [C,N,w] \<and>
    (\<forall>s \<in> M. \<exists>t \<in> M. t=\<langle>x,s\<rangle> \<and> formula_test (iteration_fm program_step_fm) M [N,s,t,C])))"

lemma fo_pushes_value [first_order_intros]:
  "first_order (\<lambda>M e. pushes_value M (e i) (e j))"
  unfolding pushes_value_def by synthesize_formula

lemma (in transitive_ZF) pushes_value_iff:
  assumes ds: "list.set ds \<subseteq> M" and x: "x \<in> M"
  shows "pushes_value M (tuple_code ds) x \<longleftrightarrow> (\<forall>s \<in> M. fold next_stack ds s=\<langle>x,s\<rangle>)"
proof -
  let ?C = "tuple_code ds"
  have C: "?C \<in> M" by (rule tuple_code_closed[OF ds])
  have len: "formula_test length_fm M [?C,N,\<omega>] \<longleftrightarrow> N = ord_of_nat (length ds)" if "N \<in> M" for N
  proof -
    let ?e = "prefix_env [?C,N,\<omega>] (\<lambda>_.?C)"
    have "range ?e \<subseteq> M" by (intro range_prefix_env) (use C that omega_closed in auto)
    from tuple_length_absolute[OF this] ds show ?thesis by simp
  qed
  have run: "(\<exists>t \<in> M. t=\<langle>x,s\<rangle> \<and> formula_test (iteration_fm program_step_fm) M [ord_of_nat (length ds),s,t,?C])
      \<longleftrightarrow> fold next_stack ds s=\<langle>x,s\<rangle>" if "s \<in> M" for s
    using pair_closed[OF x that] program_execution[OF ds that pair_closed[OF x that]] by auto
  show ?thesis unfolding pushes_value_def using omega_closed nat_closed[of "length ds"]
    by (simp only: len cong: bex_cong conj_cong, metis run)
qed

locale constructible_alphabet =
  fixes A :: V
  assumes alphabet: "A \<in> L_class" and infinite: "\<omega> \<le> A"
begin

sublocale programs: description_alphabet "elts A"
  by unfold_locales (use infinite in \<open>auto simp: less_eq_V_def elts_\<omega>\<close>)

lemma description_iff:
  assumes "x \<in> L_class"
  shows "programs.described x \<longleftrightarrow> (\<exists>t \<in> elts (words A). pushes_value L_class t x)"
proof -
  have dom: "list.set ds \<subseteq> L_class" if "ds \<in> lists (elts A)" for ds using that L_transitive[OF alphabet] by auto
  show ?thesis unfolding programs.described_def elts_words
    using transitive_ZF.pushes_value_iff[OF constructible.transitive_ZF_axioms dom assms] assms
    by (simp only: bex_simps in_lists_conv_set) blast
qed

lemma described_le_words:
  assumes B: "B \<in> L_class" and cover: "\<And>x. x \<in> elts B \<Longrightarrow> programs.described x"
  shows "L_lepoll B (words A)"
proof -
  let ?P = "\<lambda>M x t (g::nat\<Rightarrow>V). pushes_value M t x"
  have fo: "first_order (\<lambda>M e. \<exists>x \<in> M. \<exists>y \<in> M. e 0=\<langle>x,y\<rangle> \<and> ?P M x y (e \<circ> Suc))" by synthesize_formula
  have cl: "relation_set B (words A) (\<lambda>x y. pushes_value L_class y x) \<in> L_class"
    by (rule constructible.relation_set_closed[where g="\<lambda>_.A", OF fo B words_closed[OF alphabet]]) (use alphabet in simp)
  have unique: "x=y" if row: "t \<in> elts (words A)" "x \<in> elts B" "y \<in> elts B" "pushes_value L_class t x" "pushes_value L_class t y"
    for x y t
  proof -
    obtain ds where ds: "list.set ds \<subseteq> elts A" "t=tuple_code ds" using row(1) by (auto simp: elts_words)
    have dom: "list.set ds \<subseteq> L_class" using ds(1) L_transitive[OF alphabet] by blast
    have "fold constructible.next_stack ds 0=\<langle>x,0\<rangle>" "fold constructible.next_stack ds 0=\<langle>y,0\<rangle>"
      using that(2-5) ds(2) transitive_ZF.pushes_value_iff[OF constructible.transitive_ZF_axioms dom]
        constructible.zero_closed L_transitive[OF B] by blast+
    then show ?thesis by simp
  qed
  show ?thesis by (rule L_lepollI[OF cl])
    (use description_iff cover unique L_transitive[OF B] in \<open>unfold labels_def, blast\<close>)
qed

definition hull_in where
  "hull_in D = ZFC_in_HOL.set {x \<in> elts D. programs.described x}"

lemma elts_hull [simp]: "elts (hull_in D) = {x \<in> elts D. programs.described x}"
  by (simp add: hull_in_def)

lemma hull_closed:
  assumes "D \<in> L_class"
  shows "hull_in D \<in> L_class"
proof -
  let ?P = "\<lambda>M x g. \<exists>t \<in> M. t \<in> elts (g 0) \<and> pushes_value M t x"
  have fo: "first_order (\<lambda>M e. ?P M (e 0) (e \<circ> Suc))" by (simp only: comp_apply; synthesize_formula)
  have "ZFC_in_HOL.set {x \<in> elts D. ?P L_class x (\<lambda>_.words A)} \<in> L_class"
    by (rule constructible.separate_parameters[OF fo assms]) (use words_closed[OF alphabet] in simp)
  moreover have "{x \<in> elts D. ?P L_class x (\<lambda>_.words A)}={x \<in> elts D. programs.described x}"
    using description_iff L_transitive[OF assms] L_transitive[OF words_closed[OF alphabet]] by blast
  ultimately show ?thesis unfolding hull_in_def by simp
qed

lemma hull_le_words: "D \<in> L_class \<Longrightarrow> L_lepoll (hull_in D) (words A)"
  by (rule described_le_words[OF hull_closed]) auto

end

lemma L_level_lepoll_internal:
  assumes "Limit k" "\<omega> \<le> k"
  shows "L_lepoll (Llevel k) k"
proof -
  have o: "Ord k" by (rule Limit_is_Ord[OF assms(1)])
  have k: "k \<in> L_class" by (rule ordinal_in_L[OF o])
  interpret A: constructible_alphabet k by unfold_locales fact+
  have cl: "Llevel k \<in> L_class" by (rule constructible.Llevel_closed[OF o k])
  have digit: "(succ ^^ n) b \<in> elts k" if "b \<in> elts k" for n b
    by (induction n) (simp_all add: that succ_in_Limit_iff[OF assms(1)])
  have "L_lepoll (Llevel k) (words k)" by (rule A.described_le_words[OF cl A.programs.described_level_member[OF o _ digit]]) assumption
  then show ?thesis by (rule L_lepoll_trans[OF cl words_closed[OF k] k _ words_le_infinite_ordinal[OF o assms(2)]])
qed

context constructible_alphabet
begin

lemma described_separation:
  assumes "programs.described D" "range e \<subseteq> elts (hull_in D)"
  shows "programs.described (ZFC_in_HOL.set {u \<in> elts D. set_satisfies (elts D) (e(v:=u)) p})"
proof -
  have "range e \<subseteq> elts D" using assms(2) by auto
  then obtain bs t where bs: "list.set bs \<subseteq> range e" and sc: "well_scoped (Suc (length bs)) t"
    and eq: "ZFC_in_HOL.set {u \<in> elts D. set_satisfies (elts D) (e(v:=u)) p} =
      table_section D (relation_table D (Suc (length bs)) t) bs" by (rule separation_table_section)
  have "programs.described (tuple_code bs)" by (rule programs.described_tuple) (use bs assms(2) in auto)
  from programs.described_section[OF assms(1) programs.described_relation_table[OF assms(1) sc] this]
  show ?thesis by (simp add: eq table_section_def section_of_def)
qed

text \<open>At a reflected level, the graph of each canonical Skolem function
  defines its witness from the original parameters. Transitivity lets us
  recover the witness by defining its members over the same level. The
  resulting section is a program over the original alphabet.\<close>

theorem hull_elementary:
  assumes lev: "elementary_level a" and desc: "programs.described (Llevel a)" and zero: "0 \<in> elts (Llevel a)"
  shows "elementary_substructure (elts (hull_in (Llevel a))) (elts (Llevel a))"
proof -
  let ?D = "Llevel a" and ?H = "elts (hull_in (Llevel a))"
  have o: "Ord a" using lev unfolding elementary_level_def by blast
  have ref: "set_satisfies (elts ?D) e p = set_satisfies L_class e p" if "range e \<subseteq> elts ?D" for e p
    using lev that unfolding elementary_level_def by blast
  have inc: "?H \<subseteq> elts ?D" by simp
  have nz: "0 \<in> ?H" using zero programs.described_zero by simp
  show ?thesis
  proof (rule Tarski_Vaught_membership[OF _ inc])
    show "?H \<noteq> {}" using nz by blast
    fix e i p assume h: "range e \<subseteq> ?H" and ex: "\<exists>y \<in> elts ?D. set_satisfies (elts ?D) (e(i:=y)) p"
    let ?y = "L_skolem p i e" and ?q = "skolem_fm p i"
    have env: "range e \<subseteq> elts ?D" using h inc by blast
    have lenv: "range e \<subseteq> L_class" using env Llevel_subset[OF o] by blast
    have upd: "range (e(i:=y)) \<subseteq> elts ?D" if "y \<in> elts ?D" for y using env that by (auto simp: image_subset_iff)
    have gr: "set_satisfies (elts ?D) (e(i:=y)) ?q \<longleftrightarrow> y=?y" if "y \<in> elts ?D" for y
      using ref[OF upd[OF that], of ?q] L_skolem_graph[OF lenv subsetD[OF Llevel_subset[OF o] that]] by simp
    have "set_satisfies L_class e (Membership_Logic.Exists i ?q)"
      by (simp only: Membership_Logic.satisfies.simps, rule bexI[of _ ?y]) (simp_all only: L_skolem_graph[OF lenv L_skolem_closed] L_skolem_closed)
    with ref[OF env, of "Membership_Logic.Exists i ?q"] gr have yd: "?y \<in> elts ?D" by auto
    let ?r = "Membership_Logic.Exists (Suc i) (Conj (Member 0 (Suc i)) (rename_formula ?q Suc))"
    let ?g = "case_nat 0 e"
    have g: "range ?g \<subseteq> ?H" using nz h by (auto simp: image_subset_iff split: nat.splits)
    have shift: "?g(0:=u) = case_nat u e" for u by (rule HOL.ext) (auto split: nat.splits)
    have eq: "set_satisfies (elts ?D) (?g(0:=u)) ?r \<longleftrightarrow> u \<in> elts ?y" for u
      by (simp only: shift Membership_Logic.satisfies.simps satisfies_rename_formula shift_update_env fun_upd_apply nat.case
          gr cong: bex_cong) (use yd in auto)
    have sub: "elts ?y \<subseteq> elts ?D" using Transset_Llevel yd unfolding Transset_def less_eq_V_def by blast
    then have "{u \<in> elts ?D. set_satisfies (elts ?D) (?g(0:=u)) ?r} = elts ?y" using eq by blast
    with described_separation[OF desc g, where v=0 and p="?r"] yd have "?y \<in> ?H" by simp
    moreover have "set_satisfies (elts ?D) (e(i:=?y)) p"
    proof (subst ref[OF upd[OF yd]], rule L_skolem_witness)
      show "\<exists>y \<in> L_class. set_satisfies L_class (e(i:=y)) p"
        using ex ref[OF upd, where p=p] Llevel_subset[OF o] by blast
    qed
    ultimately show "\<exists>y \<in> ?H. set_satisfies (elts ?D) (e(i:=y)) p" by blast
  qed
qed

end

lemma L_lepoll_insert:
  assumes "u \<in> L_class" "A \<in> L_class" "Ord k" "\<omega> \<le> k" "L_lepoll A k"
  shows "L_lepoll (vinsert u A) k"
proof -
  have k: "k \<in> L_class" and s: "succ k \<in> L_class" by (intro ordinal_in_L assms Ord_succ)+
  have U: "vinsert u A \<in> L_class" by (rule constructible.vinsert_closed[OF assms(1,2)])
  obtain R where R: "R \<in> L_class" "labels A k (\<lambda>x i. \<langle>x,i\<rangle> \<in> elts R)" using assms(5) unfolding L_lepoll_def by blast
  let ?P = "\<lambda>M x i g. (x=g 0 \<and> i=g 1) \<or> (x \<noteq> g 0 \<and> i \<in> elts (g 1) \<and> \<langle>x,i\<rangle> \<in> elts (g 2))"
  let ?g = "prefix_env [u,k,R] (\<lambda>_.k)"
  have fo: "first_order (\<lambda>M e. \<exists>x \<in> M. \<exists>y \<in> M. e 0=\<langle>x,y\<rangle> \<and> ?P M x y (e \<circ> Suc))" by (simp only: comp_apply; synthesize_formula)
  have cl: "relation_set (vinsert u A) (succ k) (\<lambda>x y. ?P L_class x y ?g) \<in> L_class"
    by (rule constructible.relation_set_closed[OF fo U s range_prefix_env]) (use assms(1) k R(1) in auto)
  have covers: "\<exists>i \<in> elts (succ k). ?P L_class x i ?g" if "x \<in> elts (vinsert u A)" for x
  proof (cases "x=u")
    case True then show ?thesis by (intro bexI[of _ k]) simp_all
  next
    case False then have "x \<in> elts A" using that by simp
    then obtain i where "i \<in> elts k" "\<langle>x,i\<rangle> \<in> elts R" using R(2) unfolding labels_def by blast
    then show ?thesis by (intro bexI[of _ i]) (simp_all add: False)
  qed
  have unique: "x=y" if "x \<in> elts (vinsert u A)" "y \<in> elts (vinsert u A)" "?P L_class x i ?g" "?P L_class y i ?g" for x y i
    using that labels_unique[OF R(2), of i x y] by (cases "i=k") auto
  have "L_lepoll (vinsert u A) (succ k)" by (rule L_lepollI[OF cl]) (use covers unique in \<open>unfold labels_def, blast\<close>)
  then show ?thesis by (rule L_lepoll_trans[OF U s k _ L_lepoll_succ[OF assms(3,4)]])
qed

lemma enlarge_alphabet:
  assumes "Ord k" "\<omega> \<le> k" "finite F" "F \<subseteq> L_class"
  obtains A where "elts A=F \<union> elts k" "A \<in> L_class" "L_lepoll A k"
proof -
  have k: "k \<in> L_class" by (rule ordinal_in_L[OF assms(1)])
  have "\<exists>A. elts A=F \<union> elts k \<and> A \<in> L_class \<and> L_lepoll A k" using assms(3,4)
  proof (induction F rule: finite_induct)
    case empty show ?case using k L_lepoll_subset[OF k k order_refl] by auto
  next
    case (insert u F)
    then obtain A where A: "elts A=F \<union> elts k" "A \<in> L_class" "L_lepoll A k" and u: "u \<in> L_class" by auto
    show ?case by (intro exI[of _ "vinsert u A"])
      (use A constructible.vinsert_closed[OF u A(2)] L_lepoll_insert[OF u A(2) assms(1,2) A(3)] in auto)
  qed
  with that show thesis by blast
qed

lemma iterated_literal_bound:
  assumes "Ord k" "b \<in> elts k"
  shows "(succ ^^ n) b \<in> elts ((succ ^^ n) k)"
proof (induction n)
  case (Suc n)
  have ob: "Ord ((succ ^^ n) b)" and ok: "Ord ((succ ^^ n) k)" by (intro Ord_successors Ord_in_Ord[OF assms] assms(1))+
  show ?case using Suc.IH by (simp only: funpow.simps comp_apply in_succ_iff[OF ok] Ord_succ[OF ob] succ_le_iff[OF ob ok] Ord_mem_iff_lt[OF ob ok] simp_thms)
qed (simp add: assms(2))

text \<open>The alphabet contains the instructions for pushing ordinals below
  the given ordinal. Add the finitely many digits needed to describe the
  chosen subset or parameter and the reflected level. These additions
  preserve the internal size bound.\<close>

theorem constructible_small_hull:
  assumes o: "Ord k" and inf: "\<omega> \<le> k" and x: "x \<in> L_class"
  obtains a H where "elementary_level a" "H \<in> L_class" "elementary_substructure (elts H) (elts (Llevel a))"
    "elts k \<subseteq> elts H" "x \<in> elts H" "L_lepoll H k"
proof -
  have k: "k \<in> L_class" by (rule ordinal_in_L[OF o])
  obtain a where lev: "elementary_level a" and seed: "insert x (elts k) \<subseteq> elts (Llevel a)"
    by (rule L_reflection[where X="insert x (elts k)"]) (use L_transitive[OF k] x in auto)
  have oa: "Ord a" using lev unfolding elementary_level_def by blast
  have D: "Llevel a \<in> L_class" by (rule constructible.Llevel_closed[OF oa ordinal_in_L[OF oa]])
  obtain xs where xs: "list.set xs \<subseteq> ON" "\<forall>s \<in> L_class. fold constructible.next_stack xs s=\<langle>x,s\<rangle>"
    using constructible_described x unfolding described_def by blast
  obtain ds where ds: "list.set ds \<subseteq> ON" "\<forall>s \<in> L_class. fold constructible.next_stack ds s=\<langle>Llevel a,s\<rangle>"
    using constructible_described D unfolding described_def by blast
  let ?E = "elts ((succ ^^ 9) k) - elts k"
  have fin: "finite (elts ((succ ^^ n) k) - elts k)" for n by (induction n) (auto simp: insert_Diff_if)
  let ?F = "list.set xs \<union> list.set ds \<union> ?E"
  have "?F \<subseteq> L_class" using xs(1) ds(1) ordinal_in_L L_transitive[OF ordinal_in_L[OF Ord_successors[OF o, of 9]]] by blast
  obtain A where A: "elts A=?F \<union> elts k" "A \<in> L_class" "L_lepoll A k"
    by (rule enlarge_alphabet[OF o inf _ \<open>?F\<subseteq>L_class\<close>]) (simp add: fin)
  have big: "\<omega> \<le> A" using inf A(1) unfolding less_eq_V_def by blast
  interpret C: constructible_alphabet A by unfold_locales fact+
  let ?H = "C.hull_in (Llevel a)"
  have dx: "C.programs.described x" using x xs(2) A(1) unfolding C.programs.described_def by (intro conjI exI[of _ xs]) auto
  have dd: "C.programs.described (Llevel a)" using D ds(2) A(1) unfolding C.programs.described_def by (intro conjI exI[of _ ds]) auto
  have seedk: "elts k \<subseteq> elts ?H"
  proof
    fix b assume b: "b \<in> elts k"
    have "(succ ^^ 9) b \<in> elts A" using iterated_literal_bound[OF o b, of 9] A(1) by blast
    then have "C.programs.described b" by (rule C.programs.described_ord[OF Ord_in_Ord[OF o b]])
    with b seed show "b \<in> elts ?H" by auto
  qed
  have zero: "0 \<in> elts (Llevel a)" using inf seed by (auto simp: less_eq_V_def)
  have H: "?H \<in> L_class" by (rule C.hull_closed[OF D])
  have sub: "elementary_substructure (elts ?H) (elts (Llevel a))" by (rule C.hull_elementary[OF lev dd zero])
  have "L_lepoll (words A) (words k)" by (rule L_lepoll_words_mono[OF A(2) k A(3)])
  then have "L_lepoll ?H (words k)" by (rule L_lepoll_trans[OF H words_closed[OF A(2)] words_closed[OF k] C.hull_le_words[OF D]])
  then have "L_lepoll ?H k" by (rule L_lepoll_trans[OF H words_closed[OF k] k _ words_le_infinite_ordinal[OF o inf]])
  with seed dx show thesis by (intro that[OF lev H sub seedk]) auto
qed

end
