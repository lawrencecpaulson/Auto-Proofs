section \<open>Reflection to constructible levels\<close>

theory Constructible_Reflection
  imports Constructible_Hierarchy Table_Sections
begin

abbreviation L_class where "L_class \<equiv> Collect constructible"

lemma Llevel_subset: "Ord a \<Longrightarrow> elts (Llevel a) \<subseteq> L_class"
  unfolding constructible_def by blast

lemma L_transitive: "A \<in> L_class \<Longrightarrow> elts A \<subseteq> L_class"
  using Transset_Llevel unfolding constructible_def Transset_def less_eq_V_def by blast

lemma Llevel_bound:
  assumes "small S" "S \<subseteq> L_class"
  obtains a where "Ord a" "S \<subseteq> elts (Llevel a)"
proof -
  have "\<forall>x\<in>S. \<exists>a. Ord a \<and> x \<in> elts (Llevel a)" using assms(2) unfolding constructible_def by blast
  from bchoice[OF this] obtain f where levels: "\<And>x. x \<in> S \<Longrightarrow> Ord (f x) \<and> x \<in> elts (Llevel (f x))"
    by blast
  let ?a = "Sup (f ` S)"
  have "Ord ?a" by (intro Ord_Sup) (use levels in blast)
  have "f x \<le> ?a" if "x \<in> S" for x
    by (rule ZFC_in_HOL.Sup_upper) (use assms that in auto)
  then have "x \<in> elts (Llevel ?a)" if "x \<in> S" for x
    using levels[OF that] Llevel_mono[of "f x" ?a] that by auto
  then show thesis by (rule_tac that[OF \<open>Ord ?a\<close>]) blast
qed

lemma Llevel_Sup:
  assumes "small S"
  shows "elts (Llevel (Sup S)) = (\<Union>a\<in>S. elts (Llevel a))"
  using assms by (auto simp: mem_Llevel) blast

lemma small_lists_over: "small S \<Longrightarrow> small (lists S)"
proof -
  have "lists S = (\<Union>n. tuples S n)" unfolding tuples_def by auto
  then show "small S \<Longrightarrow> small (lists S)" by (simp add: small_tuples)
qed

lemma closed_Llevel:
  fixes f :: "'i::countable \<Rightarrow> V list \<Rightarrow> V"
  assumes "small X" "X \<subseteq> L_class"
    and closed: "\<And>i xs. list.set xs \<subseteq> L_class \<Longrightarrow> constructible (f i xs)"
  obtains a where "Ord a" "X \<subseteq> elts (Llevel a)"
    "\<And>i xs. list.set xs \<subseteq> elts (Llevel a) \<Longrightarrow> f i xs \<in> elts (Llevel a)"
proof -
  obtain a where "Ord a" "X \<subseteq> elts (Llevel a)" by (rule Llevel_bound[OF assms(1,2)])
  let ?W = "\<lambda>b. \<Union>i. f i ` lists (elts (Llevel b))"
  have "\<exists>c. Ord c \<and> b \<le> c \<and> ?W b \<subseteq> elts (Llevel c)" if "Ord b" for b
  proof -
    have "small (?W b)" by (simp add: small_lists_over)
    moreover have "?W b \<subseteq> L_class" using closed Llevel_subset[OF that] by auto
    ultimately obtain d where "Ord d" "?W b \<subseteq> elts (Llevel d)" by (rule Llevel_bound)
    then show ?thesis using Llevel_mono[of d "b \<squnion> d"] that
      by (intro exI[of _ "b \<squnion> d"]) (auto simp: Ord_sup less_eq_V_def)
  qed
  then obtain g where step: "\<And>b. Ord b \<Longrightarrow> Ord (g b) \<and> b \<le> g b \<and> ?W b \<subseteq> elts (Llevel (g b))" by metis
  let ?b = "\<lambda>n. (g ^^ n) a"
  let ?s = "Sup (range ?b)"
  have ord: "Ord (?b n)" for n by (induction n) (use \<open>Ord a\<close> step in auto)
  then have "Ord ?s" by (intro Ord_Sup) blast
  have mono: "mono ?b" by (rule incseq_SucI) (use step ord in auto)
  have levels: "elts (Llevel ?s) = (\<Union>n. elts (Llevel (?b n)))"
    by (simp add: Llevel_Sup)
  have finite_bound: "\<exists>n. list.set xs \<subseteq> elts (Llevel (?b n))" if "list.set xs \<subseteq> elts (Llevel ?s)" for xs
    using that
  proof (induction xs)
    case (Cons x xs)
    then obtain i j where "x \<in> elts (Llevel (?b i))" "list.set xs \<subseteq> elts (Llevel (?b j))"
      using levels by auto
    moreover have "Llevel (?b i) \<le> Llevel (?b (max i j))" "Llevel (?b j) \<le> Llevel (?b (max i j))"
      by (intro Llevel_mono monoD[OF mono], simp)+
    ultimately show ?case by (intro exI[of _ "max i j"]) (auto simp: less_eq_V_def)
  qed simp
  have "f i xs \<in> elts (Llevel ?s)" if "list.set xs \<subseteq> elts (Llevel ?s)" for i xs
  proof -
    from finite_bound[OF that] obtain n where "list.set xs \<subseteq> elts (Llevel (?b n))" by blast
    then have "f i xs \<in> ?W (?b n)" by (intro UN_I[of i] imageI) auto
    with step[OF ord[of n]] have "f i xs \<in> elts (Llevel (?b (Suc n)))" by auto
    then show ?thesis unfolding levels by blast
  qed
  moreover have "X \<subseteq> elts (Llevel ?s)"
    using UN_upper[of "0::nat" UNIV "\<lambda>n. elts (Llevel (?b n))"] \<open>X \<subseteq> elts (Llevel a)\<close> levels by auto
  ultimately show thesis using \<open>Ord ?s\<close> that by blast
qed

definition witness_or_zero :: "V set \<Rightarrow> V" where
  "witness_or_zero S = (if S = {} then 0 else some_elem S)"

lemma witness_or_zero_empty [simp]: "witness_or_zero {} = 0"
  by (simp add: witness_or_zero_def)

lemma witness_or_zero_mem: "S \<noteq> {} \<Longrightarrow> witness_or_zero S \<in> S"
  by (simp add: witness_or_zero_def some_elem_nonempty)

lemma witness_or_zero_closed: "\<lbrakk>S \<subseteq> M; 0 \<in> M\<rbrakk> \<Longrightarrow> witness_or_zero S \<in> M"
  using witness_or_zero_mem[of S] by (cases "S = {}") auto

definition elementary_level where
  "elementary_level a \<longleftrightarrow> Ord a \<and> (\<forall>p e. range e \<subseteq> elts (Llevel a) \<longrightarrow>
    set_satisfies (elts (Llevel a)) e p = set_satisfies L_class e p)"

text \<open>The choice of witnesses takes place in HOL. Each formula depends
  on a finite parameter tuple. At the union of the chain, such a tuple
  already belongs to a single earlier level.\<close>

theorem L_reflection:
  assumes "small X" "X \<subseteq> L_class"
  obtains a where "elementary_level a" "X \<subseteq> elts (Llevel a)"
proof -
  let ?P = "\<lambda>(v,p) xs y. constructible y \<and> set_satisfies L_class (((!) xs)(v:=y)) p"
  let ?w = "\<lambda>q xs. witness_or_zero {y. ?P q xs y}"
  have closed: "?w q xs \<in> L_class" for q xs
    by (rule witness_or_zero_closed) (cases q; use ordinals_constructible[OF Ord_0] in auto)+
  obtain a where "Ord a" "X \<subseteq> elts (Llevel a)" and witnesses:
      "\<And>q xs. list.set xs \<subseteq> elts (Llevel a) \<Longrightarrow> ?w q xs \<in> elts (Llevel a)"
    by (rule closed_Llevel[OF assms, where f="?w"]) (use closed in auto)
  let ?D = "elts (Llevel a)"
  have "set_satisfies ?D e p = set_satisfies L_class e p" if "range e \<subseteq> ?D" for e p
    using that
  proof (induction p arbitrary: e)
    case (Exists v p)
    let ?n = "variable_bound p"
    let ?xs = "map e [0..<?n]"
    have same: "set_satisfies L_class (((!) ?xs)(v:=y)) p = set_satisfies L_class (e(v:=y)) p" for y
    proof (rule satisfies_cong)
      fix i assume "i \<in> free_variables p"
      then have "i < ?n" by (rule below_variable_bound)
      then show "(((!) ?xs)(v:=y)) i = (e(v:=y)) i" by (simp del: upt_Suc)
    qed
    have in_level: "?w (v,p) ?xs \<in> ?D" by (rule witnesses) (use Exists.prems in auto)
    have witness: "\<exists>y\<in>?D. set_satisfies L_class (e(v:=y)) p"
      if "\<exists>y\<in>L_class. set_satisfies L_class (e(v:=y)) p"
    proof -
      from that same have "{y. ?P (v,p) ?xs y} \<noteq> {}" by auto
      from witness_or_zero_mem[OF this] in_level same show ?thesis by auto
    qed
    have "range (e(v:=y)) \<subseteq> ?D" if "y \<in> ?D" for y using that Exists.prems by (auto simp: image_subset_iff)
    then have point: "set_satisfies ?D (e(v:=y)) p = set_satisfies L_class (e(v:=y)) p"
      if "y \<in> ?D" for y using Exists.IH that by blast
    show ?case
      unfolding Membership_Logic.satisfies.simps(5)
      using witness Llevel_subset[OF \<open>Ord a\<close>] by (simp only: point cong: bex_cong) blast
  qed simp_all
  with \<open>Ord a\<close> have "elementary_level a" unfolding elementary_level_def by blast
  then show thesis by (rule that[OF _ \<open>X \<subseteq> elts (Llevel a)\<close>])
qed

end
