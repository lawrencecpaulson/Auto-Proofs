section \<open>Ordinal indiscernibles and their common theory\<close>

theory Constructible_Indiscernibles
  imports Constructible_Hierarchy Large_Cardinals.Normal_Partitions
begin

definition order_indiscernibles :: "V set \<Rightarrow> V set \<Rightarrow> bool" where
  "order_indiscernibles D H \<longleftrightarrow> H \<subseteq> D \<and>
    (\<forall>n p. free_variables p \<subseteq> {..<n} \<longrightarrow>
      (\<forall>xs\<in>increasing_tuples H n. \<forall>ys\<in>increasing_tuples H n.
        set_satisfies D ((!) xs) p = set_satisfies D ((!) ys) p))"

lemma order_indiscernibles_mono:
  assumes "order_indiscernibles D H" "K \<subseteq> H"
  shows "order_indiscernibles D K"
  using assms increasing_tuples_mono[OF assms(2)] unfolding order_indiscernibles_def by blast

text \<open>The code records both the length of the tuple and the formula.
  The free-variable bound makes truth independent of the assignment
  outside the tuple, including for sentences at arity zero.\<close>

abbreviation tuple_formula_code where
  "tuple_formula_code n p \<equiv> ord_of_nat (prod_encode (n, formula_number p))"

definition tuple_theory :: "V set \<Rightarrow> V set \<Rightarrow> V" where
  "tuple_theory D H = ZFC_in_HOL.set {i\<in>elts \<omega>. \<exists>n p. i = tuple_formula_code n p \<and>
    free_variables p \<subseteq> {..<n} \<and> (\<exists>xs\<in>increasing_tuples H n. set_satisfies D ((!) xs) p)}"

lemma tuple_theory_real: "elts (tuple_theory D H) \<subseteq> elts \<omega>"
  by (auto simp: tuple_theory_def)

lemma mem_tuple_theory:
  "tuple_formula_code n p \<in> elts (tuple_theory D H) \<longleftrightarrow>
   free_variables p \<subseteq> {..<n} \<and> (\<exists>xs\<in>increasing_tuples H n. set_satisfies D ((!) xs) p)"
  by (auto simp: tuple_theory_def)

lemma tuple_theory_truth:
  assumes "order_indiscernibles D H" "xs \<in> increasing_tuples H n" "free_variables p \<subseteq> {..<n}"
  shows "tuple_formula_code n p \<in> elts (tuple_theory D H) \<longleftrightarrow> set_satisfies D ((!) xs) p"
  using assms unfolding order_indiscernibles_def mem_tuple_theory by blast

context normal_measure
begin

theorem measure_one_indiscernibles:
  assumes "elts \<kappa> \<subseteq> D"
  shows "\<exists>H\<in>U. order_indiscernibles D H"
proof -
  let ?c = "\<lambda>(n,p) xs. set_satisfies D ((!) xs) p"
  obtain H where "H \<in> U" and colours:
    "\<And>q. \<exists>b. \<forall>xs\<in>increasing_tuples H (fst q). ?c q xs = b"
    using simultaneous_homogeneous_tuples[where arity=fst and c="?c"] by blast
  have "\<exists>b. \<forall>xs\<in>increasing_tuples H n. set_satisfies D ((!) xs) p = b" for n p
    using colours[of "(n,p)"] by simp
  moreover have "H \<subseteq> D" using subsets[OF \<open>H \<in> U\<close>] assms by blast
  ultimately have "order_indiscernibles D H" unfolding order_indiscernibles_def by metis
  with \<open>H \<in> U\<close> show ?thesis by blast
qed

corollary Llevel_indiscernibles: "\<exists>H\<in>U. order_indiscernibles (elts (Llevel \<kappa>)) H"
  by (rule measure_one_indiscernibles) (use ordinals_of_Llevel[OF ordinal] in blast)

text \<open>The same set can be thinned for countably many functions on
  tuples. Fix an initial segment. If the value of a function lies below
  the first point of the remaining segment, changing the remaining points
  preserves that value.\<close>

theorem measure_one_stable_indiscernibles:
  fixes f :: "nat \<Rightarrow> V list \<Rightarrow> V"
  assumes "elts \<kappa> \<subseteq> D"
  obtains H where "H \<in> U" "order_indiscernibles D H" "\<And>i k n. stable_below H k n (f i)"
proof -
  let ?P = "\<lambda>(i,k,n) H. stable_below H k n (f i)"
  have "\<exists>B\<in>U. \<forall>q. ?P q B"
  proof (rule countable_thinning)
    fix q :: "nat \<times> nat \<times> nat"
    obtain i k n where q: "q = (i,k,n)" by (cases q) auto
    show "\<exists>B\<in>U. ?P q B" unfolding q by (simp add: stable_below_finite_prefix)
  next
    show "?P q B" if "?P q A" "B \<subseteq> A" for q A B
      using that stable_below_mono by (auto split: prod.splits)
  qed
  then obtain B where "B \<in> U" and stable: "\<And>q. ?P q B" by blast
  obtain A where "A \<in> U" "order_indiscernibles D A" using measure_one_indiscernibles[OF assms] by blast
  have "A \<inter> B \<in> U" using \<open>A \<in> U\<close> \<open>B \<in> U\<close> by (rule measure_Int)
  moreover have "order_indiscernibles D (A \<inter> B)"
    by (rule order_indiscernibles_mono[OF \<open>order_indiscernibles D A\<close> Int_lower1])
  moreover have "stable_below (A \<inter> B) k n (f i)" for i k n
    by (rule stable_below_mono[OF _ Int_lower2]) (use stable[of "(i,k,n)"] in simp)
  ultimately show thesis by (rule that)
qed

end

context cardinal_measure
begin

lemma tuple_theory_eq_in_measure:
  assumes "H \<in> U" "K \<in> U" "order_indiscernibles D H" "order_indiscernibles D K"
  shows "tuple_theory D H = tuple_theory D K"
proof -
  have agree: "tuple_formula_code n p \<in> elts (tuple_theory D H) \<longleftrightarrow>
               tuple_formula_code n p \<in> elts (tuple_theory D K)" if "free_variables p \<subseteq> {..<n}" for n p
  proof -
    obtain xs where "xs \<in> increasing_tuples (H \<inter> K) n"
      using measure_one_increasing_tuples[OF measure_Int[OF assms(1,2)], of n] by blast
    then have "xs \<in> increasing_tuples H n" "xs \<in> increasing_tuples K n"
      using increasing_tuples_mono by (meson Int_lower1 Int_lower2 subsetD)+
    with assms that show ?thesis using tuple_theory_truth by metis
  qed
  show ?thesis
  proof (rule V_equalityI)
    fix i
    have code: "\<exists>n p. i = tuple_formula_code n p \<and> free_variables p \<subseteq> {..<n}"
      if "i \<in> elts (tuple_theory D S)" for S
      using that by (auto simp: tuple_theory_def)
    show "i \<in> elts (tuple_theory D H) \<longleftrightarrow> i \<in> elts (tuple_theory D K)" using code agree by metis
  qed
qed

end

corollary (in normal_measure) unique_tuple_theory:
  assumes "elts \<kappa> \<subseteq> D"
  shows "\<exists>!r. \<exists>H\<in>U. order_indiscernibles D H \<and> r = tuple_theory D H"
proof -
  obtain H where "H \<in> U" "order_indiscernibles D H" using measure_one_indiscernibles[OF assms] by blast
  then show ?thesis by (intro ex1I[of _ "tuple_theory D H"]) (blast intro: tuple_theory_eq_in_measure)+
qed

theorem measurable_L_indiscernibles:
  assumes "measurable_cardinal \<kappa>"
  obtains H where "H \<subseteq> elts \<kappa>" "unbounded_in \<kappa> H" "order_indiscernibles (Collect constructible) H"
proof -
  obtain U where "normal_measure \<kappa> U" using measurable_normal_measure[OF assms] by blast
  then interpret normal_measure \<kappa> U .
  have "elts \<kappa> \<subseteq> Collect constructible" using ordinal ordinals_constructible Ord_in_Ord by blast
  then obtain H where "H \<in> U" "order_indiscernibles (Collect constructible) H"
    using measure_one_indiscernibles by blast
  then show thesis using subsets measure_one_unbounded that by blast
qed

end
