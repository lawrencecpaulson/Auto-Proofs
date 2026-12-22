section \<open>Instantiating the free variables of membership formulas\<close>

theory Formula_Arguments
  imports Rudimentary_Functions
begin

text \<open>Composing the translations through relation expressions renames the
  free variables while allocating fresh names for all bound variables.\<close>

definition rename_formula where
  "rename_formula p f =
    (let n = variable_bound p; vs = map f [0..<n]
     in formula_of vs (Suc (Max (list.set vs))) (relation_of id p))"

lemma satisfies_rename_formula:
  "set_satisfies M e (rename_formula p f) \<longleftrightarrow> set_satisfies M (e \<circ> f) p"
proof -
  let ?n = "variable_bound p"
  let ?vs = "map f [0..<?n]"
  note bound = below_variable_bound[where p="p"]
  have scoped: "well_scoped (length ?vs) (relation_of id p)"
    by (rule well_scoped_relation_of) (simp add: bound del: upt_Suc)
  have fresh: "list.set ?vs \<subseteq> {..<Suc (Max (list.set ?vs))}"
    by (intro subsetI) (metis Max_ge finite_set lessThan_iff less_Suc_eq_le)
  have "set_satisfies M e (rename_formula p f) \<longleftrightarrow>
        set_satisfies M ((!) (map e ?vs) \<circ> id) p"
    unfolding rename_formula_def Let_def
    by (simp only: satisfies_formula_of[OF scoped fresh] in_relation_of)
  also have "\<dots> \<longleftrightarrow> set_satisfies M (e \<circ> f) p"
    by (rule satisfies_cong) (simp add: bound del: upt_Suc)
  finally show ?thesis .
qed

primrec prefix_env :: "'a list \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a" where
  "prefix_env [] e = e"
| "prefix_env (x#xs) e = case_nat x (prefix_env xs e)"

lemma prefix_env_map: "f \<circ> prefix_env xs e = prefix_env (map f xs) (f \<circ> e)"
  by (induction xs) (auto simp: fun_eq_iff split: nat.splits)

text \<open>A call passes the named arguments first, followed by the part of
  the caller's valuation starting at b. A step formula can therefore keep
  its parameters while a surrounding quantifier introduces a local value.\<close>

definition call_formula where
  "call_formula p js b = rename_formula p (prefix_env js ((+) b))"

lemma satisfies_call_formula:
  "set_satisfies M e (call_formula p js b) \<longleftrightarrow>
   set_satisfies M (prefix_env (map e js) (\<lambda>i. e (b+i))) p"
  by (simp only: call_formula_def satisfies_rename_formula prefix_env_map) (simp add: comp_def)

lemma satisfies_call_zero:
  "set_satisfies M e (call_formula p js 0) \<longleftrightarrow> set_satisfies M (prefix_env (map e js) e) p"
  by (simp add: satisfies_call_formula)

lemma range_prefix_env:
  "range (prefix_env xs e) \<subseteq> M" if "list.set xs \<subseteq> M" "range e \<subseteq> M"
  using that by (induction xs) (auto simp: image_subset_iff split: nat.splits)

lemma range_call_args:
  assumes "range e \<subseteq> M"
  shows "range (prefix_env (map e js) e) \<subseteq> M"
  by (rule range_prefix_env) (use assms in auto)

lemma satisfies_unique_exists:
  assumes "a \<in> M" and "\<And>x. x \<in> M \<Longrightarrow> set_satisfies M (e(i:=x)) p \<longleftrightarrow> x=a"
  shows "set_satisfies M e (Membership_Logic.Exists i (Conj p q)) \<longleftrightarrow> set_satisfies M (e(i:=a)) q"
  using assms unfolding Membership_Logic.satisfies.simps by blast

context transitive_ZF
begin

lemma satisfies_pair_member_call:
  assumes "range e \<subseteq> M"
  shows "set_satisfies M e (call_formula pair_member_fm [0,0,0,r,j,i] 0)
         \<longleftrightarrow> \<langle>e i,e j\<rangle> \<in> elts (e r)"
proof -
  let ?g = "prefix_env (map e [0,0,0,r,j,i]) e"
  have "range ?g \<subseteq> M" by (rule range_call_args[OF assms])
  from bounded_absolute[OF bounded_pair_member this transitive] show ?thesis
    by (simp add: satisfies_call_formula satisfies_pair_member)
qed

lemma vinsert_closed:
  assumes "x \<in> M" "A \<in> M" shows "vinsert x A \<in> M"
proof -
  have "ZFC_in_HOL.set {x} \<in> M" using doubleton_closed[OF assms(1,1)] by simp
  from union_closed[OF doubleton_closed[OF this assms(2)]] have "Sup {ZFC_in_HOL.set {x},A} \<in> M" by simp
  moreover have "Sup {ZFC_in_HOL.set {x},A} = vinsert x A" by (rule ZFC_in_HOL.ext) auto
  ultimately show ?thesis by simp
qed

lemma finite_set_closed:
  assumes "finite X" "X \<subseteq> M"
  shows "ZFC_in_HOL.set X \<in> M"
  using assms
proof induction
  case (insert x F)
  have "vinsert x (ZFC_in_HOL.set F) \<in> M" using insert by (intro vinsert_closed) auto
  with insert.hyps show ?case by (simp add: vinsert_def finite_imp_small)
qed (simp add: zero_closed)

lemma nat_closed [simp]: "ord_of_nat n \<in> M"
  using transitive[OF omega_closed] ord_of_nat_\<omega> by blast

end

end
