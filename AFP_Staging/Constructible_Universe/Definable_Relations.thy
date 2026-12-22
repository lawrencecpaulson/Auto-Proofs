section \<open>Relations on finite powers\<close>

theory Definable_Relations
  imports Membership_FOL "ZFC_in_HOL.ZFC_Typeclasses"
begin

abbreviation variable_bound where
  "variable_bound p \<equiv> Suc (Max (insert 0 (free_variables p)))"

lemma below_variable_bound: "i \<in> free_variables p \<Longrightarrow> i < variable_bound p"
  by (simp only: less_Suc_eq_le, rule Max_ge) auto

datatype relation_expression =
    Diagonal nat nat | Membership nat nat
  | Intersection relation_expression relation_expression
  | Complement relation_expression
  | Reindex "nat list" relation_expression
  | Project relation_expression

primrec well_scoped :: "nat \<Rightarrow> relation_expression \<Rightarrow> bool" where
  "well_scoped n (Diagonal i j) = (i < n \<and> j < n)"
| "well_scoped n (Membership i j) = (i < n \<and> j < n)"
| "well_scoped n (Intersection s t) = (well_scoped n s \<and> well_scoped n t)"
| "well_scoped n (Complement t) = well_scoped n t"
| "well_scoped n (Reindex js t) = (list.set js \<subseteq> {..<n} \<and> well_scoped (length js) t)"
| "well_scoped n (Project t) = well_scoped (Suc n) t"

primrec in_relation :: "'a set \<Rightarrow> ('a \<times> 'a) set \<Rightarrow> 'a list \<Rightarrow> relation_expression \<Rightarrow> bool" where
  "in_relation D r xs (Diagonal i j) = (xs!i = xs!j)"
| "in_relation D r xs (Membership i j) = ((xs!i,xs!j) \<in> r)"
| "in_relation D r xs (Intersection s t) = (in_relation D r xs s \<and> in_relation D r xs t)"
| "in_relation D r xs (Complement t) = (\<not> in_relation D r xs t)"
| "in_relation D r xs (Reindex js t) = in_relation D r (map ((!) xs) js) t"
| "in_relation D r xs (Project t) = (\<exists>a \<in> D. in_relation D r (a # xs) t)"

subsection \<open>From formulas to relations\<close>

text \<open>The map assigns a coordinate to each free variable. A projection
  introduces a leading coordinate for its witness.\<close>

primrec relation_of :: "(nat \<Rightarrow> nat) \<Rightarrow> membership_formula \<Rightarrow> relation_expression" where
  "relation_of f (Equal x y) = Diagonal (f x) (f y)"
| "relation_of f (Member x y) = Membership (f x) (f y)"
| "relation_of f (Neg p) = Complement (relation_of f p)"
| "relation_of f (Conj p q) = Intersection (relation_of f p) (relation_of f q)"
| "relation_of f (Membership_Logic.Exists x p) =
     Project (relation_of ((Suc \<circ> f)(x := 0)) p)"

lemma well_scoped_relation_of:
  assumes "\<And>i. i \<in> free_variables p \<Longrightarrow> f i < n"
  shows "well_scoped n (relation_of f p)"
  using assms by (induction p arbitrary: n f) (auto simp: fun_upd_def)

theorem in_relation_of:
  "in_relation D r xs (relation_of f p) \<longleftrightarrow> Membership_Logic.satisfies D r ((!) xs \<circ> f) p"
proof (induction p arbitrary: f xs)
  case (Exists x p)
  have "((!) (a # xs) \<circ> (Suc \<circ> f)(x := 0)) = ((!) xs \<circ> f)(x := a)" for a
    by (auto simp: fun_eq_iff fun_upd_def)
  then show ?case by (simp only: relation_of.simps in_relation.simps Membership_Logic.satisfies.simps Exists.IH)
qed simp_all

subsection \<open>From relations to formulas\<close>

primrec formula_of :: "nat list \<Rightarrow> nat \<Rightarrow> relation_expression \<Rightarrow> membership_formula" where
  "formula_of vs k (Diagonal i j) = Equal (vs!i) (vs!j)"
| "formula_of vs k (Membership i j) = Member (vs!i) (vs!j)"
| "formula_of vs k (Intersection s t) = Conj (formula_of vs k s) (formula_of vs k t)"
| "formula_of vs k (Complement t) = Neg (formula_of vs k t)"
| "formula_of vs k (Reindex js t) = formula_of (map ((!) vs) js) k t"
| "formula_of vs k (Project t) = Membership_Logic.Exists k (formula_of (k # vs) (Suc k) t)"

lemma free_variables_formula_of:
  assumes "well_scoped (length vs) t"
  shows "free_variables (formula_of vs k t) \<subseteq> list.set vs"
  using assms
proof (induction t arbitrary: vs k)
  case (Reindex js t)
  have "list.set (map ((!) vs) js) \<subseteq> list.set vs"
    using Reindex.prems by (auto intro: nth_mem)
  moreover have "well_scoped (length (map ((!) vs) js)) t" using Reindex.prems by simp
  ultimately show ?case using Reindex.IH by fastforce
next
  case (Project t)
  then have "free_variables (formula_of (k # vs) (Suc k) t) \<subseteq> list.set (k # vs)"
    by (intro Project.IH) simp
  then show ?case by auto
qed auto

theorem satisfies_formula_of:
  assumes "well_scoped (length vs) t" "list.set vs \<subseteq> {..<k}"
  shows "Membership_Logic.satisfies D r e (formula_of vs k t) \<longleftrightarrow> in_relation D r (map e vs) t"
  using assms
proof (induction t arbitrary: vs k e)
  case (Reindex js t)
  have indices: "\<And>i. i \<in> list.set js \<Longrightarrow> i < length vs" using Reindex.prems by auto
  have "list.set (map ((!) vs) js) \<subseteq> {..<k}"
    using indices Reindex.prems(2) by (auto intro: nth_mem)
  then show ?case using Reindex.IH[of "map ((!) vs) js" k e] Reindex.prems indices
    by (simp add: map_map cong: map_cong)
next
  case (Project t)
  have fresh: "list.set (k # vs) \<subseteq> {..<Suc k}" using Project.prems by auto
  have unchanged: "map (e(k := a)) vs = map e vs" for a
    by (rule map_cong) (use Project.prems in auto)
  have scoped: "well_scoped (length (k # vs)) t" using Project.prems by simp
  show ?case by (simp only: formula_of.simps Membership_Logic.satisfies.simps in_relation.simps
                           Project.IH[OF scoped fresh] list.map fun_upd_same unchanged)
qed simp_all

subsection \<open>Truth tables as sets in the universe\<close>

definition tuples :: "'a set \<Rightarrow> nat \<Rightarrow> 'a list set" where
  "tuples D n = {xs. length xs = n \<and> list.set xs \<subseteq> D}"

lemma tuples_zero [simp]: "tuples D 0 = {[]}"
  by (auto simp: tuples_def)

lemma tuples_Suc: "tuples D (Suc n) = (\<lambda>(a,xs). a # xs) ` (D \<times> tuples D n)"
  by (auto simp: tuples_def length_Suc_conv)

lemma small_tuples: "small D \<Longrightarrow> small (tuples D n)"
  by (induction n) (simp_all add: tuples_Suc finite_imp_small small_Times)

abbreviation tuple_code :: "V list \<Rightarrow> V" where "tuple_code \<equiv> V_of_list id"

definition tabulate :: "V \<Rightarrow> nat \<Rightarrow> (V list \<Rightarrow> bool) \<Rightarrow> V" where
  "tabulate A n P = ZFC_in_HOL.set (tuple_code ` {xs \<in> tuples (elts A) n. P xs})"

lemma mem_tabulate:
  "tuple_code xs \<in> elts (tabulate A n P) \<longleftrightarrow> xs \<in> tuples (elts A) n \<and> P xs"
proof -
  have "inj tuple_code" by (rule inj_V_of_list) simp
  then show ?thesis by (simp add: tabulate_def small_tuples image_iff inj_eq)
qed

lemma tabulate_cong:
  assumes "\<And>xs. xs \<in> tuples (elts A) n \<Longrightarrow> P xs \<longleftrightarrow> Q xs"
  shows "tabulate A n P = tabulate A n Q"
proof -
  have "{xs \<in> tuples (elts A) n. P xs} = {xs \<in> tuples (elts A) n. Q xs}"
    using assms by blast
  then show ?thesis by (simp only: tabulate_def)
qed

definition relation_table :: "V \<Rightarrow> nat \<Rightarrow> relation_expression \<Rightarrow> V" where
  "relation_table A n t = tabulate A n (\<lambda>xs. in_relation (elts A) universe_membership xs t)"

lemma mem_relation_table:
  "tuple_code xs \<in> elts (relation_table A n t) \<longleftrightarrow>
   xs \<in> tuples (elts A) n \<and> in_relation (elts A) universe_membership xs t"
  by (simp only: relation_table_def mem_tabulate)

end
