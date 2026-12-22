section \<open>Generating the definable relations in finitely many steps\<close>

theory Definability_Stages
  imports Definable_Powerset
begin

text \<open>A stage stores relations together with their arities. Each operation
  takes only tables from the preceding stage. Its definition makes no reference
  to formulas or relation expressions.\<close>

abbreviation row :: "V list \<Rightarrow> V \<Rightarrow> bool" where
  "row xs R \<equiv> tuple_code xs \<in> elts R"

definition reindex_table where
  "reindex_table A n js R = tabulate A n (\<lambda>xs. row (map ((!) xs) js) R)"

definition project_table where
  "project_table A n R = tabulate A n (\<lambda>xs. \<exists>a \<in> elts A. row (a # xs) R)"

lemma table_equations:
  "relation_table A n (Diagonal i j) = tabulate A n (\<lambda>xs. xs!i = xs!j)"
  "relation_table A n (Membership i j) = tabulate A n (\<lambda>xs. xs!i \<in> elts (xs!j))"
  "relation_table A n (Intersection s t) = relation_table A n s \<sqinter> relation_table A n t"
  "relation_table A n (Complement s) = tabulate A n (\<lambda>xs. \<not> row xs (relation_table A n s))"
  "relation_table A n (Project t) = project_table A n (relation_table A (Suc n) t)"
  "list.set js \<subseteq> {..<n} \<Longrightarrow>
     relation_table A n (Reindex js t) = reindex_table A n js (relation_table A (length js) t)"
proof -
  show "relation_table A n (Diagonal i j) = tabulate A n (\<lambda>xs. xs!i = xs!j)"
    and "relation_table A n (Membership i j) = tabulate A n (\<lambda>xs. xs!i \<in> elts (xs!j))"
    by (simp_all add: relation_table_def)
  have inf_elts: "elts (R \<sqinter> T) = elts R \<inter> elts T" for R T
    using down[OF Int_lower1, of R "elts T"] by (simp add: inf_V_def)
  have inject: "inj tuple_code" by (rule inj_V_of_list) simp
  show "relation_table A n (Intersection s t) = relation_table A n s \<sqinter> relation_table A n t"
    using inject by (intro ZFC_in_HOL.ext) (auto simp: inf_elts relation_table_def tabulate_def small_tuples inj_eq)
  show "relation_table A n (Complement s) = tabulate A n (\<lambda>xs. \<not> row xs (relation_table A n s))"
    unfolding relation_table_def by (rule tabulate_cong) (simp add: mem_tabulate)
  show "relation_table A n (Project t) = project_table A n (relation_table A (Suc n) t)"
    unfolding relation_table_def project_table_def
    by (rule tabulate_cong, simp only: in_relation.simps mem_tabulate) (auto simp: tuples_def)
  assume "list.set js \<subseteq> {..<n}"
  then have "map ((!) xs) js \<in> tuples (elts A) (length js)" if "xs \<in> tuples (elts A) n" for xs
    using that by (auto simp: tuples_def intro: nth_mem)
  then show "relation_table A n (Reindex js t) = reindex_table A n js (relation_table A (length js) t)"
    unfolding relation_table_def reindex_table_def
    by (intro tabulate_cong, simp only: in_relation.simps mem_tabulate) blast
qed

inductive table_step :: "V \<Rightarrow> (nat \<times> V) set \<Rightarrow> nat \<Rightarrow> V \<Rightarrow> bool"
  for A S where
  diagonal: "i < n \<Longrightarrow> j < n \<Longrightarrow> table_step A S n (tabulate A n (\<lambda>xs. xs!i = xs!j))"
| member: "i < n \<Longrightarrow> j < n \<Longrightarrow> table_step A S n (tabulate A n (\<lambda>xs. xs!i \<in> elts (xs!j)))"
| meet: "(n,R) \<in> S \<Longrightarrow> (n,T) \<in> S \<Longrightarrow> table_step A S n (R \<sqinter> T)"
| compl: "(n,R) \<in> S \<Longrightarrow> table_step A S n (tabulate A n (\<lambda>xs. \<not> row xs R))"
| project: "(Suc n,R) \<in> S \<Longrightarrow> table_step A S n (project_table A n R)"
| reindex: "(length js,R) \<in> S \<Longrightarrow> list.set js \<subseteq> {..<n} \<Longrightarrow> table_step A S n (reindex_table A n js R)"

primrec table_stage :: "V \<Rightarrow> nat \<Rightarrow> (nat \<times> V) set" where
  "table_stage A 0 = {}"
| "table_stage A (Suc k) = {(n,R). table_step A (table_stage A k) n R}"

lemma table_step_mono:
  assumes "table_step A S n R" "S \<subseteq> T"
  shows "table_step A T n R"
  using assms by (induction rule: table_step.induct) (auto intro: table_step.intros)

lemma table_stage_mono: "i \<le> j \<Longrightarrow> table_stage A i \<subseteq> table_stage A j"
proof (rule lift_Suc_mono_le)
  show "table_stage A k \<subseteq> table_stage A (Suc k)" for k
    by (induction k) (auto intro: table_step_mono)
qed

lemma table_stage_sound:
  assumes "(n,R) \<in> table_stage A k"
  shows "\<exists>t. well_scoped n t \<and> R = relation_table A n t"
  using assms
proof (induction k arbitrary: n R)
  case (Suc k)
  from Suc.prems have "table_step A (table_stage A k) n R" by simp
  then show ?case
  proof cases
    case (diagonal i j)
    then show ?thesis by (intro exI[of _ "Diagonal i j"]) (simp add: table_equations)
  next
    case (member i j)
    then show ?thesis by (intro exI[of _ "Membership i j"]) (simp add: table_equations)
  next
    case (meet P Q)
    then obtain s t where "well_scoped n s" "P = relation_table A n s"
      "well_scoped n t" "Q = relation_table A n t" using Suc.IH by blast
    with meet show ?thesis by (intro exI[of _ "Intersection s t"]) (simp add: table_equations)
  next
    case (compl P)
    then obtain t where "well_scoped n t" "P = relation_table A n t" using Suc.IH by blast
    with compl show ?thesis by (intro exI[of _ "Complement t"]) (simp add: table_equations)
  next
    case (project P)
    then obtain t where "well_scoped (Suc n) t" "P = relation_table A (Suc n) t" using Suc.IH by blast
    with project show ?thesis by (intro exI[of _ "Project t"]) (simp add: table_equations)
  next
    case (reindex js P)
    then obtain t where "well_scoped (length js) t" "P = relation_table A (length js) t"
      using Suc.IH by blast
    with reindex show ?thesis by (intro exI[of _ "Reindex js t"]) (simp add: table_equations)
  qed
qed simp

primrec expression_depth :: "relation_expression \<Rightarrow> nat" where
  "expression_depth (Diagonal i j) = 1"
| "expression_depth (Membership i j) = 1"
| "expression_depth (Intersection s t) = Suc (max (expression_depth s) (expression_depth t))"
| "expression_depth (Complement t) = Suc (expression_depth t)"
| "expression_depth (Reindex js t) = Suc (expression_depth t)"
| "expression_depth (Project t) = Suc (expression_depth t)"

lemma relation_table_in_stage:
  assumes "well_scoped n t"
  shows "(n, relation_table A n t) \<in> table_stage A (expression_depth t)"
  using assms
proof (induction t arbitrary: n)
  case (Intersection s t)
  let ?k = "max (expression_depth s) (expression_depth t)"
  have "(n, relation_table A n s) \<in> table_stage A ?k"
    using Intersection table_stage_mono[of "expression_depth s" ?k A] by auto
  moreover have "(n, relation_table A n t) \<in> table_stage A ?k"
    using Intersection table_stage_mono[of "expression_depth t" ?k A] by auto
  ultimately show ?case by (simp add: table_equations table_step.meet)
qed (auto simp: table_equations intro: table_step.intros)

theorem Def_iff_stage_section:
  "X \<in> elts (Def A) \<longleftrightarrow>
   (\<exists>bs k R. list.set bs \<subseteq> elts A \<and> (Suc (length bs),R) \<in> table_stage A k \<and>
      X = table_section A R bs)"
  unfolding Def_iff_table_section using table_stage_sound relation_table_in_stage by metis

subsection \<open>Coding the stages as sets\<close>

abbreviation tagged_table :: "nat \<times> V \<Rightarrow> V" where
  "tagged_table \<equiv> \<lambda>(n,R). \<langle>ord_of_nat n, R\<rangle>"

definition coded_stage :: "V \<Rightarrow> nat \<Rightarrow> V" where
  "coded_stage A k = ZFC_in_HOL.set (tagged_table ` table_stage A k)"

lemma small_table_stage: "small (table_stage A k)"
proof -
  let ?bound = "\<lambda>n. VPow (tabulate A n (\<lambda>_. True))"
  have "relation_table A n t \<le> tabulate A n (\<lambda>_. True)" for n t
    by (auto simp: less_eq_V_def relation_table_def tabulate_def small_tuples)
  then have "table_stage A k \<subseteq> Sigma UNIV (\<lambda>n. elts (?bound n))"
    using table_stage_sound by fastforce
  moreover have "small (Sigma UNIV (\<lambda>n. elts (?bound n)))" by simp
  ultimately show ?thesis by (rule smaller_than_small[rotated])
qed

lemma mem_coded_stage:
  "\<langle>ord_of_nat n, R\<rangle> \<in> elts (coded_stage A k) \<longleftrightarrow> (n,R) \<in> table_stage A k"
  by (auto simp: coded_stage_def small_table_stage image_iff intro!: bexI[of _ "(n,R)"])

theorem Def_iff_coded_stage:
  "X \<in> elts (Def A) \<longleftrightarrow>
   (\<exists>bs k R. list.set bs \<subseteq> elts A \<and>
      \<langle>ord_of_nat (Suc (length bs)), R\<rangle> \<in> elts (coded_stage A k) \<and> X = table_section A R bs)"
  by (simp only: Def_iff_stage_section mem_coded_stage)

definition stage_tables where
  "stage_tables A k = ZFC_in_HOL.set (snd ` table_stage A k)"

definition definable_tables :: "V \<Rightarrow> V" where
  "definable_tables A = Sup (range (stage_tables A))"

lemma mem_definable_tables:
  "R \<in> elts (definable_tables A) \<longleftrightarrow> (\<exists>n k. (n,R) \<in> table_stage A k)"
  unfolding definable_tables_def stage_tables_def
  by (simp add: small_table_stage image_iff) (metis prod.collapse snd_conv)

lemma row_in_relation_table:
  assumes "z \<in> elts (relation_table A n t)"
  obtains xs where "z = tuple_code xs" "xs \<in> tuples (elts A) n"
  using assms by (auto simp: relation_table_def tabulate_def small_tuples)

lemma nonempty_table_section:
  assumes "R \<in> elts (definable_tables A)" "\<langle>x,b\<rangle> \<in> elts R"
  obtains bs k where "b = tuple_code bs" "list.set bs \<subseteq> elts A"
    "(Suc (length bs), R) \<in> table_stage A k"
proof -
  obtain n k where "(n,R) \<in> table_stage A k" using assms(1) by (auto simp: mem_definable_tables)
  then obtain t where "R = relation_table A n t" using table_stage_sound by blast
  with assms(2) obtain xs where "\<langle>x,b\<rangle> = tuple_code xs" "xs \<in> tuples (elts A) n"
    using row_in_relation_table by metis
  with \<open>(n,R) \<in> table_stage A k\<close> show thesis by (cases xs) (auto simp: tuples_def intro: that)
qed

end
