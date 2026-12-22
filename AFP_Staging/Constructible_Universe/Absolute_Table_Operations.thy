section \<open>The operations generating a stage of tables\<close>

theory Absolute_Table_Operations
  imports Model_Formulas
begin

definition tuple_over where
  "tuple_over M A N x \<longleftrightarrow> (\<exists>B\<in>M. formula_test power_fm M [A,N,B] \<and> x \<in> elts B)"

lemma fo_tuple_over [first_order_intros]: "first_order (\<lambda>M e. tuple_over M (e a) (e n) (e x))"
  unfolding tuple_over_def by synthesize_formula

datatype table_operation = Compare bool | Meet | Invert | Drop | Substitute

fun accepts_row where
  "accepts_row (Compare b) M A w u v x = (\<exists>y\<in>M. \<exists>z\<in>M.
     formula_test lookup_fm M [x,u,y] \<and> formula_test lookup_fm M [x,v,z] \<and>
     (if b then y=z else y \<in> elts z))"
| "accepts_row Meet M A w u v x = (x \<in> elts u \<and> x \<in> elts v)"
| "accepts_row Invert M A w u v x = (x \<notin> elts u)"
| "accepts_row Drop M A w u v x = (\<exists>y\<in>M. y \<in> elts A \<and> \<langle>y,x\<rangle> \<in> elts u)"
| "accepts_row Substitute M A w u v x = (\<exists>y\<in>M. y \<in> elts u \<and> formula_test reindex_fm M [x,v,y,w])"

fun operands where
  "operands (Compare b) M S N w u v = (u \<in> elts N \<and> v \<in> elts N)"
| "operands Meet M S N w u v = (\<langle>N,u\<rangle> \<in> elts S \<and> \<langle>N,v\<rangle> \<in> elts S)"
| "operands Invert M S N w u v = (\<langle>N,u\<rangle> \<in> elts S)"
| "operands Drop M S N w u v = (\<exists>l\<in>M. l=succ N \<and> \<langle>l,u\<rangle> \<in> elts S)"
| "operands Substitute M S N w u v = (\<exists>l\<in>M. l \<in> elts w \<and> \<langle>l,u\<rangle> \<in> elts S \<and> tuple_over M N l v)"

lemma fo_accepts_row [first_order_intros]:
  "first_order (\<lambda>M e. accepts_row h M (e a) (e w) (e u) (e v) (e x))"
proof (cases h)
  case (Compare b) show ?thesis by (cases b; simp only: Compare accepts_row.simps if_True if_False; synthesize_formula)
qed (simp only: accepts_row.simps, synthesize_formula)+

lemma fo_operands [first_order_intros]:
  "first_order (\<lambda>M e. operands h M (e s) (e n) (e w) (e u) (e v))"
  by (cases h) (simp only: operands.simps, synthesize_formula)+

definition operation_table where
  "operation_table h M A n u v = tabulate A n (accepts_row h M A \<omega> u v \<circ> tuple_code)"

definition tabulates_operation where
  "tabulates_operation h M A N w u v R \<longleftrightarrow>
   (\<forall>x\<in>M. x \<in> elts R \<longleftrightarrow> tuple_over M A N x \<and> accepts_row h M A w u v x)"

lemma fo_tabulates_operation [first_order_intros]:
  "first_order (\<lambda>M e. tabulates_operation h M (e a) (e n) (e w) (e u) (e v) (e r))"
  unfolding tabulates_operation_def by synthesize_formula

context transitive_ZF
begin

lemma tuple_over_iff:
  assumes "A \<in> M" "x \<in> M"
  shows "tuple_over M A (ord_of_nat n) x \<longleftrightarrow> x \<in> elts (tuple_power A n)"
proof -
  have point: "formula_test power_fm M [A,ord_of_nat n,B] \<longleftrightarrow> B = tuple_power A n" if "B \<in> M" for B
  proof -
    let ?e = "prefix_env [A,ord_of_nat n,B] (\<lambda>_. A)"
    have "range ?e \<subseteq> M" by (intro range_prefix_env) (use assms that in auto)
    from tuple_power_absolute[OF this, of n] show ?thesis by simp
  qed
  show ?thesis unfolding tuple_over_def using power_closed[OF assms(1), of n] point by blast
qed

lemma operation_table_elts:
  "elts (operation_table h M A n u v) = {x\<in>elts (tuple_power A n). accepts_row h M A \<omega> u v x}"
  by (auto simp: operation_table_def elts_tuple_power tabulate_def small_tuples)

lemma operation_table_closed:
  assumes "A \<in> M" "u \<in> M" "v \<in> M"
  shows "operation_table h M A n u v \<in> M"
proof -
  let ?e = "prefix_env [A,\<omega>,u,v] (\<lambda>_. A)"
  have env: "range ?e \<subseteq> M" using assms omega_closed by (intro range_prefix_env) auto
  have "ZFC_in_HOL.set {x\<in>elts (tuple_power A n). accepts_row h M A \<omega> u v x} \<in> M"
    using separate_formula[OF fo_accepts_row[where h=h and a=0 and w=1 and u=2 and v=3 and x=4]
      power_closed[OF assms(1), of n] env, where v=4] by simp
  then show ?thesis by (simp flip: operation_table_elts)
qed

lemma tabulates_operation_iff:
  assumes "A \<in> M" "R \<in> M" "u \<in> M" "v \<in> M"
  shows "tabulates_operation h M A (ord_of_nat n) \<omega> u v R \<longleftrightarrow> R = operation_table h M A n u v"
  using model_extensionality[OF assms(2) operation_table_closed[OF assms(1,3,4), of h n]]
  by (simp only: tabulates_operation_def operation_table_elts mem_Collect_eq tuple_over_iff[OF assms(1)] cong: ball_cong)

lemma row_lookup:
  assumes "list.set xs \<subseteq> M" "k < length xs" "y \<in> M"
  shows "formula_test lookup_fm M [tuple_code xs,ord_of_nat k,y] \<longleftrightarrow> y = xs!k"
proof -
  let ?e = "prefix_env [tuple_code xs,ord_of_nat k,y] (\<lambda>_. tuple_code xs)"
  have "range ?e \<subseteq> M" by (intro range_prefix_env) (use assms tuple_code_closed in auto)
  from tuple_lookup_absolute[OF this assms(1,2)] show ?thesis by simp
qed

lemma compare_table:
  assumes "A \<in> M" "i < n" "j < n"
  shows "operation_table (Compare b) M A n (ord_of_nat i) (ord_of_nat j) =
    tabulate A n (\<lambda>xs. if b then xs!i = xs!j else xs!i \<in> elts (xs!j))"
proof (unfold operation_table_def, rule tabulate_cong)
  fix xs assume "xs \<in> tuples (elts A) n"
  then have len: "length xs = n" and dom: "list.set xs \<subseteq> M"
    using transitive[OF assms(1)] unfolding tuples_def by auto
  have "xs!i \<in> M" "xs!j \<in> M" using assms dom len by (auto intro: nth_mem)
  then show "(accepts_row (Compare b) M A \<omega> (ord_of_nat i) (ord_of_nat j) \<circ> tuple_code) xs =
    (if b then xs!i = xs!j else xs!i \<in> elts (xs!j))"
    by (simp only: comp_apply accepts_row.simps row_lookup[OF dom, unfolded len, OF assms(2)]
        row_lookup[OF dom, unfolded len, OF assms(3)] cong: bex_cong) blast
qed

lemma invert_table: "operation_table Invert M A n u v = tabulate A n (\<lambda>xs. \<not> row xs u)"
  by (simp add: operation_table_def comp_def)

lemma drop_table: "A \<in> M \<Longrightarrow> operation_table Drop M A n u v = project_table A n u"
  unfolding operation_table_def project_table_def by (rule tabulate_cong) (auto dest: transitive)

lemma meet_table:
  assumes "elts u \<subseteq> elts (tuple_power A n)"
  shows "operation_table Meet M A n u v = u \<sqinter> v"
  using assms down[OF Int_lower1, of u "elts v"] by (intro V_equalityI) (auto simp: operation_table_elts inf_V_def)

lemma substitute_table:
  assumes "A \<in> M" "u \<in> M" "list.set js \<subseteq> {..<n}"
  shows "operation_table Substitute M A n u (tuple_code (map ord_of_nat js)) = reindex_table A n js u"
proof (unfold operation_table_def reindex_table_def, rule tabulate_cong)
  fix xs assume "xs \<in> tuples (elts A) n"
  then have bound: "list.set js \<subseteq> {..<length xs}" and dom: "list.set xs \<subseteq> M"
    using assms transitive unfolding tuples_def by auto
  let ?x = "tuple_code xs" and ?v = "tuple_code (map ord_of_nat js)"
  have ends: "?x \<in> M" "?v \<in> M" by (intro tuple_code_closed, use dom in auto)+
  have "formula_test reindex_fm M [?x,?v,y,\<omega>] \<longleftrightarrow> y = tuple_code (map ((!) xs) js)" if "y \<in> M" for y
  proof -
    let ?e = "prefix_env [?x,?v,y,\<omega>] (\<lambda>_. ?x)"
    have "range ?e \<subseteq> M" by (intro range_prefix_env) (use ends that omega_closed in auto)
    from tuple_reindex_absolute(2)[OF this dom bound] show ?thesis by simp
  qed
  then show "(accepts_row Substitute M A \<omega> u ?v \<circ> tuple_code) xs = row (map ((!) xs) js) u"
    using transitive[OF assms(2)] by (simp cong: bex_cong) blast
qed

end

end
