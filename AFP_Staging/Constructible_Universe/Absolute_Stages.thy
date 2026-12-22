section \<open>Absoluteness of the finite table stages\<close>

theory Absolute_Stages
  imports Model_Formulas
begin

subsection \<open>The operations generating a stage of tables\<close>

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

subsection \<open>The successor stage\<close>

definition stage_output where
  "stage_output M A w S z \<longleftrightarrow> (\<exists>N\<in>M. N \<in> elts w \<and> (\<exists>R\<in>M. z = \<langle>N,R\<rangle> \<and>
      (\<exists>h. \<exists>u\<in>M. \<exists>v\<in>M. operands h M S N w u v \<and> tabulates_operation h M A N w u v R)))"

lemma fo_operation_ex:
  assumes "\<And>h. first_order (P h)"
  shows "first_order (\<lambda>M e. \<exists>h::table_operation. P h M e)"
proof -
  have "(\<exists>h. Q h) \<longleftrightarrow> Q (Compare True) \<or> Q (Compare False) \<or> Q Meet \<or> Q Invert \<or> Q Drop \<or> Q Substitute" for Q
    by (metis table_operation.exhaust bool.exhaust)
  then show ?thesis by (simp only:) (intro fo_disj assms)
qed

lemma fo_stage_output [first_order_intros]:
  "first_order (\<lambda>M e. stage_output M (e a) (e w) (e s) (e z))"
  unfolding stage_output_def by (synthesize_formula, rule fo_operation_ex, synthesize_formula)

definition stage_successor_fm where
  "stage_successor_fm = formula_for (\<lambda>M e. \<forall>z\<in>M. z \<in> elts (e 2) \<longleftrightarrow>
      stage_output M (e 3) (e 4) (e 1) z)"

lemma stage_rows_bound:
  "(n,R) \<in> table_stage A k \<Longrightarrow> elts R \<subseteq> elts (tuple_power A n)"
  using table_stage_sound by (fastforce simp: relation_table_def tabulate_def small_tuples)

lemma elts_coded_stage:
  "elts (coded_stage A k) = tagged_table ` table_stage A k"
  by (simp add: coded_stage_def small_table_stage)

context transitive_ZF
begin

lemma pair_components:
  "\<langle>x,y\<rangle> \<in> M \<Longrightarrow> x \<in> M \<and> y \<in> M"
proof -
  assume "\<langle>x,y\<rangle> \<in> M"
  then have "ZFC_in_HOL.set {x,y} \<in> M" using transitive[of "\<langle>x,y\<rangle>"] by (simp add: vpair_def')
  from transitive[OF this] show ?thesis by simp
qed

lemma stage_member_closed:
  assumes "coded_stage A k \<in> M" "(n,R) \<in> table_stage A k"
  shows "R \<in> M"
  using transitive[OF assms(1)] mem_coded_stage[of n R A k] assms(2) pair_components by blast

lemma index_tuples:
  assumes "v \<in> M"
  shows "tuple_over M (ord_of_nat n) (ord_of_nat l) v \<longleftrightarrow>
    (\<exists>js. length js=l \<and> list.set js \<subseteq> {..<n} \<and> v = tuple_code (map ord_of_nat js))"
proof -
  have decode: "\<exists>js. length js=l \<and> list.set js \<subseteq> {..<n} \<and> xs = map ord_of_nat js"
    if "xs \<in> tuples (elts (ord_of_nat n)) l" for xs
  proof -
    let ?js = "map (inv ord_of_nat) xs"
    have "list.set xs \<subseteq> ord_of_nat ` {..<n}" "length xs=l"
      using that unfolding tuples_def elts_ord_of_nat by auto
    moreover have "map ord_of_nat ?js = xs"
      using \<open>list.set xs \<subseteq> ord_of_nat ` {..<n}\<close> by (intro nth_equalityI) (auto simp: inj_ord_of_nat dest!: subsetD[OF _ nth_mem])
    ultimately show ?thesis by (intro exI[of _ ?js]) (auto simp: inj_ord_of_nat)
  qed
  show ?thesis unfolding tuple_over_iff[OF nat_closed assms] elts_tuple_power
    using decode by (auto simp: tuples_def elts_ord_of_nat intro!: imageI)
qed

lemma table_step_operations:
  assumes "A \<in> M" "coded_stage A k \<in> M"
  shows "table_step A (table_stage A k) n R \<longleftrightarrow> (\<exists>h. \<exists>u\<in>M. \<exists>v\<in>M.
      operands h M (coded_stage A k) (ord_of_nat n) \<omega> u v \<and> R = operation_table h M A n u v)"
    (is "_ \<longleftrightarrow> ?operations")
proof
  note closed = stage_member_closed[OF assms(2)]
  assume "table_step A (table_stage A k) n R"
  then show ?operations
  proof cases
    case (diagonal i j)
    then show ?thesis by (intro exI[of _ "Compare True"] bexI[of _ "ord_of_nat i"] bexI[of _ "ord_of_nat j"])
      (simp_all add: compare_table assms)
  next
    case (member i j)
    then show ?thesis by (intro exI[of _ "Compare False"] bexI[of _ "ord_of_nat i"] bexI[of _ "ord_of_nat j"])
      (simp_all add: compare_table assms)
  next
    case (meet u v)
    then show ?thesis by (intro exI[of _ Meet] bexI[of _ u] bexI[of _ v])
      (simp_all add: meet_table stage_rows_bound mem_coded_stage closed)
  next
    case (compl u)
    then show ?thesis by (intro exI[of _ Invert] bexI[of _ u] bexI[of _ u])
      (simp_all add: invert_table mem_coded_stage closed)
  next
    case (project u)
    then show ?thesis by (intro exI[of _ Drop] bexI[of _ u] bexI[of _ u])
      (simp_all add: drop_table assms mem_coded_stage closed flip: ord_of_nat.simps)
  next
    case (reindex js u)
    let ?v = "tuple_code (map ord_of_nat js)"
    have "?v \<in> M" by (intro tuple_code_closed) auto
    with reindex show ?thesis by (intro exI[of _ Substitute] bexI[of _ u] bexI[of _ ?v])
      (auto simp: substitute_table assms closed intro!: bexI[of _ "ord_of_nat (length js)"]
            simp add: mem_coded_stage index_tuples)
  qed
next
  assume ?operations
  then obtain h u v where "u \<in> M" "v \<in> M"
    and op: "operands h M (coded_stage A k) (ord_of_nat n) \<omega> u v"
    and R: "R = operation_table h M A n u v" by blast
  show "table_step A (table_stage A k) n R"
  proof (cases h)
    case (Compare b)
    with op obtain i j where "u = ord_of_nat i" "v = ord_of_nat j" "i<n" "j<n" by (auto simp: mem_ord_of_nat_iff)
    with Compare R show ?thesis by (cases b) (auto simp: compare_table assms intro: table_step.diagonal table_step.member)
  next
    case Meet
    with op R show ?thesis by (auto simp: mem_coded_stage meet_table stage_rows_bound intro: table_step.meet)
  next
    case Invert
    with op R show ?thesis by (auto simp: mem_coded_stage invert_table intro: table_step.compl)
  next
    case Drop
    with op R show ?thesis by (auto simp: drop_table assms mem_coded_stage simp flip: ord_of_nat.simps intro: table_step.project)
  next
    case Substitute
    with op obtain l where "(l,u) \<in> table_stage A k" and "tuple_over M (ord_of_nat n) (ord_of_nat l) v"
      by (auto simp: elts_\<omega> mem_coded_stage)
    then obtain js where "(length js,u) \<in> table_stage A k" "list.set js \<subseteq> {..<n}" "v=tuple_code (map ord_of_nat js)"
      using index_tuples[OF \<open>v \<in> M\<close>, of n l] by metis
    with Substitute R show ?thesis by (auto simp: substitute_table assms \<open>u \<in> M\<close> intro: table_step.reindex)
  qed
qed

lemma stage_output_absolute:
  assumes "A \<in> M" "coded_stage A k \<in> M"
  shows "stage_output M A \<omega> (coded_stage A k) z \<longleftrightarrow> z \<in> elts (coded_stage A (Suc k))"
proof -
  have step: "table_step A (table_stage A k) n R \<longleftrightarrow>
    R \<in> M \<and> (\<exists>h. \<exists>u\<in>M. \<exists>v\<in>M. operands h M (coded_stage A k) (ord_of_nat n) \<omega> u v \<and>
      tabulates_operation h M A (ord_of_nat n) \<omega> u v R)" for n R
    unfolding table_step_operations[OF assms]
    using tabulates_operation_iff[OF assms(1)] operation_table_closed[OF assms(1)] by metis
  show ?thesis unfolding stage_output_def elts_coded_stage
    using step nat_closed by (auto simp: elts_\<omega> image_iff) blast+
qed

definition tuple_space where "tuple_space A = Sup (range (tuple_power A))"

lemma tuple_space_closed: "A \<in> M \<Longrightarrow> tuple_space A \<in> M"
proof -
  assume "A \<in> M"
  have "computes_in M power_fm (\<lambda>_. A) 1 2 (ord_of_nat n) (tuple_power A n)" for n
  proof -
    have "set_satisfies M ((\<lambda>_. A)(1:=ord_of_nat n,2:=z)) power_fm = (z=tuple_power A n)" if "z \<in> M" for z
      by (subst tuple_power_absolute[where n=n]) (use that \<open>A \<in> M\<close> in \<open>auto simp: image_subset_iff\<close>)
    with power_closed[OF \<open>A \<in> M\<close>] show ?thesis unfolding computes_in_def by blast
  qed
  then have "ZFC_in_HOL.set (range (tuple_power A)) \<in> M"
    by (rule replace_omega[rotated 2]) (use \<open>A \<in> M\<close> in auto)
  from union_closed[OF this] show ?thesis by (simp add: tuple_space_def)
qed

lemma coded_successor_closed:
  assumes "A \<in> M" "coded_stage A k \<in> M"
  shows "coded_stage A (Suc k) \<in> M"
proof -
  obtain B where "B \<in> M" and B: "elts B = {R\<in>M. R \<le> tuple_space A}"
    using internal_powerset[OF tuple_space_closed[OF assms(1)]] by blast
  let ?D = "vtimes \<omega> B"
  let ?e = "prefix_env [A,\<omega>,coded_stage A k] (\<lambda>_. A)"
  have env: "range ?e \<subseteq> M" by (intro range_prefix_env) (use assms omega_closed in auto)
  have bound: "z \<in> elts ?D" if "stage_output M A \<omega> (coded_stage A k) z" for z
  proof -
    from that obtain N R where "N \<in> elts \<omega>" "R \<in> M" and z: "z=\<langle>N,R\<rangle>" unfolding stage_output_def by blast
    moreover obtain n where "N = ord_of_nat n" using \<open>N \<in> elts \<omega>\<close> unfolding elts_\<omega> by blast
    with z that stage_output_absolute[OF assms, of z] have "(n,R) \<in> table_stage A (Suc k)" by (simp add: mem_coded_stage)
    then have "R \<le> tuple_space A" using stage_rows_bound[of n R A "Suc k"]
      unfolding tuple_space_def less_eq_V_def by auto
    ultimately show ?thesis by (auto simp: elts_VSigma B)
  qed
  have "ZFC_in_HOL.set {z\<in>elts ?D. stage_output M A \<omega> (coded_stage A k) z} \<in> M"
    using separate_formula[OF fo_stage_output[where a=0 and w=1 and s=2 and z=3]
      product_closed[OF omega_closed \<open>B \<in> M\<close>] env, where v=3] by simp
  moreover have "{z\<in>elts ?D. stage_output M A \<omega> (coded_stage A k) z} = elts (coded_stage A (Suc k))"
    using stage_output_absolute[OF assms] bound by blast
  ultimately show ?thesis by simp
qed

lemma stage_successor_absolute:
  assumes "A \<in> M" "coded_stage A k \<in> M" "range e \<subseteq> M" "e 1 = coded_stage A k" "e 3 = A" "e 4 = \<omega>"
  shows "set_satisfies M e stage_successor_fm \<longleftrightarrow> e 2 = coded_stage A (Suc k)"
proof -
  have fo: "first_order (\<lambda>M e. \<forall>z\<in>M. z \<in> elts (e 2) \<longleftrightarrow> stage_output M (e 3) (e 4) (e 1) z)"
    by synthesize_formula
  have "e 2 \<in> M" using assms by blast
  show ?thesis unfolding stage_successor_fm_def formula_for[OF fo assms(3)] assms(4-6)
    stage_output_absolute[OF assms(1,2)] by (rule model_extensionality[OF \<open>e 2 \<in> M\<close> coded_successor_closed[OF assms(1,2)]])
qed

end

end
