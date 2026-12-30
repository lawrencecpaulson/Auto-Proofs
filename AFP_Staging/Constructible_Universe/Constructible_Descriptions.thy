section \<open>Every constructible set has a description from ordinals\<close>

theory Constructible_Descriptions
  imports Constructible_Programs
begin

lemma literal_nat: "(succ ^^ m) (ord_of_nat n) = ord_of_nat (m+n)"
  by (induction m) simp_all

locale description_alphabet =
  fixes S :: "V set"
  assumes naturals: "range ord_of_nat \<subseteq> S"
begin

lemma digit_nat [simp]: "ord_of_nat n \<in> S" using naturals by blast

lemma digit_zero [simp]: "0 \<in> S" using digit_nat[of 0] by simp

lemma digit_succ_zero [simp]: "succ 0 \<in> S" using digit_nat[of 1] by simp

definition described where
  "described x \<longleftrightarrow> x \<in> L_class \<and> (\<exists>ds. list.set ds \<subseteq> S \<and>
    (\<forall>s \<in> L_class. fold constructible.next_stack ds s = \<langle>x,s\<rangle>))"

lemma described_in_L: "described x \<Longrightarrow> x \<in> L_class"
  unfolding described_def by blast

lemma describe_stack:
  assumes "\<forall>x \<in> list.set xs. described x"
  obtains ds where "list.set ds \<subseteq> S" "\<And>s. s \<in> L_class \<Longrightarrow> fold constructible.next_stack ds s=stack xs s"
proof -
  have "\<exists>ds. list.set ds \<subseteq> S \<and> (\<forall>s \<in> L_class. fold constructible.next_stack ds s=stack xs s)"
    using assms
  proof (induction xs)
    case Nil show ?case by (intro exI[of _ "[]"]) simp
  next
    case (Cons x xs)
    from Cons
    obtain ds where ds: "list.set ds \<subseteq> S" "\<forall>s \<in> L_class. fold constructible.next_stack ds s=stack xs s" by auto
    from Cons.prems
    obtain es where es: "list.set es \<subseteq> S" "\<forall>s \<in> L_class. fold constructible.next_stack es s=\<langle>x,s\<rangle>"
      unfolding described_def by auto
    have "list.set xs \<subseteq> L_class" using Cons.prems described_in_L by auto
    with constructible.stack_closed ds es show ?case by (intro exI[of _ "ds@es"]) auto
  qed
  with that show thesis by blast
qed

lemma describe_action:
  assumes args: "\<forall>x \<in> list.set xs. described x" and "x \<in> L_class" "d \<in> S"
    and act: "\<And>s. s \<in> L_class \<Longrightarrow> action h L_class d (stack xs s) \<langle>x,s\<rangle>"
  shows "described x"
proof -
  obtain ds where ds: "list.set ds \<subseteq> S" "\<And>s. s \<in> L_class \<Longrightarrow> fold constructible.next_stack ds s=stack xs s"
    by (rule describe_stack[OF args]) blast
  have "constructible.next_stack d (stack xs s) = \<langle>x,s\<rangle>" if "s \<in> L_class" for s
    by (rule constructible.next_stack_eq[OF act[OF that] constructible.pair_closed[OF assms(2) that]])
  with ds assms(2,3) show ?thesis unfolding described_def by (intro conjI exI[of _ "ds@[d]"]) auto
qed

lemma described_ord: "\<lbrakk>Ord a; (succ ^^ 9) a \<in> S\<rbrakk> \<Longrightarrow> described a"
  by (rule describe_action[where xs="[]" and h=Push and d="(succ ^^ 9) a"])
     (auto intro: ordinals_constructible)

lemma described_nat [simp]: "described (ord_of_nat k)"
  by (intro described_ord Ord_ord_of_nat) (simp only: literal_nat digit_nat)

lemma described_zero [simp]: "described 0" using described_nat[of 0] by simp

lemma described_pair: "\<lbrakk>described a; described b\<rbrakk> \<Longrightarrow> described \<langle>a,b\<rangle>"
  by (rule describe_action[where xs="[b,a]" and h=Make_Pair and d="ord_of_nat (opcode Make_Pair)"])
     (auto simp: constructible.pair_closed[OF described_in_L described_in_L, simplified] described_in_L[simplified])

lemma described_tuple: "(\<forall>x \<in> list.set xs. described x) \<Longrightarrow> described (tuple_code xs)"
  by (induction xs) (auto intro!: described_pair)

lemma described_level: "\<lbrakk>Ord a; described a\<rbrakk> \<Longrightarrow> described (Llevel a)"
  by (rule describe_action[where xs="[a]" and h=Level and d="ord_of_nat (opcode Level)"])
     (auto simp: constructible.Llevel_absolute[simplified] constructible.Llevel_closed[simplified] ordinals_constructible)

lemma described_table:
  assumes "described A" "described u" "described v"
  shows "described (operation_table h L_class A n u v)"
proof -
  from assms have dom: "A \<in> L_class" "u \<in> L_class" "v \<in> L_class" by (auto dest: described_in_L)
  from transitive_ZF.operation_table_closed[OF constructible.transitive_ZF_axioms dom]
  have cl: "operation_table h L_class A n u v \<in> L_class" .
  show ?thesis
    by (rule describe_action[where xs="[v,u,ord_of_nat n,A]" and h="Table h" and d="ord_of_nat (opcode (Table h))"])
       (use cl assms dom constructible.omega_closed transitive_ZF.tabulates_operation_iff[OF constructible.transitive_ZF_axioms dom(1) cl dom(2,3)] in \<open>auto intro: ordinals_constructible\<close>)
qed

lemma described_section: "\<lbrakk>described A; described R; described b\<rbrakk> \<Longrightarrow> described (section_of A R b)"
  by (rule describe_action[where xs="[b,R,A]" and h=Section and d="ord_of_nat (opcode Section)"])
     (auto simp: described_in_L[simplified] constructible.section_of_closed[simplified] constructible.section_value_iff[simplified])

lemma described_compare:
  assumes "described A" "i < n" "j < n"
  shows "described (tabulate A n (\<lambda>xs. if b then xs!i = xs!j else xs!i \<in> elts (xs!j)))"
  using described_table[OF assms(1) described_nat[of i] described_nat[of j], where h="Compare b" and n=n]
  by (simp only: transitive_ZF.compare_table[OF constructible.transitive_ZF_axioms described_in_L[OF assms(1)] assms(2,3)])

lemma described_relation_table:
  assumes "described A" "well_scoped n t"
  shows "described (relation_table A n t)"
  using assms(2)
proof (induction t arbitrary: n)
  case (Diagonal i j)
  with described_compare[OF assms(1), of i n j True] show ?case by (simp add: table_equations)
next
  case (Membership i j)
  with described_compare[OF assms(1), of i n j False] show ?case by (simp add: table_equations)
next
  case (Intersection t u)
  then have t: "well_scoped n t" and desc: "described (relation_table A n t)" "described (relation_table A n u)"
    by auto
  have "elts (relation_table A n t) \<subseteq> elts (tuple_power A n)"
    by (rule stage_rows_bound[OF relation_table_in_stage[OF t]])
  from transitive_ZF.meet_table[OF constructible.transitive_ZF_axioms this]
       described_table[OF assms(1) desc, where h=Meet and n=n]
  show ?case by (simp add: table_equations)
next
  case (Complement t)
  then show ?case using described_table[OF assms(1) _ described_zero, where h=Invert and n=n]
    by (simp add: table_equations transitive_ZF.invert_table[OF constructible.transitive_ZF_axioms])
next
  case (Project t)
  then have "described (relation_table A (Suc n) t)" by auto
  from described_table[OF assms(1) this described_zero, where h=Drop and n=n]
  show ?case
    by (simp add: table_equations transitive_ZF.drop_table[OF constructible.transitive_ZF_axioms described_in_L[OF assms(1)]])
next
  case (Reindex js t)
  then have js: "list.set js \<subseteq> {..<n}" and t: "described (relation_table A (length js) t)" by auto
  have ix: "described (tuple_code (map ord_of_nat js))" by (intro described_tuple) auto
  from described_table[OF assms(1) t ix, where h=Substitute and n=n] show ?case
    by (simp add: table_equations js transitive_ZF.substitute_table[OF constructible.transitive_ZF_axioms described_in_L[OF assms(1)] described_in_L[OF t] js])
qed

theorem described_level_member:
  assumes "Ord a" "x \<in> elts (Llevel a)" "\<And>b. b \<in> elts a \<Longrightarrow> (succ ^^ 9) b \<in> S"
  shows "described x"
  using assms
proof (induction a arbitrary: x rule: eps_induct)
  case (step a)
  then obtain b where "b \<in> elts a" and "x \<in> elts (Def (Llevel b))" unfolding mem_Llevel by blast
  then have "Ord b" using step.prems(1) Ord_in_Ord by blast
  from \<open>x \<in> elts (Def (Llevel b))\<close>
  obtain bs t where bs: "list.set bs \<subseteq> elts (Llevel b)" and "well_scoped (Suc (length bs)) t"
    and x: "x=table_section (Llevel b) (relation_table (Llevel b) (Suc (length bs)) t) bs" unfolding Def_iff_table_section by blast
  have sub: "(succ ^^ 9) c \<in> S" if "c \<in> elts b" for c by (rule step.prems(3)[OF Ord_trans[OF that \<open>b \<in> elts a\<close> step.prems(1)]])
  have lev: "described (Llevel b)" by (intro described_level described_ord step.prems(3) \<open>Ord b\<close> \<open>b \<in> elts a\<close>)
  from bs step.IH[OF \<open>b \<in> elts a\<close> \<open>Ord b\<close> _ sub]
  have params: "described (tuple_code bs)" by (intro described_tuple) blast
  from described_section[OF lev described_relation_table[OF lev \<open>well_scoped _ t\<close>] params]
  show ?case by (simp add: x table_section_def section_of_def)
qed

end

subsection \<open>Descriptions from ordinals\<close>

text \<open>An expression for a set pushes it above any initial stack. This
  stronger induction hypothesis lets us concatenate the expressions for the
  arguments of an operation before appending its instruction.\<close>

definition described where
  "described x \<longleftrightarrow> x \<in> L_class \<and> (\<exists>ds. list.set ds \<subseteq> ON \<and>
    (\<forall>s \<in> L_class. fold constructible.next_stack ds s = \<langle>x,s\<rangle>))"

interpretation ordinal_programs: description_alphabet ON
  rewrites "description_alphabet.described ON = described"
proof -
  show "description_alphabet ON" by unfold_locales auto
  then interpret d: description_alphabet ON .
  show "description_alphabet.described ON = described"
    by (rule HOL.ext) (simp only: d.described_def described_def)
qed

lemmas described_in_L = ordinal_programs.described_in_L
lemmas describe_stack = ordinal_programs.describe_stack
lemmas describe_action = ordinal_programs.describe_action
lemmas described_nat [simp] = ordinal_programs.described_nat
lemmas described_zero [simp] = ordinal_programs.described_zero
lemmas described_pair = ordinal_programs.described_pair
lemmas described_tuple = ordinal_programs.described_tuple
lemmas described_table = ordinal_programs.described_table
lemmas described_section = ordinal_programs.described_section
lemmas described_compare = ordinal_programs.described_compare
lemmas described_relation_table = ordinal_programs.described_relation_table

lemma Ord_successors: "Ord a \<Longrightarrow> Ord ((succ ^^ n) a)"
  by (induction n) auto

lemma described_ord: "Ord a \<Longrightarrow> described a"
  by (rule ordinal_programs.described_ord) (auto intro: Ord_successors)

lemma described_level: "Ord a \<Longrightarrow> described (Llevel a)"
  by (intro ordinal_programs.described_level described_ord)

theorem constructible_described:
  assumes "constructible x"
  shows "described x"
proof -
  obtain a where a: "Ord a" "x \<in> elts (Llevel a)" using assms unfolding constructible_def by blast
  show ?thesis by (rule ordinal_programs.described_level_member[OF a]) (auto intro: Ord_successors Ord_in_Ord[OF a(1)])
qed

theorem constructible_has_program:
  assumes "x \<in> L_class"
  obtains ds where "list.set ds \<subseteq> ON" "program_value L_class (tuple_code ds) x"
proof -
  from assms constructible_described
  obtain ds where "list.set ds \<subseteq> ON" and eval: "fold constructible.next_stack ds 0 = \<langle>x,0\<rangle>"
    unfolding described_def using constructible.zero_closed by blast
  then have "list.set ds \<subseteq> L_class" using ordinals_constructible by blast
  with assms eval have "program_value L_class (tuple_code ds) x"
    by (subst constructible.program_value_iff) (auto intro!: constructible.tuple_code_closed[simplified])
  with that \<open>list.set ds \<subseteq> ON\<close> show thesis by blast
qed

end
