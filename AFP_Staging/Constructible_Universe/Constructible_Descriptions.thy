section \<open>Every constructible set has a description from ordinals\<close>

theory Constructible_Descriptions
  imports Bounded_Descriptions
begin

text \<open>An expression for a set pushes it above any initial stack. This
  stronger induction hypothesis lets us concatenate the expressions for the
  arguments of an operation before appending its instruction.\<close>

definition described where
  "described x \<longleftrightarrow> x\<in>L_class \<and> (\<exists>ds. list.set ds \<subseteq> ON \<and>
    (\<forall>s\<in>L_class. fold constructible.next_stack ds s = \<langle>x,s\<rangle>))"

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
  obtain a where a: "Ord a" "x\<in>elts (Llevel a)" using assms unfolding constructible_def by blast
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
