section \<open>Finite descriptions from ordinals\<close>

theory Constructible_Programs
  imports Absolute_Llevel
begin

lemma fo_successors: "first_order (\<lambda>M e. e y = (succ ^^ n) (e x))"
proof (induction n arbitrary: x y)
  case 0 then show ?case by (simp add: fo_equal)
next
  case (Suc n)
  note Suc.IH[first_order_intros]
  have "first_order (\<lambda>M e. \<exists>z\<in>M. z=(succ ^^ n) (e x) \<and> e y=succ z)" by synthesize_formula
  then show ?case
  proof (rule fo_cong)
    fix M and e :: "nat \<Rightarrow> V" assume "transitive_ZF M" "range e \<subseteq> M"
    interpret transitive_ZF M by fact
    have "(succ ^^ k) (e x) \<in> M" for k
      by (induction k) (use \<open>range e \<subseteq> M\<close> succ_closed in auto)
    then show "(\<exists>z\<in>M. z=(succ ^^ n) (e x) \<and> e y=succ z) = (e y=(succ ^^ Suc n) (e x))" by auto
  qed
qed

lemma fo_numeral [first_order_intros]: "first_order (\<lambda>M e. e i = ord_of_nat n)"
proof -
  note fo_successors[first_order_intros]
  have "first_order (\<lambda>M e. \<exists>z\<in>M. z=0 \<and> e i=(succ ^^ n) z)" by synthesize_formula
  moreover have "(succ ^^ n) 0 = ord_of_nat n" by (induction n) auto
  moreover have "0 \<in> M" if "transitive_ZF M" for M
  proof -
    interpret transitive_ZF M by fact
    show ?thesis by (rule zero_closed)
  qed
  ultimately show ?thesis by (elim fo_cong) simp
qed

primrec stack :: "V list \<Rightarrow> V \<Rightarrow> V" where
  "stack [] t = t"
| "stack (x#xs) t = \<langle>x,stack xs t\<rangle>"

lemma (in transitive_ZF) stack_closed: "list.set xs \<subseteq> M \<Longrightarrow> t \<in> M \<Longrightarrow> stack xs t \<in> M"
  by (induction xs) (auto intro: pair_closed)

lemma fo_stack: "first_order (\<lambda>M e. e s = stack (map e js) (e t))"
proof (induction js arbitrary: s t rule: length_induct)
  case (1 js)
  show ?case
  proof (cases js)
    case Nil then show ?thesis by (simp add: fo_equal)
  next
    case (Cons j ks)
    show ?thesis unfolding Cons
    proof (rule fo_cong[where P="\<lambda>M e. \<exists>z\<in>M. z=stack (map e ks) (e t) \<and> e s=\<langle>e j,z\<rangle>"])
      have P: "first_order (\<lambda>M e. e 0 = stack (map e (map Suc ks)) (e (Suc t)))"
        using 1[rule_format, of "map Suc ks" 0 "Suc t"] by (simp add: Cons)
      show "first_order (\<lambda>M e. \<exists>z\<in>M. z=stack (map e ks) (e t) \<and> e s=\<langle>e j,z\<rangle>)"
        by (rule fo_exists) (simp only: comp_apply flip: map_map, intro fo_conj P fo_pair)
      fix M and e :: "nat \<Rightarrow> V" assume "transitive_ZF M" "range e \<subseteq> M"
      interpret transitive_ZF M by fact
      have "stack (map e ks) (e t) \<in> M" using \<open>range e \<subseteq> M\<close> by (intro stack_closed) auto
      then show "(\<exists>z\<in>M. z=stack (map e ks) (e t) \<and> e s=\<langle>e j,z\<rangle>) =
          (e s=stack (map e (j#ks)) (e t))" by auto
    qed
  qed
qed

definition section_value where
  "section_value M A R b X \<longleftrightarrow> (\<forall>z\<in>M. z \<in> elts X \<longleftrightarrow> z \<in> elts A \<and> \<langle>z,b\<rangle> \<in> elts R)"

lemma fo_section_value [first_order_intros]:
  "first_order (\<lambda>M e. section_value M (e a) (e r) (e b) (e x))"
  unfolding section_value_def by synthesize_formula

definition section_of where
  "section_of A R b = ZFC_in_HOL.set {z\<in>elts A. \<langle>z,b\<rangle> \<in> elts R}"

lemma (in transitive_ZF) section_value_iff:
  assumes "A \<in> M" "X \<in> M"
  shows "section_value M A R b X \<longleftrightarrow> X=section_of A R b"
proof -
  have "elts (section_of A R b) \<subseteq> M" using assms(1) transitive unfolding section_of_def by auto
  from extensionality_on[OF transitive[OF assms(2)] this] show ?thesis
    by (simp add: section_value_def section_of_def)
qed

lemma (in transitive_ZF) section_of_closed:
  assumes "A \<in> M" "R \<in> M" "b \<in> M"
  shows "section_of A R b \<in> M"
proof -
  have env: "range (prefix_env [b,R] (\<lambda>_. A)) \<subseteq> M" by (intro range_prefix_env) (use assms in auto)
  from separate_formula[OF fo_row[of 2 0 1] assms(1) env, where v=2]
  show ?thesis by (simp add: section_of_def)
qed

text \<open>A description is a finite list of ordinals, read from left to right.
  The first nine natural numbers denote operations on a stack. Nine
  applications of successor encode an arbitrary ordinal as a literal,
  disjoint from the operation numbers even at limit ordinals.\<close>

datatype instruction = Push | Make_Pair | Level | Section | Table table_operation

fun opcode :: "instruction \<Rightarrow> nat" where
  "opcode Make_Pair = 0" | "opcode Level = 1" | "opcode Section = 2"
| "opcode (Table (Compare b)) = (if b then 3 else 4)"
| "opcode (Table Meet) = 5" | "opcode (Table Invert) = 6"
| "opcode (Table Drop) = 7" | "opcode (Table Substitute) = 8"
| "opcode Push = 9"

fun action where
  "action Push M d s t = (\<exists>a\<in>M. Ord a \<and> d=(succ ^^ 9) a \<and> t=\<langle>a,s\<rangle>)"
| "action Make_Pair M d s t = (d = ord_of_nat (opcode Make_Pair) \<and> (\<exists>a\<in>M. \<exists>b\<in>M. \<exists>r\<in>M. s=stack [b,a] r \<and>
     (\<exists>x\<in>M. x=\<langle>a,b\<rangle> \<and> t=\<langle>x,r\<rangle>)))"
| "action Level M d s t = (d = ord_of_nat (opcode Level) \<and> (\<exists>a\<in>M. Ord a \<and> (\<exists>r\<in>M. s=\<langle>a,r\<rangle> \<and>
     (\<exists>x\<in>M. level_graph M a x \<and> t=\<langle>x,r\<rangle>))))"
| "action Section M d s t = (d = ord_of_nat (opcode Section) \<and> (\<exists>A\<in>M. \<exists>R\<in>M. \<exists>b\<in>M. \<exists>r\<in>M. s=stack [b,R,A] r \<and>
     (\<exists>x\<in>M. section_value M A R b x \<and> t=\<langle>x,r\<rangle>)))"
| "action (Table h) M d s t = (d = ord_of_nat (opcode (Table h)) \<and> (\<exists>A\<in>M. \<exists>N\<in>M. \<exists>u\<in>M. \<exists>v\<in>M. \<exists>r\<in>M.
     s=stack [v,u,N,A] r \<and> (\<exists>w\<in>M. w=\<omega> \<and> N \<in> elts w \<and> (\<exists>x\<in>M. tabulates_operation h M A N w u v x \<and> t=\<langle>x,r\<rangle>))))"

lemma fo_action [first_order_intros]: "first_order (\<lambda>M e. action h M (e d) (e s) (e t))"
proof -
  have [first_order_intros]: "first_order (\<lambda>M e. e s = stack [e i,e j] (e r))" for s i j r
    using fo_stack[of s "[i,j]" r] by simp
  have [first_order_intros]: "first_order (\<lambda>M e. e s = stack [e i,e j,e k] (e r))" for s i j k r
    using fo_stack[of s "[i,j,k]" r] by simp
  have [first_order_intros]: "first_order (\<lambda>M e. e s = stack [e i,e j,e k,e l] (e r))" for s i j k l r
    using fo_stack[of s "[i,j,k,l]" r] by simp
  note fo_successors[first_order_intros]
  show ?thesis by (cases h) (simp only: action.simps, synthesize_formula)+
qed

definition instruction_step where "instruction_step M d s t \<longleftrightarrow> (\<exists>h. action h M d s t)"

lemma fo_instruction_step [first_order_intros]:
  "first_order (\<lambda>M e. instruction_step M (e d) (e s) (e t))"
proof -
  have "(\<exists>h. P h) \<longleftrightarrow> P Push \<or> P Make_Pair \<or> P Level \<or> P Section \<or> (\<exists>h. P (Table h))" for P
    by (metis instruction.exhaust)
  then show ?thesis
    unfolding instruction_step_def by (simp only:) (intro fo_disj fo_action fo_operation_ex)
qed

lemma literal_inject: "(succ ^^ n) a = (succ ^^ n) b \<longleftrightarrow> a=b"
  by (induction n) simp_all

lemma literal_distinct: "k < n \<Longrightarrow> (succ ^^ n) a \<noteq> ord_of_nat k"
proof (induction n arbitrary: k)
  case (Suc n) then show ?case by (cases k) auto
qed simp

lemma instruction_cases:
  obtains "h=Push" | "h=Make_Pair" | "h=Level" | "h=Section" | "h=Table (Compare True)" | "h=Table (Compare False)"
    | "h=Table Meet" | "h=Table Invert" | "h=Table Drop" | "h=Table Substitute"
  by (cases h; simp; metis table_operation.exhaust)

lemma opcode_inject: "opcode g = opcode h \<Longrightarrow> g=h"
  by (cases rule: instruction_cases[of g]; cases rule: instruction_cases[of h]; simp)

lemma action_tag:
  "action h M d s t \<Longrightarrow> if h=Push then \<exists>a. d=(succ ^^ 9) a else d = ord_of_nat (opcode h) \<and> opcode h<9"
  by (cases rule: instruction_cases[of h]) auto

lemma same_action: "action g M d s x \<Longrightarrow> action h M d s y \<Longrightarrow> g=h"
  using action_tag[of g M d s x] action_tag[of h M d s y] literal_distinct[of _ 9]
  by (cases "g=Push"; cases "h=Push"; auto intro: opcode_inject; metis)

context transitive_ZF
begin

lemma action_deterministic:
  assumes "action h M d s t" "action h M d s t'"
  shows "t=t'"
proof (cases h)
  case Push with assms show ?thesis by (auto simp: literal_inject)
next
  case (Table op)
  have "x=y" if "N \<in> elts \<omega>" "A \<in> M" "u \<in> M" "v \<in> M" "x \<in> M" "y \<in> M"
      "tabulates_operation op M A N \<omega> u v x" "tabulates_operation op M A N \<omega> u v y" for A N u v x y
    using that model_extensionality[OF that(5,6)] unfolding tabulates_operation_def by blast
  with assms Table show ?thesis by auto
qed (use assms in \<open>auto simp: section_value_iff Llevel_absolute cong: bex_cong\<close>)

text \<open>Assign zero on an undefined instruction so that every finite list
  has a unique evaluation. The descriptions used to build constructible
  sets invoke only the specified operations on their domains.\<close>

definition next_stack where
  "next_stack d s = witness_or_zero {t\<in>M. instruction_step M d s t}"

lemma next_stack_closed: "next_stack d s \<in> M"
  unfolding next_stack_def by (rule witness_or_zero_closed) (auto intro: zero_closed)

lemma next_stack_step:
  assumes "\<exists>t\<in>M. instruction_step M d s t"
  shows "instruction_step M d s (next_stack d s)"
proof -
  have "{t\<in>M. instruction_step M d s t} \<noteq> {}" using assms by blast
  from witness_or_zero_mem[OF this] show ?thesis unfolding next_stack_def by simp
qed

lemma next_stack_default:
  assumes "\<not> (\<exists>t\<in>M. instruction_step M d s t)"
  shows "next_stack d s = 0"
proof -
  have "{t\<in>M. instruction_step M d s t} = {}" using assms by blast
  then show ?thesis by (simp only: next_stack_def witness_or_zero_empty)
qed

lemma next_stack_eq:
  assumes "action h M d s t" "t \<in> M"
  shows "next_stack d s=t"
proof -
  have "\<exists>t\<in>M. instruction_step M d s t" using assms unfolding instruction_step_def by blast
  from next_stack_step[OF this] obtain g where "action g M d s (next_stack d s)"
    unfolding instruction_step_def by blast
  with assms same_action action_deterministic show ?thesis by metis
qed

lemma next_stack_graph:
  assumes "t \<in> M"
  shows "t=next_stack d s \<longleftrightarrow> instruction_step M d s t \<or> ((\<not> (\<exists>y\<in>M. instruction_step M d s y)) \<and> t=0)"
proof (cases "\<exists>y\<in>M. instruction_step M d s y")
  case True
  then obtain y h where "y \<in> M" "action h M d s y" unfolding instruction_step_def by blast
  with True next_stack_eq assms show ?thesis unfolding instruction_step_def by metis
qed (simp add: next_stack_default assms)

end

definition program_step_fm where
  "program_step_fm = formula_for (\<lambda>M e. \<exists>d\<in>M. formula_test lookup_fm M [e 3,e 0,d] \<and>
     (instruction_step M d (e 1) (e 2) \<or> ((\<not> (\<exists>y\<in>M. instruction_step M d (e 1) y)) \<and> e 2=0)))"

definition program_value where
  "program_value M C x \<longleftrightarrow> (\<exists>w\<in>M. w=\<omega> \<and> (\<exists>N\<in>M. formula_test length_fm M [C,N,w] \<and>
    (\<exists>s\<in>M. s=0 \<and> (\<exists>t\<in>M. t=\<langle>x,s\<rangle> \<and> formula_test (iteration_fm program_step_fm) M [N,s,t,C]))))"

lemma fo_program_value [first_order_intros]: "first_order (\<lambda>M e. program_value M (e c) (e x))"
  unfolding program_value_def by synthesize_formula

context transitive_ZF
begin

lemma program_execution:
  assumes dom: "list.set ds \<subseteq> M" and "s \<in> M" "t \<in> M"
  shows "formula_test (iteration_fm program_step_fm) M [ord_of_nat (length ds),s,t,tuple_code ds] \<longleftrightarrow>
    t=fold next_stack ds s"
proof -
  let ?C = "tuple_code ds"
  let ?e = "prefix_env [ord_of_nat (length ds),s,t,?C] (\<lambda>_. ord_of_nat (length ds))"
  let ?f = "\<lambda>i. fold next_stack (take i ds) s"
  have env: "range ?e \<subseteq> M" by (intro range_prefix_env) (use assms tuple_code_closed in auto)
  have step: "computes_step M program_step_fm (\<lambda>h. ?e (3+h)) (ord_of_nat i) (?f i) (?f (Suc i))"
    if i: "i<length ds" and inside: "?f i \<in> M" for i
  proof -
    have d: "ds!i \<in> M" using dom i nth_mem by blast
    have eq: "?f (Suc i) = next_stack (ds!i) (?f i)" by (simp add: take_Suc_conv_app_nth i)
    have "set_satisfies M (prefix_env [ord_of_nat i,?f i,y] (\<lambda>h. ?e (3+h))) program_step_fm \<longleftrightarrow> y=?f (Suc i)"
      if "y \<in> M" for y
    proof -
      let ?g = "prefix_env [ord_of_nat i,?f i,y] (\<lambda>h. ?e (3+h))"
      have tail: "range (\<lambda>h. ?e (3+h)) \<subseteq> M" using env by blast
      have "range ?g \<subseteq> M" by (intro range_prefix_env[OF _ tail]) (use inside that in auto)
      moreover have "first_order (\<lambda>M e. \<exists>d\<in>M. formula_test lookup_fm M [e 3,e 0,d] \<and>
          (instruction_step M d (e 1) (e 2) \<or> ((\<not> (\<exists>y\<in>M. instruction_step M d (e 1) y)) \<and> e 2=0)))" by synthesize_formula
      ultimately have "set_satisfies M ?g program_step_fm \<longleftrightarrow> (\<exists>d\<in>M. formula_test lookup_fm M [?C,ord_of_nat i,d] \<and>
          (instruction_step M d (?f i) y \<or> ((\<not> (\<exists>z\<in>M. instruction_step M d (?f i) z)) \<and> y=0)))"
        unfolding program_step_fm_def by (subst formula_for) simp_all
      also have "\<dots> \<longleftrightarrow> y=?f (Suc i)"
        using row_lookup[OF dom i] next_stack_graph[OF that, of _ "?f i"] d eq by metis
      finally show ?thesis .
    qed
    then show ?thesis by (intro conjI ballI) (simp_all only: eq next_stack_closed)
  qed
  from iteration_absolute(2)[where f="?f" and n="length ds", OF env _ step] assms
  show ?thesis by (simp add: id_def)
qed

lemma program_value_iff:
  assumes "C \<in> M" "x \<in> M"
  shows "program_value M C x \<longleftrightarrow> (\<exists>ds. list.set ds \<subseteq> M \<and> C=tuple_code ds \<and> fold next_stack ds 0=\<langle>x,0\<rangle>)"
proof -
  have len: "formula_test length_fm M [C,N,\<omega>] \<longleftrightarrow>
      (\<exists>ds. list.set ds \<subseteq> M \<and> C=tuple_code ds \<and> N = ord_of_nat (length ds))" if "N \<in> M" for N
  proof -
    let ?e = "prefix_env [C,N,\<omega>] (\<lambda>_. C)"
    have "range ?e \<subseteq> M" by (intro range_prefix_env) (use assms that omega_closed in auto)
    from tuple_length_absolute[OF this] show ?thesis by simp
  qed
  have "\<langle>x,0\<rangle> \<in> M" using assms zero_closed by (intro pair_closed)
  then have runs: "program_value M C x \<longleftrightarrow> (\<exists>N\<in>M. formula_test length_fm M [C,N,\<omega>] \<and>
      formula_test (iteration_fm program_step_fm) M [N,0,\<langle>x,0\<rangle>,C])"
    unfolding program_value_def by (simp add: zero_closed omega_closed)
  show ?thesis
  proof
    assume "program_value M C x"
    with runs len obtain ds where "list.set ds \<subseteq> M" "C=tuple_code ds"
      and "formula_test (iteration_fm program_step_fm) M [ord_of_nat (length ds),0,\<langle>x,0\<rangle>,C]" by blast
    with program_execution[OF \<open>list.set ds \<subseteq> M\<close> zero_closed \<open>\<langle>x,0\<rangle> \<in> M\<close>]
    show "\<exists>ds. list.set ds \<subseteq> M \<and> C=tuple_code ds \<and> fold next_stack ds 0=\<langle>x,0\<rangle>" by auto
  next
    assume "\<exists>ds. list.set ds \<subseteq> M \<and> C=tuple_code ds \<and> fold next_stack ds 0=\<langle>x,0\<rangle>"
    then obtain ds where ds: "list.set ds \<subseteq> M" "C=tuple_code ds" "fold next_stack ds 0=\<langle>x,0\<rangle>" by blast
    show "program_value M C x" unfolding runs
      by (intro bexI[of _ "ord_of_nat (length ds)"])
         (use ds len[OF nat_closed, of "length ds"] program_execution[OF ds(1) zero_closed \<open>\<langle>x,0\<rangle> \<in> M\<close>] in auto)
  qed
qed

end

end
