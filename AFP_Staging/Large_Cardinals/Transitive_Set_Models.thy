section \<open>Transitive models of set theory\<close>
theory Transitive_Set_Models
  imports Membership_Logic ZFC_in_HOL.ZFC_Cardinals
begin

locale transitive_separation =
  fixes M :: "V set"
  assumes transitive: "A \<in> M \<Longrightarrow> elts A \<subseteq> M"
    and separation: "\<lbrakk>A \<in> M; range e \<subseteq> M\<rbrakk> \<Longrightarrow>
      ZFC_in_HOL.set {x \<in> elts A. set_satisfies M (e(v := x)) p} \<in> M"

locale transitive_pairing = transitive_separation +
  assumes zero_closed: "0 \<in> M"
    and pair_closed: "x \<in> M \<Longrightarrow> y \<in> M \<Longrightarrow> \<langle>x,y\<rangle> \<in> M"

text \<open>The output of a first-order graph belongs to the model and is
  characterised there by the formula. The valuation supplies its parameters.\<close>

definition computes_in where
  "computes_in M p e i j x y \<longleftrightarrow>
     y \<in> M \<and> (\<forall>z \<in> M. set_satisfies M (e(i := x, j := z)) p
                         \<longleftrightarrow> z = y)"

text \<open>Extensionality and Foundation are inherited by a transitive class.
  Ordered pairing and transitivity give unordered pairs by the Kuratowski
  definition. The powerset axiom collects the subsets which belong to the
  class. Both schemata range over first-order formulas with parameters.\<close>

locale transitive_ZF = transitive_pairing +
  assumes omega_closed: "\<omega> \<in> M"
    and union_closed: "A \<in> M \<Longrightarrow> Sup (elts A) \<in> M"
    and internal_powerset: "A \<in> M \<Longrightarrow> \<exists>P \<in> M. elts P = {X \<in> M. X \<le> A}"
    and replace: "\<lbrakk>A \<in> M; range e \<subseteq> M; i \<noteq> j;
          \<And>x. x \<in> elts A \<Longrightarrow> computes_in M p e i j x (f x)\<rbrakk>
         \<Longrightarrow> ZFC_in_HOL.set (f ` elts A) \<in> M"

text \<open>Choice requires the graph of the choice function to be a set of the model.\<close>
locale transitive_ZFC = transitive_ZF +
  assumes choice_function: "\<lbrakk>A \<in> M; \<And>x. x \<in> elts A \<Longrightarrow> elts x \<noteq> {}\<rbrakk> \<Longrightarrow>
    \<exists>f. (\<forall>x\<in>elts A. f x \<in> elts x) \<and> ZFC_in_HOL.set ((\<lambda>x. \<langle>x, f x\<rangle>) ` elts A) \<in> M"

end
