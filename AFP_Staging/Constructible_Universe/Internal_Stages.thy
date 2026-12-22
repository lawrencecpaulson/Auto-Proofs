section \<open>Replacement for the finite stages\<close>

theory Internal_Stages
  imports Table_Sections
begin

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
begin

lemma replace_omega:
  assumes "range e \<subseteq> M" "i \<noteq> j"
    and graph: "\<And>k. computes_in M p e i j (ord_of_nat k) (f k)"
  shows "ZFC_in_HOL.set (range f) \<in> M"
proof -
  let ?g = "f \<circ> inv ord_of_nat"
  have "computes_in M p e i j x (?g x)" if "x \<in> elts \<omega>" for x
    using that graph by (auto simp: elts_\<omega> inj_ord_of_nat)
  then have "ZFC_in_HOL.set (?g ` elts \<omega>) \<in> M"
    by (rule replace[OF omega_closed assms(1,2)])
  moreover have "?g ` elts \<omega> = range f"
    by (auto simp: \<omega>_def image_image inj_ord_of_nat)
  ultimately show ?thesis by simp
qed

end

interpretation universe: transitive_ZF UNIV
proof
  show "\<exists>P \<in> UNIV. elts P = {X \<in> UNIV. X \<le> A}" for A
    by (intro bexI[of _ "VPow A"]) auto
qed simp_all

theorem (in transitive_ZF) Def_closed_from_stage_graph:
  assumes "A \<in> M" "range e \<subseteq> M" "i \<noteq> j"
    and graph: "\<And>k. computes_in M p e i j (ord_of_nat k) (stage_tables A k)"
  shows "Def A \<in> M"
proof -
  have "ZFC_in_HOL.set (range (stage_tables A)) \<in> M"
    by (rule replace_omega[OF assms(2,3) graph])
  then have "definable_tables A \<in> M"
    using union_closed[of "ZFC_in_HOL.set (range (stage_tables A))"]
    by (simp add: definable_tables_def)
  with \<open>A \<in> M\<close> internal_powerset show ?thesis using Def_closed_from_tables by blast
qed

end
