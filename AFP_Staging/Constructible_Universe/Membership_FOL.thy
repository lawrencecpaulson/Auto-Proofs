section \<open>Membership formulas in AFP first-order logic\<close>

theory Membership_FOL
  imports Large_Cardinals.Membership_Logic "FOL_Compactness.FOL_Semantics"
begin

text \<open>The three predicate symbols denote equality, membership and the domain
  of quantification. Guarding quantifiers allows the domain to be empty.\<close>

primrec fol_of :: "membership_formula \<Rightarrow> form" where
  "fol_of (Equal x y) = Atom 0 [Var x, Var y]"
| "fol_of (Member x y) = Atom 1 [Var x, Var y]"
| "fol_of (Neg p) = FOL_Syntax.Not (fol_of p)"
| "fol_of (Conj p q) = FOL_Syntax.And (fol_of p) (fol_of q)"
| "fol_of (Membership_Logic.Exists x p) =
     FOL_Syntax.Exists x (FOL_Syntax.And (Atom 2 [Var x]) (fol_of p))"

definition membership_structure :: "'a set \<Rightarrow> ('a \<times> 'a) set \<Rightarrow> 'a intrp" where
  "membership_structure D r = Abs_intrp (UNIV, undefined,
    \<lambda>n. if n = 0 then {[a,a] |a. True}
        else if n = 1 then {[a,b] |a b. (a,b) \<in> r}
        else if n = 2 then {[a] |a. a \<in> D} else {})"

theorem holds_fol_of:
  "holds (membership_structure D r) e (fol_of p) \<longleftrightarrow> Membership_Logic.satisfies D r e p"
  by (induction p arbitrary: e) (auto simp: membership_structure_def struct_def)

definition free_variables :: "membership_formula \<Rightarrow> nat set" where
  "free_variables p = FV (fol_of p)"

lemma free_variables_simps [simp]:
  "free_variables (Equal x y) = {x,y}"
  "free_variables (Member x y) = {x,y}"
  "free_variables (Neg p) = free_variables p"
  "free_variables (Conj p q) = free_variables p \<union> free_variables q"
  "free_variables (Membership_Logic.Exists x p) = free_variables p - {x}"
  by (auto simp: free_variables_def)

lemma finite_free_variables [simp]: "finite (free_variables p)"
  by (simp add: free_variables_def finite_FV)

lemma satisfies_cong:
  assumes "\<And>i. i \<in> free_variables p \<Longrightarrow> e i = f i"
  shows "Membership_Logic.satisfies D r e p \<longleftrightarrow> Membership_Logic.satisfies D r f p"
  unfolding holds_fol_of[symmetric]
  by (rule holds_indep_\<beta>_if) (use assms in \<open>simp add: free_variables_def\<close>)

lemma holds_renamed_fol_of:
  "holds (membership_structure D r) e (formsubst (fol_of p) (Var \<circ> f)) \<longleftrightarrow>
   Membership_Logic.satisfies D r (e \<circ> f) p"
  by (simp add: swap_subst_eval holds_fol_of comp_def)

lemma satisfies_Tarski_Vaught:
  assumes sub: "X \<subseteq> D" and witnesses: "\<And>e i p. range e \<subseteq> X \<Longrightarrow> (\<exists>y\<in>D. set_satisfies D (e(i:=y)) p)
        \<Longrightarrow> \<exists>y\<in>X. set_satisfies D (e(i:=y)) p"
    and env: "range e \<subseteq> X"
  shows "set_satisfies X e p = set_satisfies D e p"
  using env
proof (induction p arbitrary: e)
  case (Exists i p)
  have "set_satisfies X (e(i:=y)) p = set_satisfies D (e(i:=y)) p" if "y\<in>X" for y
    by (rule Exists.IH) (use that Exists.prems in \<open>auto simp: image_subset_iff\<close>)
  then show ?case using witnesses[OF Exists.prems, of i p] sub
    by (simp only: Membership_Logic.satisfies.simps cong: bex_cong) blast
qed simp_all

end
