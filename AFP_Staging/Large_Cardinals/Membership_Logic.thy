section \<open>The first-order language of set theory\<close>

theory Membership_Logic
  imports ZFC_in_HOL.ZFC_Cardinals "HOL-Library.Countable"
begin

text \<open>Variables are numbered. An existential quantifier binds the given variable
  by updating its assignment. The domain argument lets the same semantics
  interpret quantifiers over the universe and over the quotient.\<close>

datatype membership_formula =
    Equal nat nat | Member nat nat
  | Neg membership_formula | Conj membership_formula membership_formula
  | Exists nat membership_formula

primrec formula_number :: "membership_formula \<Rightarrow> nat" where
  "formula_number (Equal x y) = prod_encode (0, prod_encode (x,y))"
| "formula_number (Member x y) = prod_encode (1, prod_encode (x,y))"
| "formula_number (Neg p) = prod_encode (2, formula_number p)"
| "formula_number (Conj p q) = prod_encode (3, prod_encode (formula_number p, formula_number q))"
| "formula_number (Exists x p) = prod_encode (4, prod_encode (x, formula_number p))"

lemma formula_number_inject [simp]: "formula_number p = formula_number q \<longleftrightarrow> p = q"
  by (induction p arbitrary: q) (case_tac q, simp_all)+

instance membership_formula :: countable
  by (rule countable_classI[of formula_number]) simp

abbreviation fm_bex where "fm_bex x y p \<equiv> Membership_Logic.Exists x (Conj (Member x y) p)"
abbreviation fm_ball where "fm_ball x y p \<equiv> Neg (fm_bex x y (Neg p))"

primrec satisfies ::
  "'a set \<Rightarrow> ('a \<times> 'a) set \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> membership_formula \<Rightarrow> bool" where
    "satisfies D r e (Equal x y) = (e x = e y)"
  | "satisfies D r e (Member x y) = ((e x, e y) \<in> r)"
  | "satisfies D r e (Neg p) = (\<not> satisfies D r e p)"
  | "satisfies D r e (Conj p q) = (satisfies D r e p \<and> satisfies D r e q)"
  | "satisfies D r e (Exists x p) = (\<exists>a\<in>D. satisfies D r (e(x := a)) p)"

abbreviation universe_membership :: "(V \<times> V) set" where
  "universe_membership \<equiv> {(x,y). x \<in> elts y}"

abbreviation set_satisfies where
  "set_satisfies M \<equiv> satisfies M universe_membership"

subsection \<open>Relativisation and bounded absoluteness\<close>

text \<open>Reserve variable zero for the domain and shift all original variables
  up by one, so quantification cannot capture the domain parameter.\<close>

primrec relativize :: "membership_formula \<Rightarrow> membership_formula" where
  "relativize (Equal x y) = Equal (Suc x) (Suc y)"
| "relativize (Member x y) = Member (Suc x) (Suc y)"
| "relativize (Neg p) = Neg (relativize p)"
| "relativize (Conj p q) = Conj (relativize p) (relativize q)"
| "relativize (Exists x p) =
     Exists (Suc x) (Conj (Member (Suc x) 0) (relativize p))"

lemma relativize_correct:
  "satisfies M r e (relativize p) \<longleftrightarrow>
   satisfies {x\<in>M. (x,e 0) \<in> r} r (\<lambda>n. e (Suc n)) p"
  by (induction p arbitrary: e) (auto simp: fun_upd_def)

theorem relativize_to_set:
  assumes "A \<in> M" "\<And>x. x \<in> M \<Longrightarrow> elts x \<subseteq> M"
  shows "set_satisfies M (case_nat A e) (relativize p)
     \<longleftrightarrow> set_satisfies (elts A) e p"
proof -
  have "{x\<in>M. x \<in> elts A} = elts A" using assms by blast
  then show ?thesis by (simp add: relativize_correct)
qed

inductive bounded :: "membership_formula \<Rightarrow> bool" where
  eq: "bounded (Equal x y)"
| mem: "bounded (Member x y)"
| neg: "bounded p \<Longrightarrow> bounded (Neg p)"
| conj: "bounded p \<Longrightarrow> bounded q \<Longrightarrow> bounded (Conj p q)"
| bex: "x \<noteq> y \<Longrightarrow> bounded p \<Longrightarrow> bounded (Exists x (Conj (Member x y) p))"

theorem bounded_absolute:
  assumes "bounded p" "range e \<subseteq> M" and trans: "\<And>x. x \<in> M \<Longrightarrow> elts x \<subseteq> M"
  shows "set_satisfies M e p \<longleftrightarrow> set_satisfies UNIV e p"
  using assms(1,2)
proof (induction arbitrary: e rule: bounded.induct)
  case (bex x y p)
  have domain: "elts (e y) \<subseteq> M" using bex.prems trans by blast
  have agree: "set_satisfies M (e(x := a)) p \<longleftrightarrow>
               set_satisfies UNIV (e(x := a)) p"
    if "a \<in> elts (e y)" for a
    by (rule bex.IH) (use domain bex.prems that in \<open>auto simp: image_subset_iff\<close>)
  show ?case by (simp add: bex.hyps(1) fun_upd_def)
                (use agree[unfolded fun_upd_def] domain in blast)
qed simp_all

definition transset_formula where
  "transset_formula i j k = fm_ball j i (fm_ball k j (Member k i))"

definition ordinal_formula where
  "ordinal_formula = Conj (transset_formula 0 1 2) (fm_ball 1 0 (transset_formula 1 2 3))"

lemma ordinal_formula_absolute:
  assumes "range e \<subseteq> M" "\<And>x. x \<in> M \<Longrightarrow> elts x \<subseteq> M"
  shows "set_satisfies M e ordinal_formula \<longleftrightarrow> Ord (e 0)"
proof -
  have "bounded ordinal_formula" unfolding ordinal_formula_def transset_formula_def
    by (intro bounded.intros) simp_all
  from bounded_absolute[OF this assms] show ?thesis
    by (simp add: ordinal_formula_def transset_formula_def Ord_def Transset_def less_eq_V_def) blast
qed

subsection \<open>Transitive models of set theory\<close>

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
