# Constructibility in HOL and Scott’s theorem

The target is a theorem of Isabelle/HOL over the AFP release entry
`ZFC_in_HOL`, with the existing meaning of measurability. Use Isabelle2026
and `~/isabelle/afp/release`. Choice holds in HOL and in the ambient set
universe V. All large-cardinal conclusions are conditional on the stated
large-cardinal hypothesis.

    measurable_cardinal κ ⟹ ¬ V_equals_L

Use HOL as the metalanguage. A construction given by a finite expression
can have a recursive evaluator returning a set of type V. A formula has a
separate evaluator returning a HOL truth value. The latter already exists
for arbitrary domains, including the whole type V. Use it to specify what
the construction evaluator must compute. The first application is Gödel’s
definable powerset with parameters. [Existing syntax and semantics](Measurable_Ultrapower.thy)

Truth for the whole universe lives in HOL. Internally, a model of ZF needs
first-order descriptions of the particular set operations it performs. The
construction below lets it collect definable subsets using operations on
relations, without asking it for a truth predicate for its own universe.

## Checked results

Scott’s theorem and both formulations in section 7 are proved. For this
theorem, the closure argument is specific to measurable ultrapowers.
Countable completeness fixes the formula and its finite number of
parameters on a set of measure one. Łoś’s theorem transfers the parameter
values and the resulting subsets, giving commutation with Def. Induction
then gives commutation with the constructible hierarchy. The first-order
definition of measurability uses ω, which the embedding fixes.
[Ultrapower of L](../Constructible_Universe/Constructible_Ultrapower.thy) · [Scott’s theorem](../Constructible_Universe/Scott.thy)

The collapse, the normal measure, and the stationarity of the strongly
inaccessible cardinals below a measurable cardinal are also proved.
The Mahloness proof uses diagonal intersection to obtain closure points,
then uses normality and completeness to rule out short cofinal sequences
on a set of measure one. [Collapse](Ultrapower_Collapse.thy) · [Normality](Normal_Measure.thy) · [Mahloness](Measurable_Mahlo.thy)

## General absoluteness

The shared membership language and its AFP translation are implemented.
The new entry defines `Def :: V ⇒ V`. Its external characterisations use
both first-order formulas and the unary sections of tables generated in
finitely many steps. `Def_iff_coded_stage` uses a set of type V for each
stage and preserves the arity of empty relations. [AFP translation](../Constructible_Universe/Membership_FOL.thy) · [Def](../Constructible_Universe/Definable_Powerset.thy) · [Finite stages](../Constructible_Universe/Definability_Stages.thy)

For A ∈ M, transitivity and formula-indexed Separation suffice for
`elts (Def A) ⊆ M`. With the family of tables as a parameter, one fixed
first-order formula tests whether a subset of A is a section.
`Def_closed_from_tables` applies this formula to M’s internal powerset of A.
A nonempty section supplies a row from which the arity and a valid parameter
tuple can be recovered. The empty section is handled separately.
[Separation and collection of sections](../Constructible_Universe/Table_Sections.thy)

### Absoluteness of Def and the levels

The term calculus handles rudimentary set constructions by structural induction. The formula calculus combines first-order graphs, including finite iteration, coded powers, tuple lookup and substitution. A single successor formula performs all six operations on the tagged tables. Replacement on ω collects the stages, and the first-order section formula computes Def without a table-family parameter. [Term calculus](../Constructible_Universe/Rudimentary_Functions.thy) · [Successor](../Constructible_Universe/Absolute_Stages.thy) · [Absolute Def](../Constructible_Universe/Absolute_Def.thy)

In every transitive ZF model, each ordinal in the model has its correct constructible level. A single first-order formula recognises that level. In particular, every such model containing all ordinals contains L. Reflection proves that L satisfies both full first-order schemata of ZF. Evaluating the relative constructibility formula in L gives the closed sentence V = L. [Hierarchy absoluteness](../Constructible_Universe/Absolute_Llevel.thy) · [Reflection](../Constructible_Universe/Constructible_Reflection.thy) · [ZF in L](../Constructible_Universe/Constructible_Model.thy)

A finite sequence of ordinals describes each constructible set by computing levels, applying relation-table operations and taking sections. The least description in order of ordinal bound, length and then lexicographic order gives a parameter-free, set-like global well-order. Its restrictions and the resulting choice functions belong to L. The theorem `L_is_inner_model` combines internal ZFC, ordinal coverage and the closed sentence V = L. [Descriptions](../Constructible_Universe/Constructible_Descriptions.thy) · [Well-order](../Constructible_Universe/Constructible_Wellorder.thy) · [Choice](../Constructible_Universe/Constructible_Choice.thy)

The numbered sections below retain the original plan. [Handoff](MEMORY.md)

## 1. Share the language and state the model assumptions

Factor the membership formulas and their satisfaction relation into a theory
shared by Łoś’s theorem and constructibility. Bring in the checked prototype
for relativisation to a set and bounded-formula absoluteness. Keep the
equality, membership and variable conventions already used by the ultrapower.

Use the release AFP’s `FOL_Compactness.FOL_Semantics` for free variables
and substitution. Its formulas, like the existing ultrapower formulas,
bind numbered variables by updating the valuation. Its interpretations
require a nonempty carrier, whereas the first constructible level is empty.
Translate a membership formula into the AFP language using binary predicate
symbols for equality and membership and a unary predicate for the domain D.
Interpret these symbols on the whole HOL type and translate ∃x. p as
∃x. D(x) ∧ translate(p). The first test is a satisfaction equivalence for **every**
D, relation, assignment and formula, including D empty. With this bridge,
use `finite_FV`, `holds_indep_β_if` and `swap_subst_eval` for finite
parameter support and capture-avoiding substitution. Verify that the
translation preserves the free variables. Rebuild the existing Łoś theorem
after extracting the language. [AFP syntax](https://www.isa-afp.org/browser_info/current/AFP/FOL_Compactness/FOL_Syntax.html) · [AFP semantics](https://www.isa-afp.org/browser_info/current/AFP/FOL_Compactness/FOL_Semantics.html)

Represent a class by a HOL predicate on V. Say that a transitive class M
satisfies ZF by interpreting first-order axioms and formula-indexed
Separation and Replacement in M. Prove that the ambient universe satisfies
these instances from the library axioms. Each appeal to a schema inside M
must supply a first-order formula with parameters. Closure under arbitrary
external HOL predicates would give M subsets it need not contain.
The assumption M ⊨ ZF leaves open whether M satisfies AC. For the
particular class obtained by collapsing the ultrapower, AC transfers
from V by elementarity.

## 2. Evaluate set constructions and prove their absoluteness

Start with the small language needed for definability over a fixed set A.
An expression of arity n denotes a set of n-tuples from A. Use tagged finite
sequences in V and require each constructor to respect arity. Give a
recursive HOL definition of its value in V. The primitives are the equality
and membership relations on coordinates. The operations are coordinate
substitution (including weakening and permutation), intersection, complement
relative to Aⁿ, and existential projection. For a relation R of arity n+1
the projection is {s ∈ Aⁿ | ∃a ∈ A. s extended by a belongs to R}.

Give the primitive set operations first-order graph specifications. Prove
existence in a transitive model of ZF and agreement with ambient evaluation
on arguments in the model. Define a translation from expressions to graph
formulas by introducing variables for intermediate values. The induction
invariant for an expression t is that its graph in M has a unique output
and that output is eval(A,t) computed in HOL. This gives both closure and
agreement for compositions. One reusable rule is that a Σ₁ graph provably
total and single-valued in ZF defines an absolute function. A witness in M
also works in V by bounded absoluteness, and uniqueness in V identifies
the value. Relative complement and projection are useful first tests.

Translate a membership formula with a finite context into an expression
and prove agreement with the existing satisfaction relation. Conversely,
give each well-formed expression a defining formula. Test variable
shadowing, unused coordinates, sentences of arity zero and A empty. In
particular, A⁰ contains the empty tuple even when A is empty.

## 3. Prove absoluteness of the definable powerset

Define Def(A) externally by the usual first-order formulas with finite tuples
of parameters from A. Show that its members are exactly the unary sections of
the relations above, obtained by fixing the parameter coordinates.

Construct all the formula truth tables by starting with the atomic tables,
adjoining the results of the formation rules at each natural number stage,
and taking the union. Store each relation together with its arity, so empty
relations of different arities remain distinguishable. Use finite tuples of
indices to specify coordinate substitutions. Give the resulting construction
one first-order specification. Show by induction that the stages computed in M and V
agree. A transitive model of ZF has the same finite tuples from A and natural
numbers, and internal Replacement collects the stages and the parameter
sections. In the ambient HOL development, exhibit smallness for each family
converted to V by the library’s set constructor.

The milestone for A ∈ M is the pair of conclusions **Def(A) ∈ M** and
**Defᴹ(A) = Def(A)**. Here Defᴹ denotes the output of the graph specification
interpreted in M. This tests whether the method saves the hand-written
relativisations. Agreement for each fixed external formula alone leaves
the existence of the collection inside M open.

Check Def(∅) = {∅}, that parameters give every singleton from A, and
that the proposed graph has a unique output in M. The AFP entry
`Transitive_Models` gives precise comparison statements in Isabelle/ZF,
including `M_DPow.DPow'_closed` and `M_DPow.DPow'_abs`. Use them to
check the hypotheses and conclusions of the HOL proofs. [Transitive Models, definable powerset](https://www.isa-afp.org/browser_info/current/AFP/Transitive_Models/DPow_absolute.html)

## 4. Construct L and give V = L its first-order meaning

Use transfinite recursion in V to define the empty initial level, the
successor level Def(Lα), and union at limits. Prove transitivity,
monotonicity and coverage of the ordinals. Define constructibility by
membership in some ordinal level and V_equals_L by universal quantification
over V.

    V_equals_L ⟷ (∀x. ∃α. Ord α ∧ x ∈ elts (Llevel α))

Use `ZFC_in_HOL.transrec` as in the library construction of `Vfrom`.
Check the zero, successor and limit equations against the external Def
before introducing the internal recursion formula. Prove the sharper
ordinal statement Lα ∩ Ord = α by defining the subset of ordinals over
each transitive level. This gives a concrete check on ordinal coverage
and the indexing of successor levels.

Use a first-order graph for an initial segment of the level recursion. For
the definable successor operation, establish inside M the existence and
uniqueness of the ordinal recursion up to each α in M. This is a separate
use of Replacement. For the ultrapower target, a first-order recursion
instance already proved in V can also be transferred by elementarity.
Induction and the result about Def identify the internal values with the ambient
ones. At limits this supplies the sequence to which M applies Union. Obtain
Lα ∈ M and Lαᴹ = Lα. Consequently every transitive class model of ZF
containing all ordinals contains L. Package the graph into a first-order
sentence for V = L and prove that its ambient satisfaction agrees with
V_equals_L. The Isabelle/ZF results Lset_closed and Lset_abs give comparison
statements. [Isabelle/ZF constructibility](https://isabelle.in.tum.de/library/ZF/ZF-Constructible/DPow_absolute.html)

A further constructibility milestone is L ⊨ ZFC + V = L. Prove reflection
to a sufficiently large level for each finite collection of subformulas,
and use it to establish the Separation and Replacement instances in L.
Construct the canonical well-order of L from codes for definitions and
parameter tuples, and show that it supplies well-orderings inside L.
Once L satisfies ZF, apply level absoluteness with M = L to obtain
V = L internally. Scott’s argument can already proceed from the containment
theorem above.

## 5. Collapse the measurable ultrapower and identify its critical point

This part can proceed independently of the construction of L. The existing
entry supplies well-foundedness, Łoś’s theorem and elementarity of the
diagonal map. For a measure on κ, take the quotient carrier to be the range
of the equivalence-class map. Extensionality on this carrier follows by
transfer of the first-order axiom of Extensionality. [Existing ultrapower](Measurable_Ultrapower.thy)

Prove that the predecessors of each class [f] form a small family. On the
indices in κ a predecessor has a representative taking values in the union
of all f(i), with a fixed default for exceptional indices. Give it the same
default outside κ. The restricted graphs are bounded by one powerset of a
Cartesian product in V. This allows well-founded recursion to send each
class to the set of the images of its predecessors. Prove that the collapse
is an isomorphism onto a transitive class M. Composing it with the diagonal
map gives an elementary j from V into M, so M satisfies each ZF axiom and
scheme instance from step 1.

On ordinals j is increasing, so j(α) ≥ α. Transitivity and j(α+1) ∈ M give
α ∈ M for every ordinal α. Use κ-completeness and the existing large-fibre
lemma to show by induction that j fixes the ordinals below κ. The class of
the identity on κ, after collapse, lies below j(κ) and above every j(β) for
β < κ, because every ordinal tail has measure one. Thus j(κ) > κ. This
argument applies to the entry’s nonprincipal κ-complete measure without a
normality hypothesis. [Measure lemmas](Measurable_Tree_Property.thy)

## 6. Prove Scott’s theorem

Give a first-order formula for “κ is measurable” and prove agreement in V
with measurable_cardinal. The existing witness has HOL type V set set. Code
it as a set of subsets of κ, bounded by the iterated powerset of κ, and
relate the locale’s small-family intersection condition to intersections
of sequences indexed by ordinals below κ. This task can start in step 1.
Combine the formula with ordinal minimality to express “least measurable”.

Assume V = L and take the least measurable κ. Apply step 5 to a measure on
this κ. Step 4 gives L ⊆ M, hence M = V. Elementarity says that j(κ) is the
least measurable in M. Uniqueness in the common universe yields j(κ) = κ,
contradicting step 5.

## 7. Consequences of measurability

Record the two immediate formulations of Scott’s theorem. A measurable
cardinal entails the existence of a set belonging to no constructible
level, and V = L entails that no cardinal is measurable.

The independent target `measurable_cardinal κ ⟹ mahlo_cardinal κ` now has
a direct proof with normal measures. The following was the proposed
embedding argument. From the embedding
of step 5, derive the normal measure

    {X ⊆ κ | κ ∈ j(X)}.

Here X and j(X) are sets of type V. Convert between coded subsets of κ and
the HOL sets used by `cardinal_measure`. For a function f regressive on a
set in the derived measure, j(f)(κ) is an ordinal below κ and hence is
fixed by j. Its fibre belongs to the measure, giving normality. For a club
C, j(C) is closed in M and contains every element of C below κ. Thus κ
is a limit point of j(C), so κ ∈ j(C) and C belongs to the derived measure.
Show that M regards κ as strongly inaccessible.
For regularity, an internal short cofinal map would also be cofinal in V.
For the strong limit property, use choice in M and the inclusion of its
powersets into the ambient powersets to exclude an internal injection
from κ into the powerset of any smaller ordinal. Apply elementarity to
the set of strongly inaccessibles below κ to put it in the derived
measure. It meets every club, as required. The existing
`mahlo_inaccessibles_unbounded` then yields unboundedly many strongly
inaccessible cardinals below κ. Strong inaccessibility of κ itself, the
tree property and the partition relation for pairs already have proofs.
[Large-cardinal definitions](Large_Cardinals.thy) · [Existing consequences](README.md)

## 8. Zero sharp from a measurable cardinal

The constructibility entry proves the embedding and indiscernibility
consequences of measurability. An optional sequel would establish the equivalence

    0♯ exists ⟷ there is a nontrivial elementary j : L → L.

Here j is a HOL function on V, with its action on constructible sets
specified by the theorem. Nontriviality requires a moved constructible
set. The real on the left needs its own specification.

1. Establish the elementary-embedding criterion for zero sharp as a
   milestone. First prove that a measurable κ yields an elementary
   self-embedding of (L, ∈) with critical point κ. Express elementarity
   for every membership formula and every valuation in L, and witness
   nontriviality on L itself. Later prove the equivalence between the
   existence of such a nontrivial embedding and the existence of the
   independently specified real 0♯.
2. Use diagonal intersection for a normal measure to find a measure-one
   homogeneous set for a colouring of increasing tuples of any finite
   length. Use countable completeness for a simultaneous family of such
   colourings, allowing the length to depend on the colouring.
3. Apply this to truth of the countably many membership formulas. Obtain
   ordinal indiscernibles for L and code their common finite-tuple theory
   as a subset of ω.
4. Identify the canonical real. Develop definable Skolem functions for L,
   the required indiscernibility and remarkability properties of the
   resulting hulls, and well-foundedness under stretching. Prove the
   characterisation in step 1 in both directions for this real.

### Checked and remaining

The implication from a measurable κ to the embedding side is proved,
with critical point exactly κ. The Łoś theorem for L follows by allowing
the domain of quantification to vary in the general ultrapower theorem.
Constructible values in the collapse are precisely the values of functions
whose coordinates are constructible almost everywhere.
[Embedding](../Constructible_Universe/Constructible_Embedding.thy)

Steps 2 and 3 are proved. Finite tuples can have any fixed set of fewer
than κ colours. There are measure-one sets of ordinal indiscernibles
for L and for Lκ. The explicitly numbered common theory of finite tuples
is a subset of ω, and any two measure-one indiscernible sets for the
same domain and measure give the same real.
[Partitions](Normal_Partitions.thy) · [Indiscernibles](../Constructible_Universe/Constructible_Indiscernibles.thy)

For step 4, a single measure-one indiscernible set can also satisfy a
stability condition for every function in a given countable family.
Fix an initial segment of a tuple. If a function value lies below the
first remaining point, varying the remaining points preserves the value.
The canonical Skolem functions of L are now defined. Each has a first-order graph and returns a witness whenever one exists. [Skolem functions](../Constructible_Universe/Constructible_Skolem.thy)

Next form the hulls, apply stability to their terms, and prove well-foundedness for
ordinal stretches and uniqueness of the resulting theory. The converse
from an arbitrary nontrivial elementary embedding must start with that
embedding alone. A measurable-cardinal hypothesis suffices for the
constructions checked so far.

## Delivery order

Develop this as a follow-on AFP entry importing Large_Cardinals, with
Lawrence C Paulson as the sole author. Keep the
constructibility theories independent of the measure theories at the theory
import level. Start with the shared syntax, the AFP satisfaction bridge
and the existing Łoś regression. Then build the relation evaluator, its
agreement with formula satisfaction, and the two Def theorems. These feed
the construction and absoluteness of L. On the ultrapower side, check
smallness of predecessor families for the actual quotient before building
the collapse. The two developments meet at Scott’s theorem. The normal
measure and Mahloness need the embedding and can be developed independently
of L. Build each milestone against AFP release, review duplicated proof
arguments, and check the final headline theorems for unfinished proofs
and oracle dependencies.

## Further textbook results

1. **Weak compactness implies Mahloness (complete).** The tree property lifts
   regressive injections on bounded initial segments to the whole set. A club
   avoiding regular cardinals would contain a club on which such an injection
   exists, contradicting closure under its inverse. Applying
   `mahlo_iff_stationary_regular` gives `weakly_compact_imp_mahlo`.
   [Proof](Weak_Compactness_Mahlo.thy)
2. **The full partition characterisation (complete).** For every uncountable
   cardinal κ, `weakly_compact_iff_partition_pairs_uncountable` proves that
   weak compactness is equivalent to κ → (κ)²₂. A colouring by bounded
   pieces gives regularity, and the Sierpiński colouring gives the
   strong-limit property. [Proof](Cardinal_Partitions.thy)
3. **Hereditary size at an inaccessible cardinal (complete).** `Hset κ`
   consists of the sets whose transitive closures have cardinality below κ.
   The ranks in `TC x` are exactly the ordinals below `rank x`, which gives
   Hκ ⊆ Vκ for every cardinal κ. The size bound on earlier levels gives
   `inaccessible_Hset_eq_Vset` at strongly inaccessible κ. [Proof](Inaccessible_Rank.thy)
4. **Restricted condensation and GCH in L (complete).**
   Every transitive set model of ZF + V=L is the level of its ordinal height.
   If X ≺ Lα and Lα satisfies ZF, then X collapses to Lβ, where
   β = otp(X ∩ α) is a limit ordinal at most α. This applies in particular
   at reflected levels Lα ≺ L. Constructible hulls at those levels give a
   bijection in L between its powerset of each infinite ordinal κ and its
   Hartogs ordinal for κ. The instance κ = ω gives CH, and
   `L_satisfies_GCH` gives the closed first-order sentence. Condensation
   for arbitrary limit levels remains open.
   [Condensation](../Constructible_Universe/Constructible_Condensation.thy) · [GCH in L](../Constructible_Universe/Constructible_GCH.thy)
