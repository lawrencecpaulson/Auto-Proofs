# Constructibility and measurable cardinals

Saved 22 December 2026 in `~/isabelle/Auto-Proofs`. Scott’s theorem is formalised as
`measurable_cardinal κ ⟹ ¬ V_equals_L` in Isabelle/HOL. Use HOL as the
metalanguage to evaluate expressions for set constructions recursively into
`V` and prove their absoluteness by induction. Use Isabelle2026 and
`~/isabelle/afp/release`. The plan proposes a follow-on AFP entry under the
sole byline **Lawrence C Paulson**. [Full plan](PLAN.md)

The axiom of choice (AC) is always available in Isabelle/HOL and holds in
the ambient set universe V of ZFC_in_HOL. Any argument requiring ambient
¬AC is therefore out of scope. The hypothesis “M satisfies ZF” specifies
the axioms used inside M and leaves its internal AC status open.

## What is already checked

- The large-cardinal entry proves Łoś’s theorem, well-foundedness of the
  countably complete ultrapower, and elementarity of the diagonal map.
  The identity class lies outside its image. The release batch build and
  PDF succeeded, and a separate batch check found empty oracle lists for
  the three headline results. The implementation and five refactoring
  commits end at `146dfd1`, which was also the local `origin/main` tracking
  revision when this note was written. [Ultrapower theory](Measurable_Ultrapower.thy)
- The membership language now lives in `Membership_Logic`, including
  `relativize_correct`, `relativize_to_set` and `bounded_absolute`. The old
  prototype session imports the promoted theory. The follow-on session is
  `AFP_Staging/Constructible_Universe`. [Shared language](Membership_Logic.thy)
- `holds_fol_of` translates membership formulas to the release AFP’s
  `FOL_Compactness` and proves satisfaction agreement for arbitrary domains,
  including the empty one. The development uses AFP free-variable and
  substitution results. [Translation](../Constructible_Universe/Membership_FOL.thy)
- `Def :: V ⇒ V` is the definable powerset with finite parameter tuples.
  `Def_iff_coded_stage` characterises its members as unary sections of tables
  generated at a finite stage. Both translations between membership formulas
  and relation expressions have satisfaction theorems. [Def](../Constructible_Universe/Definable_Powerset.thy) · [Stages](../Constructible_Universe/Definability_Stages.thy)
- `transitive_separation.definable_subset_closed` gives elts (Def A) ⊆ M
  whenever A ∈ M. In a transitive model containing the table family,
  `section_collection_absolute` characterises Def A by a first-order formula
  with that family as a parameter. `Def_closed_from_stage_graph` uses
  formula-indexed Replacement on ω to collect the stages when one formula
  computes them uniformly in M. [Sections and Replacement](../Constructible_Universe/Table_Sections.thy)
- `Rudimentary_Functions` implements terms for absolute set operations,
  including local binding and bounded image. `construction_absolute`
  supplies model closure and a generated first-order graph for every term.
  `computes_construction` gives the graph in the form needed by Replacement.
  `table_section_absolute` applies the compiler to the section used in Def.
  [Set constructions](../Constructible_Universe/Rudimentary_Functions.thy)
- Finite iteration and tuple operations are implemented. The step formula
  takes the index, current value, next value and fixed parameters.
  `computes_iteration` supplies one first-order graph for a variable
  iteration count. The tuple graphs cover the coded power, length, lookup
  at an in-range index and reindexing by a tuple of finite ordinals.
  Length and reindexing take ω as a parameter.
  [Finite iteration](../Constructible_Universe/Finite_Iteration.thy) · [Tuples](../Constructible_Universe/Absolute_Tuples.thy)
- A fresh Isabelle2026 build from Pure and HOL passed with the release AFP,
  including Large_Cardinals, Constructible_Universe and the prototype.
  A separate session found empty oracle lists for 27 named results covering
  the AFP bridge, relation semantics, Def, the conditional model results,
  the set-construction compiler, table sections, finite iteration, tuples
  and Łoś’s theorem. Checks include the zeroth power of the empty set,
  empty reindexing and reindexing a pair by the list [1,1,0]. The updated
  session PDF also built. An earlier audit using the personal prebuilt HOL
  heap inherited `Pure.skip_proof` from that heap.

- The set-like Mostowski collapse gives an elementary embedding into a
  transitive class containing every ordinal. It fixes all ordinals below
  the measured cardinal κ and moves κ upwards. [Collapse and critical point](Ultrapower_Collapse.thy)
- The external hierarchy iterates Def at successors and takes unions at
  limits. The ordinals of Lα are exactly the elements of α. For the collapsed ultrapower, countable completeness makes both
  the defining formula and the parameter count constant almost everywhere.
  `ultra_value_Def` transfers the remaining finite parameter values.
  Membership induction gives `ultra_value_Llevel` for arbitrary varying
  indices. Thus the target contains L. [Hierarchy](../Constructible_Universe/Constructible_Hierarchy.thy) · [Ultrapower containment](../Constructible_Universe/Constructible_Ultrapower.thy)
- A set of type V codes a measure exactly when its decoded family satisfies
  the original locale. `satisfies_measurable_fm` uses ω as a fixed parameter.
  For the least measurable κ, assuming V = L identifies the target with V.
  Elementarity puts κ below the purported least measurable j(κ).
  [Measure codes](../Constructible_Universe/Coded_Measures.thy) · [First-order formula](../Constructible_Universe/Measurability_Formula.thy) · [Scott and corollaries](../Constructible_Universe/Scott.thy)
- The derived measure consists of subsets X of κ with κ ∈ j(X).
  Normality and completeness put the clubs and the set of strongly
  inaccessible ordinals in this measure. `measurable_imp_mahlo` and
  `measurable_inaccessibles_unbounded` use the existing definitions.
  [Normal measures](Normal_Measure.thy) · [Mahloness](Measurable_Mahlo.thy)
- A measurable κ yields an elementary self-embedding of (L, ∈) fixing
  every ordinal below κ and moving κ. The generalised Łoś theorem
  `ultrafilter.Los_on` allows variable domains of quantification.
  [Embedding of L](../Constructible_Universe/Constructible_Embedding.thy)
- The normal measure gives homogeneous sets for finite tuples in fewer
  than κ colours. Countable thinning gives simultaneous homogeneity and
  stability of regressive tuple values after any fixed finite prefix.
  Applying these results to formula truth gives ordinal indiscernibles
  for L and for Lκ. The common theory is coded using an explicit recursive
  formula numbering. Its independence of the chosen measure-one set is
  relative to the given measure. [Partitions](Normal_Partitions.thy) · [Indiscernibles](../Constructible_Universe/Constructible_Indiscernibles.thy)

Every transitive ZF model now computes Def correctly on its own sets and Lα correctly at its own ordinals. Both graphs are uniform membership formulas. A model containing every ordinal contains L. Reflection to an elementary level gives all first-order instances of Separation and Replacement in L, and L satisfies the closed sentence V = L. The proof of Scott’s theorem still uses its direct ultrapower argument. [Absolute Def](../Constructible_Universe/Absolute_Def.thy) · [Absolute levels](../Constructible_Universe/Absolute_Llevel.thy) · [ZF in L](../Constructible_Universe/Constructible_Model.thy)

The canonical Skolem functions of L now have first-order graphs, one for every membership formula and witness variable. Their values are least witnesses in a parameter-free, set-like global well-order of L. The order is obtained by comparing ordinal bounds, then lengths, then digits of finite descriptions. Its restriction to each constructible set and the choice function for each constructible family of nonempty sets belong to L. The locale interpretation and the two closed sentences give L ⊨ ZFC + V = L. [Definable well-order](../Constructible_Universe/Constructible_Wellorder.thy) · [Choice in L](../Constructible_Universe/Constructible_Choice.thy) · [Skolem functions](../Constructible_Universe/Constructible_Skolem.thy)

The integrated Isabelle2026 release build and session PDF passed. A separate session found empty oracle lists for 107 theorem statements, including both model absoluteness graphs, the inner-model theorem, the set-like well-order, the Skolem graphs, Scott’s theorem and the measurable-cardinal consequences. Regression checks include Def of the empty set, levels zero and ω, choice for the empty family and the unique witness to an equality.

At a reflected level, finite ordinal descriptions give an elementary hull
whose cardinal bound is witnessed inside L. Restricted condensation and
the internal bound on the size of a level give a bijection in L from its
powerset of κ to its own successor cardinal, for every infinite ordinal κ.
The entry proves the closed membership sentence `L_satisfies_GCH` and the
ambient implication `V_equals_L_imp_GCH`. [Constructible hulls](../Constructible_Universe/Constructible_Hull_Codes.thy) · [GCH](../Constructible_Universe/Constructible_GCH.thy)

## Possible sequel on zero sharp

The entry concludes with Scott’s theorem and the embedding and indiscernibility consequences of measurability. A separate project on 0♯ could start by forming the Skolem hulls of the indiscernibles. Identifying the canonical real requires stability of terms and well-foundedness under stretching. The converse direction of the embedding characterisation starts with an arbitrary nontrivial elementary self-embedding of L. [Milestones](PLAN.md#8-zero-sharp-from-a-measurable-cardinal)

## Build

To build the two staged entries with the release AFP from the repository root:

```sh
/Applications/Isabelle2026.app/Contents/Resources/bin/isabelle build \
  -d ~/isabelle/afp/release/thys -d AFP_Staging/Large_Cardinals \
  -D AFP_Staging/Constructible_Universe
```
