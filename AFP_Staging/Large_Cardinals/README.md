# Large Cardinals and the Tree Property

A staged AFP entry extending `ZFC_in_HOL`. Cardinals are initial ordinals of
type `V`. The existence of a cardinal with a specified property can be
assumed locally.

## Results

- `Large_Cardinals` defines weak and strong inaccessibility, Mahloness and
  measurability. A strongly inaccessible cardinal is weakly inaccessible,
  and every Mahlo cardinal has unboundedly many strongly inaccessibles below it.
- `Clubs_and_Stationary_Sets` proves closure of clubs under small and
  diagonal intersections, Fodor's pressing-down lemma, and the
  characterisation of Mahloness by stationary regular cardinals.
- `Inaccessible_Rank` proves that the rank at every strongly inaccessible
  cardinal is a transitive model of ZFC, including Replacement and Choice.
- `Aronszajn_Tree` constructs a tree at the first uncountable ordinal
  with countable levels and no cofinal branch. Its nodes are finite
  modifications of a coherent family of finite-to-one maps.
- `Measurable_Tree_Property` proves strong inaccessibility and the tree
  property from a nonprincipal, cardinal-complete ultrafilter.
- `Graph_Colouring_Compactness` proves that a graph on a weakly compact
  cardinal admits a countable colouring whenever all its smaller induced
  subgraphs do. Both applications use the level and ancestor representation
  of `Cardinal_Trees`.
- `Measurable_Ultrapower` proves Łoś’s theorem for first-order formulas of
  membership and equality. Every measurable cardinal gives a well-founded
  ultrapower of the universe. The diagonal map is elementary, and the class
  of the identity function lies outside its image.
- `Ultrapower_Collapse` bounds the predecessors of each class by a set of
  dependent functions and constructs the Mostowski collapse. The target is
  transitive and contains every ordinal. The elementary embedding fixes all
  ordinals below κ and moves κ strictly upwards.
- `Normal_Measure` derives a normal measure and proves that it contains
  every club. `Measurable_Mahlo` shows that the strongly inaccessible
  ordinals below κ have normal measure one. Every measurable cardinal is
  therefore Mahlo.
- `Normal_Partitions` proves finite-tuple homogeneity in fewer than κ
  colours on a set of normal measure one. Countably many binary colourings
  of possibly different arities admit a common measure-one set.
  Regressive values on tuples stabilise after a fixed finite prefix.
- `Cardinal_Partitions` proves that every finite colouring of unordered
  pairs from a weakly compact κ has a homogeneous set of order type κ.
  The two-colour relation implies the tree property at every infinite
  regular cardinal and characterises it at strongly inaccessible cardinals.
  The Aronszajn tree gives the negative relation ω₁ ↛ (ω₁)²₂.
  For measurable cardinals the resulting theorem has the statement
  `measurable_cardinal κ ⟹ partn_lst_VWF κ [κ, κ] 2`.
  The partition notation comes from `Ordinal_Partitions.Partitions`.

## Build

From the repository root with Isabelle2026 and a matching AFP checkout:

```sh
isabelle build -d "$AFP/thys" -D AFP_Staging/Large_Cardinals
```
