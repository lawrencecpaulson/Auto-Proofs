Higher-order unification outside the Isabelle kernel
====================================================

This package removes higher-order unification (Huet's algorithm in
`unify.ML` and the unification half of `pattern.ML`) from the trusted part
of Isabelle/Pure's inference kernel. The kernel keeps a small "lifted"
first-order unifier. "Lifted" means that the first-order fragment has been extended
with support for terms produced by `Logic.lift_all`. Within its fragment, the
unifier returns the same solutions as unpatched `Unify.unifiers`, so that existing proofs are unaffected.
Every other unifier result is re-derived outside the kernel from the existing
primitive rules plus two new rules for flex-flex pairs. There is no callback
or hook from the kernel to the higher-order unifier.

Contents:

| Path | What |
| --- | --- |
| `isabelle2026-lifted-fo-kernel.patch` | changeset against `src/Pure` of Isabelle2026 |
| `combined-src/src/Pure/resolution.ML` | outer resolution interface and higher-order unifier dispatch |
| `test/` | sessions `Lifted_FO_Kernel_Test` (Pure) and `Lifted_FO_Kernel_Test_HOL` |
| `LICENSE_BSD3` | License (BSD-3-Clause) |
| `LICENSE_ISABELLE` | Isabelle's copyright notice |


The change
----------

In unpatched Isabelle2026, `Thm.bicompose`, `Thm.assumption` and `Thm.flexflex_rule` trust
`Unify.unifiers` (`Pattern.unify`, falling back to Huet's algorithm) and
`Unify.smash_unifiers`. With the patch:

1. **Composition and assumption.** The core in `thm.ML` tries the lifted
   first-order unifier (`lifted_fo_unify.ML`):
   - `Solved`: the core builds the theorem exactly as before;
   - `Clash`: no result;
   - `Outside`, and every call with inherited flex-flex pairs: the core
     returns a prepared `Needs_HO` request, including the environment,
     term pairs, and context needed to derive a candidate.
   The outer interface in `resolution.ML` passes that request to
   `Unify.unifiers` and calls `Derived_Resolution.derive` directly for each
   candidate. A failed derivation yields no theorem.
2. **`Thm.flexflex_rule`.** The outer interface runs
   `Unify.smash_unifiers` and derives each candidate. The core handles only
   the already-solved case.
3. **Two new primitives** for flex-flex pairs:
   `Thm.assume_tpair` (`t ≡ u` under the flex-flex pair `t ≡ u`) and
   `Thm.cut_tpair` (discharge a flex-flex pair by a proof of the equation).
4. **A unifier argument for core `bicompose`.** The core's
   `bicompose_unifier Trivial` checks that the main pairs are alpha-eta-equal
   and keeps the remaining pairs as flex-flex pairs.
   `Derived_Resolution` instantiates the rule and state with an untrusted
   candidate, proves the required equality from the residual pairs, and
   calls this trivial core composition. The ordinary `Thm.bicompose`,
   `Thm.biresolution`, `Thm.assumption`, `Thm.flexflex_rule`, `RS`, and `RSN`
   are defined by the outer `Thm` wrapper in `resolution.ML`.

The trusted call graph in `thm.ML` reaches `Lifted_FO_Unify`, but not
`Unify.unifiers`, `Unify.smash_unifiers`, or `Derived_Resolution`.
Still trusted are `Type.unify`, `Pattern.unify_types`, `Envir`,
`Pattern.match`, and certification (`Thm.cterm_of`). Both
`resolution.ML` and `derived_resolution.ML` are outside that call graph.


How flex-flex pairs are handled
-------------------------------

Huet's algorithm can leave flex-flex pairs such as `?F a =?= ?G b` unsolved.
The unpatched kernel then builds the resolvent under the implicit assumption that
these pairs hold, and records them in the `tpairs` of the theorem. The same
holds for flex-flex pairs that the theorems already carried.

With the patch, these assumptions become explicit. They do not become `⟹`
premises or `hyps`, but stay in the existing slot for flex-flex pairs,
`tpairs`. Logically, a theorem `B` with `tpairs` `[(t, u)]` stands for
`t ≡ u ⟹ B`. The two new primitives are the analogues of existing rules for
`⟹` premises:

| for `⟹` premises                 | for `tpairs` |
| ---                               | --- |
| `Thm.trivial`: `⊢ A ⟹ A`         | `Thm.assume_tpair`: `⊢ t ≡ u`, with `t ≡ u` as a tpair |
| `Thm.implies_elim` (modus ponens) | `Thm.cut_tpair thE th`: discharges the tpair `t ≡ u` of `th` with `thE: ⊢ t ≡ u` |

### Schematics of the new rules

Let `hyps = Γ`, `tpairs = Δ`, `prop = B`. We'll write:
`Γ ⊢ Δ ⟹ B` .

The new rules and their existing counterparts:

```
trivial                                     assume_tpair

 ──────────                                 ──────────────────
  ⊢ A ⟹ A                                    ⊢ [t≡u] ⟹ t ≡ u

 (A: prop)                                  (t ≡ u: prop, i.e. t and u have the same type)
```

```
implies_elim                                cut_tpair

 Γ₂ ⊢ A ⟹ B     Γ₁ ⊢ A                      Γ₂ ⊢ [t≡u, Δ₂] ⟹ B     Γ₁ ⊢ [Δ₁] ⟹ t ≡ u
 ──────────────────────                     ──────────────────────────────────────────
      Γ₁∪Γ₂ ⊢ B                                     Γ₁∪Γ₂ ⊢ [Δ₁, Δ₂] ⟹ B
```

### Derivations

`Derived_Resolution` uses them as follows:

1. Instantiate rule and state with the unifier (`Thm.instantiate_beta`).
2. Create an equation for each flex-flex pair with `Thm.assume_tpair`.
3. Build an equation between the conclusion of the rule and the subgoal by
   congruence (`combination`, `abstract_rule`, `transitive`, ...) and rewrite
   the rule with it (`Thm.equal_elim`).
4. Now both sides are alpha-eta-equal, and the kernel checks this with the
   trivial unifier inside `Thm.bicompose` instead of trusting a unifier.
5. Make the `tpairs` exactly the list that Huet's algorithm returned
   (`Thm.cut_tpair`). Pairs that are now solved are discharged by a derived
   equation; this is where inherited flex-flex pairs disappear.

The derived theorems are unchanged up to beta normalization. The trusted
`Thm.normalise` operation contracts beta redexes in propositions and flex-flex
pairs directly, without constructing conversion theorems. In particular, it
may contract a redex in an unrelated premise that the original resolution
left untouched. Whether `tpairs` should eventually be removed altogether is a
separate question. Without `tpairs`, the two new
primitives would not be needed either.

### Example 1: a new flex-flex pair

```isabelle
typedecl i
axiomatization P :: "i ⇒ prop" and a b :: i
axiomatization where r: "PROP P (F a)" for F :: "i ⇒ i"
```

Resolve `r: ⊢ P (?F a)` with the state `⊢ P (?G b) ⟹ P (?G b)`.
The main pair is `P (?F1 a) =?= P (?G b)`. It is not a pattern, so the lifted
first-order unifier answers `Outside`. Huet's algorithm
returns the empty environment and the flex-flex pair `?F1 a =?= ?G b`.
The derivation:

| step | primitive | theorem | tpairs |
| --- | --- | --- | --- |
| 1 | instantiate (nothing to do: empty environment) | `⊢ P (?F1 a)` | – |
| 2 | `assume_tpair (?F1 a ≡ ?G b)` | `⊢ ?F1 a ≡ ?G b` | `?F1 a =?= ?G b` |
| 3 | `combination (reflexive P)` | `⊢ P (?F1 a) ≡ P (?G b)` | `?F1 a =?= ?G b` |
| 3 | `equal_elim` with the rule | `⊢ P (?G b)` | `?F1 a =?= ?G b` |
| 4 | `bicompose` with the trivial unifier | `⊢ P (?G b)` | `?F1 a =?= ?G b` |
| 5 | `tpairs` already match | | |

The result is the theorem that the unpatched kernel builds directly.

### Example 2: an inherited flex-flex pair

```isabelle
axiomatization Q :: "i ⇒ prop" and R :: prop and c :: i
axiomatization where q: "PROP Q c"
axiomatization where s: "PROP P (G b) ⟹ PROP Q (G b) ⟹ PROP R" for G :: "i ⇒ i"
```

Resolving `r` with subgoal 1 of `s` (as in example 1) gives the state

```
Q (?G b) ⟹ R     [tpairs: ?F1 a =?= ?G b]
```

Now resolve `q: ⊢ Q c` with subgoal 1. The call has an inherited flex-flex
pair, so it goes straight to `Unify.unifiers`. Huet's algorithm returns
`?G := λx. c`, `?F1 := λx. c` and no flex-flex pairs: it has solved the
inherited one. The derivation:

| step | primitive | theorem | tpairs |
| --- | --- | --- | --- |
| 1 | `instantiate_beta` on the state | `⊢ Q c ⟹ R` | `c =?= c` |
| 3 | nothing to do: `Q c` and `Q c` are equal | | |
| 4 | `bicompose` with the trivial unifier | `⊢ R` | `c =?= c` |
| 5 | `reflexive c` | `⊢ c ≡ c` | – |
| 5 | `cut_tpair` | `⊢ R` | – |

Instantiation also instantiates the `tpairs`. The pair becomes trivial, but it
remains in the theorem: the primitives do not drop it. The unpatched kernel
filters it out because Huet's algorithm solved it; the derivation discharges
it explicitly with `cut_tpair`.

In general, the equation passed to `cut_tpair` is not just `reflexive`. If
Huet's algorithm only reduces an inherited pair, say from
`f (?H4 a) =?= f (?H3 b)` to `?H4 a =?= ?H3 b`, the equation is
`combination (reflexive f) (assume_tpair (?H4 a ≡ ?H3 b))`, and `cut_tpair`
replaces the large pair by the smaller one.


Evidence
--------

**On Isabelle2026, with this patch:**
- Pure, HOL and HOL-Library build.
- Over the full AFP (`afp-2026-10-26`, 1,089 sessions, one concurrent pair
  each), total CPU is the same as with the unpatched kernel (−0.0%; CPU minus
  GC −0.0%). The median per-session difference is +0.0% (quartiles −2.4 /
  +2.1%), and no session with at least 60 s CPU is 20% or more slower.
- In three concurrent pairs, CPU minus GC differs by 0.0 ±0.9% for HOL and
  0.0 ±0.8% for HOL-Library.

**On Isabelle2025-2, with an instrumented earlier version** of the patch (same
design; the code has since been simplified):
- The fast path agreed with `Unify.unifiers` on 1.34 billion calls.
- Derived theorems were compared with the kernel's own on about 319,000 cases
  (HOL, HOL-Library, AWN, HOL-Datatype_Examples, most of AODV): all equal
  except 3.
- Recorded proof terms grew by 0.02% (eight HOL-Datatype_Examples theories,
  measured against the earlier variant that built these theorems directly).

**Known differences in behaviour:**
1. *Duplicate flex-flex pairs.* When Huet's algorithm returns the same
   flex-flex pair twice, the derived theorem only has it once, since the
   primitives merge flex-flex pairs with `union_tpairs` (3 cases in HOL).
2. A result whose derivation raises an exception is dropped. This never
   happened in the runs above.


Properties of the unifier
-------------------------

Soundness (verified): on closed, well-typed pairs of equal type, `Solved env'`
extends `env`, is acyclic, well-typed modulo its `tyenv` (types come from
`Pattern.unify_types = Type.unify`) and respects sorts, and every extension of
`env'` equates both sides of every pair modulo beta, eta and the bindings.

Behaviour (tested): Solved and Clash agree with the
`Unify.unifiers` of unpatched Isabelle on the same call.
The "pattern order" mimics `Pattern.unify`
step by step and returns the identical environment.
Where `Pattern.unify` would raise `Pattern` (a flex term whose arguments are not
distinct bound variables), the
"Huet order" mimics `Unify.hounifiers []` on first-order problems: pair
order, argument order, postponement and orientation of flex-flex pairs, type
unification calls.  Its environment equals Huet's up to normalisation.


Implementation notes
--------------------

The core reports a pending higher-order problem as data and never invokes
an external callback. `Derived_Resolution` loads before the outer wrapper
and has a small local set of conversions built directly from `Thm`
primitives. This avoids a load-order cycle with `drule.ML` and `conv.ML`.
The derivation module remains useful: it proves that each untrusted
candidate justifies its resulting theorem, including inherited flex-flex
pairs and beta-eta conversions.

AI has been used to aid in writing the implementation, documentation, and running the experiments.


FAQ
---

### Why not just keep only `Thm.Trivial`?

That is: why keep a unifier in the kernel at all, if `Derived_Resolution` can
rebuild every result from the primitives based only on the trivial unifier?

In principle this is possible, and I've tried it for HOL and HOL-Library.
The main concern would be run time:

  Almost all calls take the fast path. Without it, the
  patched kernel takes 39% more CPU time for HOL and 83% more for HOL-Library
  (Isabelle2026, three paired runs, ±0.5 and ±4.9 points).

Minor concerns:
1. *Identical theorems.* In that earlier version, 91 of 29.9 million derived
   theorems differed from the kernel's (59 in HOL, 32 in HOL-Library). In
   elim-resolution, the premises came out in a different order when the
   environment puts parameters or premises at the end of a new premise. This
   is because the kernel flattens before instantiation, while the derivation
   flattens after. No proof in HOL or HOL-Library breaks, but proofs elsewhere
   (which depend on premise order) could. This case was never observed among
   the results that leave the fast path.
2. *Proof terms.* A derived theorem records a chain of primitive inferences
   instead of one resolution step. The growth of 0.02% reported above comes
   from the few results that leave the fast path.


Building
--------

```bash
# the patch
cd Isabelle2026 && patch -p1 < isabelle2026-lifted-fo-kernel.patch
bin/isabelle build -b HOL-Library

# the tests (patched Isabelle2026)
bin/isabelle build -d test Lifted_FO_Kernel_Test Lifted_FO_Kernel_Test_HOL
```

For command-line experiments with a copied macOS installation, copy its
`Contents/Resources` tree to an ordinary directory and give the copy its own
heap location. See [ISABELLE_COPY_NOTES.md](../ISABELLE_COPY_NOTES.md).

The test theories print to the output panel, or append to the file named by
the environment variable `LFO_TEST_OUT` if it is set.


License
-------

BSD-3-Clause. Parts of
`lifted_fo_unify.ML` follow `src/Pure/pattern.ML` and `src/Pure/unify.ML`
closely: the pattern order follows `Pattern.unify`, and the Huet order
follows `Unify.hounifiers`. `derived_resolution.ML` repeats code from
`src/Pure/thm.ML`. These parts include material from the Isabelle sources, Copyright (c) 1986-2026 University of Cambridge, Technische Universitaet Muenchen, and contributors, used under Isabelle's license (`LICENSE_ISABELLE`). The file headers mark them.
