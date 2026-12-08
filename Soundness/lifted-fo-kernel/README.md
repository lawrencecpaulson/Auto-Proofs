Higher-order unification outside the Isabelle kernel
====================================================

This package removes higher-order unification (Huet's algorithm in
`unify.ML` and the unification half of `pattern.ML`) from the trusted part
of Isabelle/Pure's inference kernel. The kernel keeps a small "lifted"
first-order unifier. "Lifted" means that the first-order fragment has been extended
with support for terms produced by `Logic.lift_all`. Within its fragment, the
unifier returns the same solutions as unpatched `Unify.unifiers`, so that existing proofs are unaffected.
For bicomposition, an outer higher-order unifier supplies only candidate data;
the kernel checks it and builds the resolvent through the same path as the
first-order case. Assumption and flex-flex results are still derived outside
the kernel from primitive rules. There is no callback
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
   `Unify.unifiers`. For bicomposition, the kernel validates each candidate
   substitution and residual-pair list, then resumes at its existing `addth`
   backend. Assumption candidates are derived through
   `Derived_Resolution.derive`. Rejected candidates yield no theorem.
2. **`Thm.flexflex_rule`.** The outer interface runs
   `Unify.smash_unifiers` and derives each candidate. The core handles only
   the already-solved case.
3. **Two new primitives** for flex-flex pairs:
   `Thm.assume_tpair` (`t ≡ u` under the flex-flex pair `t ≡ u`) and
   `Thm.cut_tpair` (discharge a flex-flex pair by a proof of the equation).
4. **One composition backend.** Both the lifted first-order result and a
   verified higher-order candidate use `addth` in `thm.ML`. The outer
   `Thm` wrapper in `resolution.ML` defines the ordinary `Thm.bicompose`,
   `Thm.biresolution`, `Thm.assumption`, `Thm.flexflex_rule`, `RS`, and `RSN`.
   The separate `bicompose_unifier Trivial` remains available for existing
   callers and tests.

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

### Checking a higher-order candidate

The kernel captures the original disagreement pairs and the environment it
used to prepare a `Needs_HO` request. The outer layer may return a substitution
and a list of residual pairs; it cannot supply a theorem or a certificate.
The kernel checks that the new environment preserves the prepared assignments,
is acyclic and well typed, respects sort constraints and variable indices, and
that its residual pairs have matching certified types.

For each original pair, the kernel normalizes both sides with the candidate
substitution and checks equality by alpha/eta conversion, application and
abstraction congruence, and the residual pairs (in either orientation). Under
abstractions it closes a disagreement over the enclosing binders, dropping
vacuous binders as the higher-order unifier does. It can eta-expand one side
when only the other is an abstraction. For example, if the original pair is
`P (?F a) =?= P (?G b)` and the residual list contains `?F a =?= ?G b`,
congruence verifies the pair. A candidate that fails any check is discarded.

After verification, `addth` creates the resolvent using the same premise
flattening, bound-variable renaming, flex-flex pair normalization, theorem
metadata, and proof-object construction as the first-order route.

`Derived_Resolution` remains responsible for the separate assumption and
flex-flex operations. Its `assume_tpair` and `cut_tpair` derivations explain
how an assumed flex-flex equation can be used or discharged by primitive
inference. The trusted `Thm.normalise` operation contracts beta redexes in
propositions and flex-flex pairs directly.

Evidence
--------

**For the current kernel-verification design:**
- Pure, HOL and the two small `Lifted_FO_Kernel_Test` sessions build.
- The Pure regression tests reject unproved, cyclic, and ill-typed candidate
  unifiers.

**For the previous derived-bicomposition design:**
- Pure, HOL and HOL-Library build.
- Over the full AFP (`afp-2026-10-26`, 1,089 sessions, one concurrent pair
  each), total CPU is the same as with the unpatched kernel (−0.0%; CPU minus
  GC −0.0%). The median per-session difference is +0.0% (quartiles −2.4 /
  +2.1%), and no session with at least 60 s CPU is 20% or more slower.
- In three concurrent pairs, CPU minus GC differs by 0.0 ±0.9% for HOL and
  0.0 ±0.8% for HOL-Library.

**On Isabelle2025-2, with an instrumented earlier version** of the previous
derived-bicomposition design:
- The fast path agreed with `Unify.unifiers` on 1.34 billion calls.
- Derived theorems were compared with the kernel's own on about 319,000 cases
  (HOL, HOL-Library, AWN, HOL-Datatype_Examples, most of AODV): all equal
  except 3.
- Recorded proof terms grew by 0.02% (eight HOL-Datatype_Examples theories,
  measured against the earlier variant that built these theorems directly).

**Known differences in the previous design:** Duplicate flex-flex pairs could
be merged by primitive derivation. The current bicomposition path uses the
original `addth` backend, which keeps Huet's residual-pair list directly.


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

The kernel reports a pending higher-order problem as data and never invokes
an external callback. The response is untrusted environment and residual-pair
data, checked inside `thm.ML` before the shared `addth` backend can run. The
higher-order unifier in `unify.ML` remains outside the trusted call graph.
`Derived_Resolution` loads before the outer wrapper and is used for assumption
and flex-flex resolution.

The earlier design derived bicomposition outside the kernel. It passed HOL and
HOL-Library, but required a long reconstruction path that repeated premise
flattening and theorem normalization. The current design removes that path.
The previous timing and AFP results above do not establish performance or AFP
compatibility for this new design.

AI has been used to aid in writing the implementation, documentation, and running the experiments.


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
