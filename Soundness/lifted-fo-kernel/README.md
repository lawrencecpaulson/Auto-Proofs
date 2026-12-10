Higher-order unification outside the Isabelle kernel
====================================================

This package removes higher-order unification (`unify.ML` and the unification
part of `pattern.ML`) from Isabelle/Pure's inference kernel. The kernel keeps a
small lifted first-order unifier. The outer resolution layer runs higher-order
unification when needed and supplies candidate substitutions and residual term
pairs. The kernel checks those candidates and constructs every theorem itself.
There is no callback or hook from the kernel to the higher-order unifier.

Contents:

| Path | What |
| --- | --- |
| `isabelle2026-lifted-fo-kernel.patch` | original patch against Isabelle2026 |
| `../isabelle-hg-a6d1b2569f79-comprehensive.patch` | consolidated patch against Mercurial revision `a6d1b2569f79afc79d2a2172c2744526e964bc7b` |
| `combined-src/src/` | the eight patched files from that Mercurial revision, including `Pure/Isar/calculation.ML` |
| `test/` | sessions `Lifted_FO_Kernel_Test` (Pure) and `Lifted_FO_Kernel_Test_HOL` |
| `LICENSE_BSD3`, `LICENSE_ISABELLE` | License notices |


The change
----------

Unpatched Isabelle2026 calls `Unify.unifiers` or `Unify.smash_unifiers` from
`thm.ML` during bicomposition, assumption, and flex-flex resolution. With this
patch, `thm.ML` first tries `Lifted_FO_Unify` for bicomposition and assumption:

- `Solved`: construct the theorem through the existing kernel backend.
- `Clash`: produce no result.
- `Outside`, or a problem with inherited term pairs: return an immutable
  request to the outer `resolution.ML` layer.

The outer layer runs `Unify.unifiers` and returns only a candidate environment
and residual pairs. The kernel checks them, then uses its existing bicomposition
or assumption backend. For flex-flex resolution, the outer layer runs
`Unify.smash_unifiers`; the kernel checks the proposed environment against
**all** original pairs before normalizing the theorem. The same checking path
is used for every higher-order result. Failed candidates produce no theorem.

The outer `Thm` wrapper in `resolution.ML` supplies the ordinary
`Thm.bicompose`, `Thm.biresolution`, `Thm.assumption`, `Thm.flexflex_rule`,
`RS`, and `RSN` operations. `bicompose_unifier Trivial` remains available for
existing callers and tests. No external code constructs or returns a theorem
for an untrusted unifier.

The trusted call graph in `thm.ML` reaches `Lifted_FO_Unify`, but not
`Unify.unifiers` or `Unify.smash_unifiers`. Other trusted operations still
include `Type.unify`, `Pattern.unify_types`, `Envir`, `Pattern.match`, and term
certification.


Checking a higher-order candidate
---------------------------------

The kernel captures the original equations and the environment used to prepare
each request. It checks that a candidate environment preserves the prepared
assignments, is acyclic and well typed, respects sort constraints and variable
indices, and that residual pairs have matching certified types.

For bicomposition and assumption, each original equation must follow after
substitution from the residual pairs by alpha/eta conversion, application and
abstraction congruence. Under abstractions the checker closes a disagreement
over its enclosing binders, dropping vacuous binders for comparison with the
unifier's residual pairs. For example, `P (?F a) =?= P (?G b)` follows from a
residual pair `?F a =?= ?G b`. The residual pair remains a `tpair` obligation
in the resulting theorem; the check does not claim it is solved.

For flex-flex resolution, `smash_unifiers` proposes a substitution with no
residual equations. The kernel validates the environment and checks that it
makes every original pair alpha/eta equal. Only then does the original
normalization backend instantiate the theorem and remove trivial pairs.

Evidence
--------

**For the consolidated Mercurial port at `a6d1b2569f79`:**
- The patch applies with zero fuzz to the exact revision. Its eight resulting files match `combined-src/src/` byte for byte.
- Pure, HOL, `Hermite_Resolution_Full_Regression`, `Forward_Calculation_Regression`, `Lifted_FO_Kernel_Test`, and `Lifted_FO_Kernel_Test_HOL` build with the patched source snapshot.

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
data, checked inside `thm.ML` before a theorem-construction backend can run.
The higher-order unifier in `unify.ML` remains outside the trusted call graph.
The external reconstruction code and its `assume_tpair` and `cut_tpair`
primitives have been removed.

The earlier design derived bicomposition outside the kernel. It passed HOL and
HOL-Library, but required a long reconstruction path that repeated premise
flattening and theorem normalization. The current design removes that path.
The previous timing and AFP results above do not establish performance or AFP
compatibility for this new design.

AI has been used to aid in writing the implementation, documentation, and running the experiments.


Building
--------

For the consolidated Mercurial port, check out the exact revision and apply
`../isabelle-hg-a6d1b2569f79-comprehensive.patch` at the repository root
with `patch -p1`. This port includes the accepted completeness patches
01–03 and 11, soundness patches 04, 05, 07 and 08, the checked-resolution
implementation, verifier normalization memoization, and rigid-first Isar
calculation. It excludes patch 09 and the linear-arithmetic patches.

```bash
# the original Isabelle2026 release patch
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
follows `Unify.hounifiers`. Parts of `resolution.ML` and `thm.ML` adapt
Isabelle's original resolution code. These parts include material from the
Isabelle sources, Copyright (c) 1986-2026 University of Cambridge,
Technische Universitaet Muenchen, and contributors, used under Isabelle's
license (`LICENSE_ISABELLE`). The file headers mark them.
