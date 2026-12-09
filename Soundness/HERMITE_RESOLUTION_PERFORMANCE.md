# Hermite resolution performance, 9 December 2026

The slow step is the `finally` after the equality chain and nonzero fact at
`afp/devel/thys/Hermite/Hermite.thy:1413`. Its two input facts have no residual
flex-flex pairs. The relevant inference is `Drule.multi_resolve` with those
facts and HOL's `forw_subst` rule (`a = b ⟹ P b ⟹ P a`).

[Hermite_Resolution_Regression](Hermite_Resolution_Regression/) is a standalone
`HOL` session. It replaces the vector and arithmetic types with Boolean
functions, merges free symbols of the same type, and factors the repeated
pivot term. It needs neither Hermite nor HOL-Analysis. The equality and nonzero
facts are assumptions used only to test resolution; the session checks that a
resolvent is produced. Timing is printed, not asserted.

## Controlled measurements

The full captured problem was tested separately in a temporary HOL-only session
with a 60-second command timeout. These are single CPU-time measurements on
this machine, so small differences are not significant.

| Source | Full captured step | Small regression |
| --- | ---: | ---: |
| Installed Isabelle2026 theorem kernel, unifier with 01–03 | 2.737 s | — |
| Patches 01–03, 04, 05, 07, 08, 11 | 31.672 s | 0.023 s |
| Same stack, old `unify.ML` (no 04 or 05) | 2.702 s | — |
| Same stack, patch 04 retained, patch 05's η-expansion removed | 31.138 s | — |
| Current checked-resolution/LFO split, before memoization | over 20 s | — |
| Current checked-resolution/LFO split, with the supplemental patch below | over 60 s | 0.232 s |

The compact-column times use the checked-in eight-symbol Boolean theory.
Its 18-symbol predecessor, with the same 92-node term structure, took
0.387 s before verifier memoization and 0.231 s afterward.

The hybrid comparison isolates the full captured step's major regression to
patch 04's early-assignment `matchcopy` rewrite, rather than patch 05's arity
repair. Patch 04 protects soundness and must not simply be dropped. Changing
`copycons` to head-normalize in the current environment left the full timing
at 31.189 s. Trying imitation before projection broke a core HOL proof;
applying that order only to large rigid terms made the small regression time
out at 60 s. Delaying imitation's assignment until a final `SIMPL` produced
bound-variable typing exceptions in HOL. These search-order variants were
reverted.

The checked-resolution kernel adds a separate cost. On the first 500 candidates
of the captured step, its original verifier took 11.193 s; with
[the supplemental patch](isabelle-lfo-resolution-normalization-sharing.patch),
it took 6.004 s. An isolated comparison found that normalizing 237,053
substitution entries took 6.673 s with `Envir.norm_term` and 1.337 s when
variable assignments were memoized; all 237,053 results agreed. The patch
memoizes only while checking one proposed substitution. The original equations
continue to use `Envir.norm_term`. Memoizing the general-purpose normalizer
slowed the 500-candidate test to 12.428 s and was reverted.

The supplemental patch applies with zero fuzz after either the Isabelle2026
checked-resolution source in `lifted-fo-kernel/combined-src` or the Mercurial
port in `isabelle-hg-4eaacadad308-lfo-checked-resolution.patch`. The Isabelle2026
temporary installation passed Pure, HOL, `Completeness_Regression`, and the
new Hermite regression after the change. The Mercurial version has only been
checked for patch applicability, not built. `Hook_Once_Regression` targets the
superseded derive-hook design and cannot compile against the current no-hook
kernel.

## Next work

Find a sound way to reduce patch 04's search cost while retaining its early
binding check. The full HOL-only capture still takes over 60 seconds with the
LFO split and verifier memoization. Also run broader performance and
correctness builds before integrating the supplemental patch into a release
patch. Keep to one Isabelle build at a time.
