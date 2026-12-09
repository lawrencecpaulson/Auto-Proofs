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

The [full captured problem](Hermite_Resolution_Full_Regression/) is now a
standalone HOL-only Isar session that reproduces `also have ... finally show`.
It replaced the earlier ML replay, whose 60-second command timeout was used
for the historical measurements below. The Isar session has a 90-second session
timeout. These are single elapsed-time measurements on this machine, so small
differences are not significant.

| Source | Full captured step | Small regression |
| --- | ---: | ---: |
| Installed Isabelle2026 theorem kernel, unifier with 01–03 | 2.737 s | — |
| Patches 01–03, 04, 05, 07, 08, 11 | 31.672 s | 0.023 s |
| Same stack, old `unify.ML` (no 04 or 05) | 2.702 s | — |
| Same stack, patch 04 retained, patch 05's η-expansion removed | 31.138 s | — |
| Current checked-resolution/LFO split, before memoization | over 20 s | — |
| Current checked-resolution/LFO split, with the supplemental patch below | over 60 s | 0.232 s |
| Experimental guarded late assignment, earlier theorem kernel | 2.740 s | builds |
| Experimental guarded late assignment, LFO and verifier memoization | 14.942 s | builds |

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

A replay of the exact prepared higher-order unification problem confirmed
that patch 04 increases search cost before theorem checking. Enumerating the
first 32,000 sequence elements took 2.153 s with the pre-04 matcher and
30.299 s with patch 04. A separate audit normalized each element's bindings
of the two original schematic variables, canonically renamed fresh variables,
and compared the results. All 32,000 were distinct under both patch 04 and
the experimental guarded late matcher. With the guarded matcher, all 32,000
also passed the LFO kernel checker and produced distinct theorem statements.
The patch 04 audit measured distinct substitutions, not theorem acceptance.
The first 500 candidates had approximately 2 substitution entries each before
patch 04 and 474 after it. Compacting completed candidates left the full step
at 31.473 s, showing that the dominant search cost had already been paid.
These results explain why post-processing the substitution is insufficient.

The unification depth counter and `Drule.multi_resolve` fact order are byte for
byte unchanged from Isabelle2026. The counter measures successive `MATCH`
steps along one branch, not the number of branches; the default limit is 60.
`multi_resolve` applies its fact list from right to left. Here it resolves the
large nonzero fact against `P b` in `forw_subst` before the equality fact has
fixed `b`, exposing a wide search that predates patch 04. On the captured
HOL-only facts with guarded late assignment and the LFO checker, manually
resolving the equality premise first returned a theorem in 0.001 s, compared
with 15.232 s in the standard order. Both first results had the same
proposition and no residual flex-flex pairs. This identifies an avoidable
source of search width in this case, but does not justify changing general
`multi_resolve` ordering without studying rules whose facts add premises.

An audit of the standard order counted intermediate results from resolving
the nonzero fact against `P b`. The first such result failed to resolve with
the equality fact. The first final theorem came from intermediate result
32,771 on both installed Isabelle2026 and the guarded late LFO copy. Finding
it took 2.957 s and 14.483 s respectively. The first 32,000 distinct
intermediate substitutions reported above were not final solutions of the
two-fact step. The theorem propositions at selected indices had identical
SHA1 digests, and a 64-bit rolling digest of all 32,771 theorem propositions
in order was identical between the two installations. The patched copy
therefore has strong evidence of the same candidate order; its extra time is
per-candidate work, including the LFO kernel checker. `Seq.maps` consumes
the candidates lazily and stops at the first final theorem.

On the guarded late LFO copy, a phase audit measured 2.200 s to enumerate
32,771 raw `Unify.unifiers` results, 14.343 s to obtain that many checked
intermediate theorems, and 14.432 s to obtain the first final theorem. The
roughly 12-second gap lies in checking candidates and constructing their
intermediate theorems, not in the subsequent application of the equality
fact. The current audit does not separate checking from theorem construction.

An [experimental guarded late-assignment patch](EXPERIMENTAL-lfo-guarded-late-matchcopy.md)
restored the fast search and rejected the [upstream cyclic example](Unify_Cycle_Regression/).
The vulnerable pre-04 copy accepted the bad resolution step, whereas the
experimental copy and the current LFO copy rejected it. That single regression
does not establish the alternative matcher as a standalone soundness fix; the
LFO kernel's independent candidate checker remains essential.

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

Assess the guarded late-assignment experiment for use specifically with
the LFO kernel, including broader correctness and performance builds. Improve
its 14.942-second full-step time if possible. Do not use it as a standalone
replacement for patch 04 without a separate soundness argument. Also run
broader builds before integrating the verifier-memoization patch into a release
patch. Keep to one Isabelle build at a time.
