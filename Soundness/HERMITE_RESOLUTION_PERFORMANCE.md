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

## Equality-first calculation experiment, 10 December 2026

The current no-hook checked-resolution/LFO source (`lifted-fo-kernel/combined-src`),
including patch 04 and the verifier-memoization patch, was tested in two ordinary
Isabelle2026 resource directories. The baseline retained `Calculation.calculate`.
The candidate additionally applied
[isabelle2026-calculation-equality-first.patch](isabelle2026-calculation-equality-first.patch).
The patch marks HOL's `forw_subst` as a forward transitivity rule. For this rule
only, `Calculation.calculate` tries the two premise-free facts with the equality
premise first, retaining the former order as a lazy fallback. General resolution
and `Drule.multi_resolve` were not changed. The patch applies cleanly with `-p1`
to the Isabelle2026 baseline source.

Both versions built `Hermite`, `Smith_Normal_Form`, `QR_Decomposition`,
`Jordan_Normal_Form`, `Prime_Number_Theorem`, and
`Median_Of_Medians_Selection` with one build job and eight ML threads. Command
measurements below come from the session `.db` logs with a 0.01-second reporting
threshold. Thus `<0.01` is an upper bound, not a precise timing.

| Session and calculation command | Baseline | Equality first |
| --- | ---: | ---: |
| `Hermite/Hermite.thy:1413`, `finally` | 145.817 s | <0.01 s |
| `Smith_Normal_Form/Diagonal_To_Smith.thy:299`, `also` | 92.798 s | <0.01 s |
| `Smith_Normal_Form/Elementary_Divisor_Rings.thy:706`, `also` | 16.239 s | <0.01 s |
| `Smith_Normal_Form/Diagonal_To_Smith.thy:237`, `also` | 12.571 s | <0.01 s |
| `Smith_Normal_Form/Diagonal_To_Smith.thy:402`, `finally` | 12.391 s | <0.01 s |
| `Smith_Normal_Form/Diagonal_To_Smith.thy:458`, `also` | 11.954 s | <0.01 s |
| `Prime_Number_Theorem/Mertens_Theorems.thy:177`, `also` | 0.509 s | 0.652 s |

The `Prime_Number_Theorem` difference is too small to infer a change in
performance. Its whole session took 10 seconds on both versions. The candidate
completed its full build in 18m45s. The baseline's wall time was distorted by
machine pauses, so its whole-build elapsed time is not comparable; its target
commands ran during active periods. `Hermite` used 3m16s CPU on the baseline
and 50s on the candidate; `Smith_Normal_Form` used 13m51s and 11m37s.

The earlier replay's exact count of 32,771 is the number of intermediate
candidates examined before the first final result in the *old premise order*.
It is not the total number of possible unifiers. The new order's candidate count
has not been instrumented. The full patched build does, however, show that the
new order avoids the costly search at Hermite and several independent Smith
calculations. The isolated 0.001-second manual resolution in the prior section
used an experimental guarded late matcher; it was not a full patched-stack
measurement.

## Forward `Drule.multi_resolve` experiment, 10 December 2026

A second candidate implements `Drule.multi_resolve_forward` in
`src/Pure/drule.ML`. It resolves the first fact against the first premise,
then skips any premises introduced by that fact before resolving the next.
The small [Forward_Calculation_Regression](Forward_Calculation_Regression/)
checks this premise offset and an equality calculation. Replacing
`Drule.multi_resolve` unconditionally in `Calculation.calculate` made many
core HOL calculations extremely slow: `HOL.Quotient:829` exceeded 103 seconds
and `HOL.Groups_Big:600` exceeded 101 seconds. That build was interrupted
without reaching a proof verdict. Thus a global order reversal is not viable.

The tested [targeted variant](isabelle2026-calculation-forward-resolution.patch)
uses the new general `Drule` routine only for transitivity rules carrying a
`trans_forward` annotation. It puts this annotation on the declaration of
`forw_subst` in `HOL.thy`; `Orderings.thy` is unchanged. The original order
remains a lazy fallback. This removes the fact-list and premise permutations
from the earlier candidate's `resolve` helper. The patch applies with `-p1`
to the same Isabelle2026 source as the earlier patch; it is a replacement for
that patch, not an additional patch to apply after it.

Pure, HOL, the small regression, and all six AFP sessions listed above built
successfully with the targeted variant. `Hermite.thy:1413` and the five
12–93-second Smith calculations were again below the 0.01-second command
reporting threshold. `Prime_Number_Theorem/Mertens_Theorems.thy:177` measured
0.534 seconds, versus 0.509 seconds on the baseline. The whole candidate build
took 16m54s with eight ML threads and one build job. These measurements support
selecting resolution order per transitivity rule, with a reusable forward
resolution operation, rather than reversing the order for all calculations.

## Simpler unannotated candidate

The subsequent [rigid-first patch](isabelle2026-calculation-prefer-rigid.patch)
replaces the targeted variant above. It removes `trans_forward`, the special
rule data in `calculation.ML`, and the annotation in `HOL.thy`. Calculation
makes one call to `Drule.multi_resolve_prefer_rigid`. That helper uses forward
resolution only when two premise-free facts are combined with a two-premise
rule whose second premise begins with a schematic predicate and whose first
does not. All other cases keep the original resolution order. The restricted
case needs only two resolution calls, without fact or premise permutation or
premise-index bookkeeping. This patch applies with `-p1` to the same baseline
source; it must not be stacked on either earlier calculation patch.

The temporary Isabelle tree built Pure and HOL successfully (HOL: 2m26s).
The HOL-only Isar-format `Hermite_Resolution_Full_Regression` then built in
one second. No AFP session was run for this variant. The previous AFP results
above concern the annotated variant and do not establish AFP coverage for the
new patch.

## AFP check of the rigid-first patch, 10 December 2026

The simplified patch was tested with one Isabelle2026 build job and eight ML
threads against the six sessions used above: `Hermite`, `Smith_Normal_Form`,
`QR_Decomposition`, `Jordan_Normal_Form`, `Prime_Number_Theorem`, and
`Median_Of_Medians_Selection`. Three more entries with many Isar calculations
were added: `Modular_arithmetic_LLL_and_HNF_algorithms`,
`Stone_Kleene_Relation_Algebras`, and `ResiduatedTransitionSystem`. All nine
sessions and their prerequisites passed. The complete build took 26m50s,
including a fresh `HOL-Analysis` heap (5m36s) and `HOL-Library` heap (1m32s).

The session databases reported command timings starting at 0.1 seconds. None
of the nine sessions reported an `also` or `finally` command at or above that
threshold. In particular, the Hermite calculation at line 1413 and the five
Smith calculations listed above no longer have the 12–146-second delays seen
on the baseline. The logs do not resolve their timings below 0.1 seconds.


## Premise-bearing rigid-first resolution, 10 December 2026

The guard requiring both supplied facts to be premise-free was removed from
`Drule.multi_resolve_prefer_rigid`. After resolving the first fact, its premises
occupy the initial positions, so the second fact must target position
`Thm.nprems_of th1 + 1`. Resolving it at position 1 would target a premise of
the first fact. The premise-count restriction on the second fact was unnecessary.

An isolated ordinary Isabelle2026 source copy with this change built Pure and
HOL. The updated [Forward_Calculation_Regression](Forward_Calculation_Regression/)
checks two premise-bearing facts through the ML routine and through an Isar
calculation. It passed, as did the full Hermite Isar regression and both
lifted-FO kernel test sessions. Three AFP entries passed with one build job and
eight ML threads: `Hermite`, `Smith_Normal_Form`, and
`Stone_Kleene_Relation_Algebras`. Their shared prerequisites, including
`HOL-Analysis`, also passed. The matching Mercurial port at `a6d1b2569f79` also built Pure, HOL, the
forward-calculation regression, and the full Hermite Isar regression. These
checks cover the widened case and the calculation-heavy proofs that previously
exposed expensive unification.

## Next work

Review the simpler rigid-first patch for possible upstream inclusion.
Additional performance tests could cover other AFP calculation styles. The earlier equality-first patch is retained as the historical
comparison. The guarded late-assignment experiment remains separate: do not
use it as a standalone replacement for patch 04 without a soundness argument.
Broader builds are still needed before integrating the verifier-memoization
patch into a release patch. Keep to one Isabelle build at a time.
