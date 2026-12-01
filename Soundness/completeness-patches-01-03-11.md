# Review of accepted patches 01–03 and 11

Reviewed against `dtraytel/hopat` revision `a5c006c88f5004d70dda1912d643335fdaa41d4f` on 2026-11-30. The repository had advanced to `4e9de423857b031d962cc3225c1138672d285155` by that date; patches and regression theories 01–03 were byte-for-byte unchanged upstream. The local copies of patches 02 and 03 add explanatory comments; their code changes match upstream. The baseline is `/Applications/Isabelle2025-2-patched.app`, which contains the previously adopted theorem-validity changes 04, 05, 07 and 08. The three local patches apply to that baseline without rejected hunks. The initial tests below used an isolated clone, `/private/tmp/Isabelle2025-2-completeness.app`. The installed copy was updated later as recorded below.

These patches repair specific false negatives. They do not claim an unbounded complete decision procedure for higher-order unification: search is bounded, and the repository's completeness theorem has explicit hypotheses and a search bound.

Patch 11 was accepted for adoption on 2026-12-01. Its review and status are recorded at the end; the installation, regression, and NICE build results below concern patches 01–03, not 11.

## 01 — pattern unification: distinguish impossible from inconclusive

[Patch 01](patches-01-03/01-pattern-rigid-occurs.patch)

**Visible change.** In `pattern.ML`, `flexrigid` used to raise `Unif` whenever `F` occurred anywhere in the rigid side. The patch adds `rigid_head` and `rigid_occurs`. It still raises `Unif` when the occurrence is rigid; for a nonrigid occurrence it raises `Pattern`, which sends the problem to general higher-order search. It makes no cyclic assignment in this branch.

**Witness.** `?p =?= ¬ (?f ?p)` has the solution `?p := ¬ False`, `?f := λ_. False`. The occurrence of `?p` is below the flexible head `?f`, whose instance discards its argument. The old check rejects the equation as impossible. The patch treats that occurrence as inconclusive. The `rule refl` proof of `∃p f. p = ¬ f p` is the repository's regression.

**Reason for the guard.** A rigid occurrence survives substitution; a flexible head can erase an argument by becoming a constant function. The occurs check must retain the rigid case to rule out genuine cycles such as `?p =?= ¬ ?p`.

## 02 — general unification: an applied self-occurrence need not survive

[Patch 02](patches-01-03/02-unify-rigid-occurs.patch)

**Visible change.** The local patch also updates the surrounding comment to describe the new rigid-head test. In `unify.ML`, `rigid_occurs_term` classified an application headed by the variable being solved as `Rigid` without inspecting its arguments. It now does so only if every argument has a rigid head after head normalization, using `Pattern.rigid_head` from 01. Otherwise it classifies the occurrence as nonrigid and continues search. Unapplied self-occurrences are still rigid.

**Witness.** `λy. ?v y =?= λy. y (?v (λz. d))` is solved by `?v := λy. y d`: then `?v (λz. d) = d`. The occurrence being rejected is applied to `λz. d`, an abstraction that discards its argument. The repository's `rule refl` regression exercises this case.

**Reason for the guard.** When every argument has a rigid head, substitution cannot turn the application into a beta-redex that erases the self-occurrence. When an argument is itself flexible or an abstraction, that erasure is possible, so rejection would be premature. Patch 02 depends on the helper introduced by 01.

## 03 — flex-flex simplification: retain a useful argument

[Patch 03](patches-01-03/03-unify-flexflex.patch)

**Visible change.** The patch now explains the retained-constraint fallback beside `change_arg`, and corrects the earlier deletion comment. In `unify.ML`, `change_arg` deleted an argument containing a banned bound variable rigidly. `clean_term` now permits that deletion only when *all* arguments have rigid heads after eta-contraction. In this example the guard disables deletion; `change_bnos` then raises `CHANGE_FAIL`, and `clean_ffpair` retains the original flex-flex pair as a residual constraint.

**Witness.** For `λj. ?F (λz. z j) =?= λj. ?G`, take `?F := λx. x (λw. True)` and `?G := True`. Then `?F (λz. z j) = True` for every `j`, yet `?F` genuinely uses its argument. Deleting that argument forces a constant-function form and loses this solution. The repository's regression adds two constraints, `F (λz. True) = True` and `F (λz. False) = False`, to distinguish this solution from the constant one.

**Trace.** Here `j` is banned because it occurs only on the `?F` side. The old `clean_term` deletes the sole argument of `?F`, creates a fresh nullary variable, and ultimately restricts `?F` to the constant form `λ_. ?G`; it records no residual pair. With patch 03, the argument `λz. z j` is not rigid-headed, so deletion is disabled. Renumbering would still encounter `j`, raising `CHANGE_FAIL`; `clean_ffpair` catches it and retains `λj. ?F (λz. z j) =?= λj. ?G` unchanged. Later instantiations must satisfy this retained equation.

**Reason for the guard.** The banned bound variable can disappear when a nonrigid argument is applied to a function that discards it. With rigid-headed arguments, that erasure cannot happen at the head. Eta-contraction prevents an eta-expanded rigid argument, such as `λx. a x`, from being treated as nonrigid merely because its surface head is `Abs`.

## Local verification and follow-up

- All three patches apply cleanly to the accepted Isabelle2025-2 installation in a disposable copy.
- The `Baseline_Regression/` session, built with 04/05/07/08 but without 01–03, confirms that each indicated `rule refl` proof step has no result. Its use of `oops` marks those intentional failures.
- Pure and HOL built in that copy with 01–03 layered over the existing fixes.
- The `Completeness_Regression/` session completes all three `rule refl` proofs with 01–03 added.
- The test does not rebuild the repository's full formal model or its differential test corpus. The upstream model contains `Pattern_Occurs`, `Unify_Flexflex_Complete`, and `Unify_Complete` results relevant to the arguments above. Source applicability and the three regressions have been checked locally; the wider claims are attributed to that model.

## Combined Isabelle2026 patch and Isabelle2025-2 installation

The [combined 01–03 patch](isabelle2026-completeness-01-02-03.patch) was generated against the Isabelle2026 `pattern.ML` and `unify.ML` sources. It applies cleanly to pristine Isabelle2026, and after the existing 04/05/07/08 patch on a copy of the Isabelle2026 release. Its code changes are the same as the three individual upstream patches; patches 02 and 03 have local comment clarifications.

On 2026-11-30, the 01–03 changes were applied to `/Applications/Isabelle2025-2-patched.app`, which already contained 04/05/07/08. The preceding `pattern.ML` and `unify.ML` are saved under `/private/tmp/Isabelle2025-2-patched-pre-01-03/`. Applying the three individual patches to copies of those saved files produces byte-for-byte the installed sources. A reverse dry run of the 04/05/07/08 patch still succeeds, confirming those changes remain present. The installed copy passed `Pure`, `HOL`, and `Completeness_Regression` builds.

The upstream differential test corpus, including `Pure_Pattern` and `Pure_Unify`, remains to be run. The main practical risk is extra search or residual flex-flex constraints in cases that the old code pruned. Patch 03's eta-contraction is meant to limit the latter.

## NICE separate-session build on the installed 2025-2 patch stack

On 2026-11-30, a fresh `QUICK_AND_DIRTY=1` build with the installed 01/02/03 and 04/05/07/08 patches passed all ten selected NICE sessions: `MRS`, `Data_Model`, `Abstract_Machine`, `Hardware_Abstraction_Layer`, `Component_Soundness`, `Hypercall_Transitions`, `Hypercall_Soundness`, `Hypercall_Security`, `Invariant_Checks`, and `Layer0`. The command selected `Abstract_Machine Hypercall_Transitions Hypercall_Security Hypercall_Soundness Invariant_Checks Layer0` with `isabelle build -b -f -o quick_and_dirty -d .`; Isabelle freshly rebuilt their prerequisites, including the other four named proof sessions. `NICE_All` was excluded. A subsequent build selecting all ten names without `-f` completed without rebuilding a session. The fresh build took 1h35m21s overall, including Pure, HOL, and AutoCorrode. The log is `/private/tmp/isabelle2025-2-completeness-nice-separate.log`.

| Session | Fresh elapsed time |
| --- | ---: |
| MRS | 2m56s |
| Data_Model | 2m44s |
| Abstract_Machine | 2m34s |
| Hardware_Abstraction_Layer | 6m00s |
| Component_Soundness | 8m30s |
| Hypercall_Transitions | 3m00s |
| Hypercall_Soundness | 25m51s |
| Hypercall_Security | 1m57s |
| Invariant_Checks | 10m11s |
| Layer0 | 24m25s |

A preexisting `Hypercall_Soundness` build database recorded 1,118.677 seconds (18m39s); its log modification time was 2026-11-24 12:50 GMT. That earlier run predates the 01/02/03 installation and was not a controlled timing comparison. The NICE theories were not edited for these tests, so their source admission count did not change. A controlled `Component_Soundness` comparison across patch variants is recorded below.

## Component_Soundness patch-variant timing check

Four sequential fresh builds on 2026-11-30 used the same NICE checkout, `QUICK_AND_DIRTY=1`, `threads=4`, and `isabelle build -b -f -o quick_and_dirty -d . Component_Soundness`. Each variant rebuilt Pure, HOL, AutoCorrode, MRS, Data_Model, and Hardware_Abstraction_Layer before Component_Soundness. All builds passed. Disposable copies of the original Isabelle2025-2 app supplied the intermediate patch sets; the combined installation was run last, leaving the shared session heaps on that patch stack.

| Isabelle2025-2 source | Component_Soundness elapsed | Component_Soundness CPU | Whole fresh build elapsed |
| --- | ---: | ---: | ---: |
| Unpatched | 8m19s | 29m08s | 26m50s |
| 04/05/07/08 only | 8m17s | 29m08s | 26m34s |
| 01/02/03 only | 8m06s | 28m31s | 26m40s |
| 01/02/03 + 04/05/07/08 | 8m01s | 28m05s | 26m00s |

The logs are `/private/tmp/component-soundness-benchmark-{unpatched,first-set,01-03-only,combined}.log`. The full-stack run earlier the same day took 8m30s for Component_Soundness, 29 seconds longer than its repeat. The spread among these four variants is 18 seconds. These measurements give no evidence of a substantial patch-induced slowdown in Component_Soundness; they are single runs, so the small differences should not be treated as performance effects. The larger 18m39s versus 25m51s comparison concerns **Hypercall_Soundness**, which this variant experiment did not compare across patch variants. During restoration of the combined-patch session heaps, `Hypercall_Soundness` passed again in 19m19s elapsed and 1h06m32s CPU, versus 25m51s elapsed and 1h18m58s CPU in the first combined-patch build. Thus the same source and patches produced substantially different timings in different build contexts; the first run alone cannot establish a patch-induced slowdown.

## 11 — remove reflexive residual flex-flex pairs

**Decision (2026-12-01): accepted for adoption.** [Patch 11](11-thm-flexflex-trivial.patch) is the pinned upstream patch, copied without changes.

**Visible change.** `Thm.flexflex_rule` returns its input unchanged when `Unify.smash_unifiers` produces an empty substitution. The shortcut now also requires that no residual pair has alpha-equivalent sides. If such a pair is present, the existing normalization branch removes it. The patch does not change the theorem proposition or which substitutions count as unifiers.

**Witness.** The upstream `Unpatched_11_Thm_Flexflex_Trivial` regression uses `Thm.instantiate_beta` to produce a theorem with the residual pair `(True, True)`. The old `flexflex_rule` leaves that pair in place, so `Thm.plain_prop_of` rejects the theorem. With the patch, the reflexive pair is removed. The authors also deliberately create reflexive pairs in their differential test corpus; neither example establishes the frequency of this case in ordinary proofs.

**Why it could arise.** The theorem-instantiation code transforms residual pairs and explicitly leaves the result unnormalized. Subsequent proof finishing calls `flexflex_rule`, so an instantiation that makes a pair reflexive can reach this path without a hand-written unusual goal. No naturally occurring failure was identified in the reviewed upstream material.

**Verification and status.** The upstream patch passes a zero-fuzz dry run against pristine Isabelle2026 and the current `/Applications/Isabelle2025-2-patched.app` source. It has not been installed in either app or build tested locally. The 01–03 build and timing results above do not validate patch 11.
