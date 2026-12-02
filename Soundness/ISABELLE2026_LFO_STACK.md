# Isabelle2026 with the lifted first-order kernel

The separate installation is `/Applications/Isabelle2026-LFO-patched.app`. It was copied from the pristine `/Users/lawrpau/Downloads/Isabelle2026.app`, release ID `096842708b28`. Its `etc/ISABELLE_IDENTIFIER` is `Isabelle2026-LFO-patched`, so it does not reuse the heaps of `/Applications/Isabelle2026.app`. The six changed Pure source files are reproduced by `isabelle2026-lfo-combined.patch`, applied with `patch -p1` at the app root. The patch applies to pristine Isabelle2026 with `--fuzz=0`.

The combined patch contains accepted patches 01, 02, 03, 04, 05, 07, 08 and 11, then the supplied lifted-first-order-kernel patch. It excludes rejected patch 09 and all linear-arithmetic changes. The source patches are in this `Soundness` directory and `lifted-fo-kernel/`.

Three integration changes were needed:

1. The lifted first-order unifier defers self-occurrences to `Unify.unifiers` instead of claiming a clash. This preserves patch 01's solutions where a flexible head erases an occurrence.
2. The new `Thm.flexflex_rule` uses the derivation path to remove reflexive residual pairs even when the substitution is empty, preserving patch 11.
3. `Thm.derive_hook` is a private ordinary ML reference (`Unsynchronized.ref`, Isabelle ML’s exposed name for the Standard ML reference constructor). `Thm.install_derive_hook` explicitly checks for `NONE` before the sole assignment during Pure loading; later attempts fail. The original hook-mutating test therefore needs adjustment, although the test is not part of normal operation.

## Verification

- Combined patch dry run against pristine Isabelle2026: passed, zero fuzz.
- Installed source comparison against assembled sources: passed.
- Pure and HOL images in the separate installation: rebuilt successfully with `Unsynchronized.ref` on 2026-12-02.
- On 2026-12-02, `Completeness_Regression` passed the three 01–03 witnesses. The lifted-kernel HOL examples (`Test_HOL`), the trusted-core tests (`Test_Results` and the first ML block of `Test_Trusted`), and an adapted patch 11 witness all passed. The second `Test_Trusted` block deliberately mutates `derive_hook`; it is incompatible with this installation's one-shot private hook and was excluded.
- The upstream 04, 05, 07, and 08 proofs of `False` all failed at their offending resolution steps, both before and after the ref change. Both 07 cases were checked separately. The upstream 05 test's assertion that generated states are ill-typed failed, while its adapted assertion that all generated states are well-typed passed.
- Focused logs are `/private/tmp/isabelle2026-lfo-focused-positive.log`, `/private/tmp/isabelle2026-lfo-focused-core.log`, and `/private/tmp/isabelle2026-lfo-issue-*.log`. The temporary upstream-derived test sessions are under `/private/tmp/isabelle2026-lfo-issue-regressions/`.

The permanent `Hook_Once_Regression` session passed: a second installation raises `Fail`, then a proof requiring the existing derivation callback still succeeds. Its build log is `/private/tmp/isabelle2026-lfo-hook-once-regression.log`. The rebuilt Pure/HOL log is `/private/tmp/isabelle2026-lfo-ref-pure-hol.log`; the other focused sessions were rerun in `/private/tmp/isabelle2026-lfo-ref-focused.log`. The soundness checks after the ref change are in `/private/tmp/isabelle2026-lfo-ref-issue-*.log`.

## Queued benchmark

The one-off macOS job `org.local.isabelle2026-lfo-nie-benchmark-20261202` waits until 21:00 GMT on 2026-12-02 and ten idle minutes, then runs `benchmark-nie-10-lfo.sh`. The script requires the prebuilt HOL image and does not force a rebuild. It builds the ten separate NICE sessions with the new installation and records a log under `/private/tmp/isabelle2026-lfo-nie-benchmark/`; it excludes `NICE_All`. The NICE checkout currently defaults to Isabelle2025-2 and its Makefile rejects other version names, so the benchmark script calls the Isabelle2026 binary directly. Dependency or theory compatibility with Isabelle2026 must be checked as part of that later benchmark. Do not interpret a comparison against the prior Isabelle2025-2 timings as an isolated kernel-patch effect.

The previous ten-session timings are retained in `completeness-patches-01-03-11.md` and copied into each new benchmark manifest: MRS 2m56s, Data_Model 2m44s, Abstract_Machine 2m34s, Hardware_Abstraction_Layer 6m00s, Component_Soundness 8m30s, Hypercall_Transitions 3m00s, Hypercall_Soundness 25m51s, Hypercall_Security 1m57s, Invariant_Checks 10m11s, and Layer0 24m25s. The previous total was 1h35m21s, including Pure, HOL, and AutoCorrode.
