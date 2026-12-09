# Open investigations

- Investigate incompleteness in Isabelle's linear arithmetic decision procedures. Identify concrete missed proofs, locate the decision paths responsible, and assess possible fixes. Do this after the current review of unification patches 01–03.

## Lifted first-order kernel: later on 8 December 2026

1. Run paired performance comparisons of unpatched Isabelle2026 and the current checked-candidate patch (`0223ef5`), using identical build settings and thread counts. Include HOL, HOL-Library, and HOL-Analysis; retain the per-session timing data.
2. Broaden correctness testing, including a build of No_Siegel with the current patch.
3. If those checks pass, port the patch to the then-current Isabelle Mercurial revision. Save a separate patch file against that exact revision, record its revision identifier, and check that the patch applies and builds.

## Hermite resolution regression, 9 December 2026

See [the HOL-only regression and investigation](HERMITE_RESOLUTION_PERFORMANCE.md).
Patch 04's early-assignment `matchcopy` rewrite raises the full captured
resolution time from about 2.7 to 31 seconds even before the LFO verifier.
The separate verifier memoization patch is a measured improvement, but the
full checked-resolution step still exceeds 60 seconds. Find a sound search
improvement, then run broader build and performance tests.
