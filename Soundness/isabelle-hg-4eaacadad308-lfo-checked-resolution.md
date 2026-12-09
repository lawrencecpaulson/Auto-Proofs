# Checked-resolution patch for Isabelle Mercurial tip

Base: Isabelle Mercurial changeset `4eaacadad3080f2a066b13c28fc3374d991a0b2e` (default branch, tip when queried on 8 December 2026).

Patch: `isabelle-hg-4eaacadad308-lfo-checked-resolution.patch`.

The patch ports the current lifted first-order kernel and checked higher-order resolution candidates from the Isabelle2026 development. It contains the soundness and completeness changes accepted for that development (01, 02, 03, 04, 05, 07, 08, 11) where they are not already present upstream. It excludes rejected patch 09 and all linear-arithmetic changes. Upstream's `Pure_Deriv` proof representation, reorganized `ROOT.ML` bootstrap, and revised higher-order matching implementation are retained.

Apply from the root of a checkout at the exact base revision:

```
patch -p1 --fuzz=0 -i /path/to/isabelle-hg-4eaacadad308-lfo-checked-resolution.patch
```

Verification performed here: the patch applied with `--fuzz=0` to fresh copies of the four existing affected files fetched from the exact Mercurial revision, adding two new files. All six resulting files matched the ported sources byte for byte. Pure, HOL, and broader sessions have **not** been built at this revision. The earlier Isabelle2026 checked-candidate build passed Pure and HOL, while its limited-thread No_Siegel build timed out in AFP's `Smith_Normal_Form.Diagonal_To_Smith` after 57m45s; this port is therefore for testing, not yet validated for release.

## Performance follow-up, 9 December 2026

[The Hermite investigation](HERMITE_RESOLUTION_PERFORMANCE.md) supplies a
HOL-only regression and a supplemental verifier memoization patch. The
supplemental patch applies with zero fuzz to this port's resulting `thm.ML`;
the Mercurial port itself has not been built with that patch yet.
