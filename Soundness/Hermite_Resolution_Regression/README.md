# Hermite resolution regression

This HOL-only test reduces the slow `finally` step at AFP
`Hermite/Hermite.thy:1413` to eight locally fixed Boolean symbols. It checks
that `forw_subst` resolves an equality and a nonzero fact, and prints the time
for that resolution step. It has no HOL-Analysis dependency.

Run `isabelle build -d Soundness/Hermite_Resolution_Regression Hermite_Resolution_Regression`
from the `Auto-Proofs` directory. The [full captured replay](../Hermite_Resolution_Full_Regression/)
records the slower case. See
[the investigation](../HERMITE_RESOLUTION_PERFORMANCE.md) for the measured
patch variants and remaining performance issue.
