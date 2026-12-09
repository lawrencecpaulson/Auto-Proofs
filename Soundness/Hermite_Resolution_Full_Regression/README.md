# Full captured Hermite resolution benchmark

This HOL-only session replays the two propositions and `forw_subst` resolution
step captured at AFP `Hermite/Hermite.thy:1413`. Domain-specific constants are
replaced with free symbols and the AFP vector types are represented by
function types, so the session needs neither Hermite nor HOL-Analysis.
`Hermite_Resolution_Full_Regression.ML` contains mechanically captured term
data; its long lines preserve the original term structure.

From `Auto-Proofs`, run with the Isabelle copy under test:

```sh
isabelle build -d Soundness/Hermite_Resolution_Full_Regression Hermite_Resolution_Full_Regression
isabelle build_log -H Warning Hermite_Resolution_Full_Regression
```

The ML command attempts the resolution step with a 60-second limit and emits
`HERMITE-HOL result elapsed=...`, `HERMITE-HOL timeout elapsed=...`, or
`HERMITE-HOL no result elapsed=...`. A timeout is reported as a benchmark
outcome and does not fail the session. For a quick correctness and timing check,
use the smaller sibling `Hermite_Resolution_Regression` session.
