# Full Hermite Isar calculation regression

This HOL-only theory reproduces the `also have ... finally show` step at AFP
`Hermite/Hermite.thy:1413`. The equality and nonzero propositions are the
captured facts. Hermite-specific constants are represented by fixed operators,
and vector types by function types, so the session needs neither Hermite nor
HOL-Analysis. The abbreviations improve readability while expanding to the
captured term structure used by unification.

From `Auto-Proofs`, build with the Isabelle copy under test:

```sh
isabelle build -d Soundness/Hermite_Resolution_Full_Regression Hermite_Resolution_Full_Regression
```

The proof uses the Isar calculation machinery and is therefore suited to
testing changes to `also have` and `finally`, including the order in which
facts are resolved against a transitivity rule. On the guarded late-assignment
LFO image it took about 14 seconds; the session timeout is 90 seconds. The former ML replay
reported a timeout as a benchmark result, whereas this Isar session fails if
the timeout is reached. The smaller sibling
`Hermite_Resolution_Regression` remains useful for a quick check.
