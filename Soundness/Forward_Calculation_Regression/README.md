# Forward calculation regression

This HOL-only session checks the `Drule.multi_resolve_forward` variant in
`isabelle2026-calculation-forward-resolution.patch`. The ML check resolves a
premise-bearing first fact and confirms that the second fact reaches the rule's
next premise. The Isar proof checks an equality-first calculation.

From `Auto-Proofs`, build with an Isabelle copy carrying the patch:

```sh
isabelle build -d Soundness/Forward_Calculation_Regression Forward_Calculation_Regression
```
