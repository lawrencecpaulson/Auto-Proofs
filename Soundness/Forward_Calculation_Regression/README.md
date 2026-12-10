# Forward calculation regression

This HOL-only session checks `Drule.multi_resolve_prefer_rigid` in
`isabelle2026-calculation-prefer-rigid.patch`. Both supplied facts have premises,
and the ML check confirms that resolving the rigid first premise before the
schematic-predicate second premise preserves both fact premises. The Isar proofs
check an equality-first calculation with and without premises on the facts.

From `Auto-Proofs`, build with a patched Isabelle2026 copy:

```sh
isabelle build -d Soundness/Forward_Calculation_Regression Forward_Calculation_Regression
```
