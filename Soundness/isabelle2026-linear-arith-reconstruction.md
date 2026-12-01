# Isabelle2026 linear arithmetic reconstruction

`isabelle2026-linear-arith-reconstruction.patch` addresses the warning
“Linear arithmetic should have refuted the assumptions but failed to.”
At that point the arithmetic search has found a contradiction, but proof
reconstruction can leave a false comparison whose products the restricted
simplifier cannot rearrange. That arithmetic attempt then fails to close its
goal, although a surrounding proof script can still succeed by another path.

The patch shares the proof-producing polynomial conversion used by `algebra`
with linear arithmetic. It loads the conversion core in `Num`, declares its
semiring and ring rules in `Power`, and lets the later algebra method use the
same rules. For a reconstructed comparison, the arithmetic client first
expands `Suc`, cancels numerical field divisors in either multiplication
order, converts remaining division to multiplication by an inverse, and
normalizes both sides. The existing restricted simplifier then runs once.
If the comparison still does not reduce to `False`, the original diagnostic
and its exact warning text remain in place.

The two divisor-cancellation rules cover both product orders that occur in
the generated comparisons. They are checked field equalities; their
orientation matters because division conversion would otherwise hide the
cancellation from the restricted simplifier.

## Open regression (1 December 2026)

The committed patch fails `Linear_Arith_Division_Regression`, while stock
Isabelle2026 proves it. Conversion of `e / 2` to `e * inverse 2` before
polynomial normalization causes the failure. An experimental change that
leaves remaining division intact passes this regression and
`Extreme_Value_Theory`, but causes nine reconstruction warnings in
`linarith_roth_division`. That change is in the isolated source clone only;
the committed patch has not been updated. The patch needs a reconstruction
rule that handles both examples before upstream use.

## Checks (1 December 2026)

- Built HOL in an isolated Isabelle2026 source clone. Stock HOL recorded 16
  reconstruction warnings (`Int` 1, `Parity` 4, `Power` 5, and
  `Euclidean_Rings` 6); the final patch recorded zero.
- Built `HOL-Analysis`, `HOL-Probability`, `HOL-Complex_Analysis`,
  `HOL-Computational_Algebra`, `HOL-Number_Theory`, `HOL-Combinatorics`,
  and `HOL-Hahn_Banach` with one session worker. All passed with zero
  reconstruction warnings.
- Built unchanged local copies of `Arith_Examples`, `PresburgerEx`, and
  `Simproc_Tests` as a focused session. This includes the named
  `linarith_roth_division` regression in `Arith_Examples`. The focused
  Analysis probe also passed, including the two `min` inequalities that
  failed in an earlier one-pass experiment.
- Built AFP `Pell`, `Lower_Bound_Certificates_Planning`, and
  `Projected_Gradient_Descent` from `afp/devel`. All passed with zero
  reconstruction warnings.
- Built `Schwartz_Zippel`, `Continued_Fractions`, `Hermite_Lindemann`,
  `Diophantine_Universal_Pairs`, `Berlekamp_Zassenhaus`, and
  `Linear_Inequalities` from `afp/release`, using one Isabelle worker.
  All passed with zero reconstruction warnings. The first
  `Diophantine_Universal_Pairs` run exposed two references to the old
  fully qualified name of `semiring_normalization_rules`; its release
  copy was edited to use `power2_eq_square` in `Eleven_Unknowns_Z.thy`
  and `power_mult` in `Bridge_Theorem_Imp.thy`, then rebuilt successfully.
  These AFP edits are separate from the Isabelle source patch.
- `Green` and `Amicable_Numbers` passed after replacing further references
  to the old fully qualified theorem name in their `afp/release` copies.
  `Hidden_Number_Problem` and `Dynamic_Tables` passed. The experimental
  division change passed `Extreme_Value_Theory` and `Zeta_5_Irrational`;
  these two results do not validate the committed patch.
- In a separate probe, replaced the normalizer with the identity conversion
  for the Roth division example. The proof completed and emitted the
  unchanged original warning nine times. This checks that an unresolved
  reconstruction still warns.
- A full `HOL-ex` run was stopped while its unrelated `SOS` theories were
  using the external `csdp` solver; the three arithmetic example theories
  above were built separately.
- `git apply --check --whitespace=error` succeeds against the unmodified
  Isabelle2026 source.

The earlier one-pass experiment failed four proofs in `HOL-Analysis`. Two
failures exposed the relevant order of rewrites: converting `x / numeral n`
to `x * inverse (numeral n)` before cancellation prevented the restricted
simplifier from closing comparisons involving `numeral n * (x / numeral n)`
and `(x / numeral n) * numeral n`. The final patch cancels these forms
before division conversion; the full Analysis build passes.
