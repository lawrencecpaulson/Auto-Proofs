# Isabelle2026 linear arithmetic reconstruction

`isabelle2026-linear-arith-reconstruction.patch` addresses the warning
“Linear arithmetic should have refuted the assumptions but failed to.”
The arithmetic search has found a contradiction, but reconstruction may leave
an evidently false comparison whose products the restricted simplifier cannot
rearrange. The arithmetic attempt then fails to close its goal.

The patch shares the proof-producing polynomial conversion used by `algebra`
with linear arithmetic. It loads the conversion core and declares its
semiring and ring rules in `Power`, and lets the later algebra method use the
same rules. For a reconstructed comparison, the client expands `Suc`, cancels
numerical field divisors in either multiplication order, normalizes each
remaining quotient's numerator and denominator, and then normalizes both
sides while keeping quotients as atoms. The existing restricted simplifier
runs once. If the comparison does not reduce to `False`, the original warning
and its exact wording remain.

The two divisor-cancellation rules cover both multiplication orders found in
reconstructed comparisons. They are checked field equalities. They run before
polynomial normalization so that the restricted simplifier can use the
remaining numerical division.

## Division regressions

An earlier version replaced `e / 2` with `e * inverse 2`. The polynomial
normalizer treated `inverse 2` as an independent atom, and the proof of
`e / 2 + e / 2 = e` failed. Merely retaining division made that identity
succeed but left nine reconstruction warnings in the Roth example, where two
quotient numerators differed only by multiplication order.

Normalizing inside each quotient makes the Roth quotients identical while
leaving `e / 2` available to the restricted simplifier. Both regressions are
included in the patched `HOL/ex/Arith_Examples.thy`.

## Checks (1 December 2026)

- The patched HOL image built with zero reconstruction warnings. Stock HOL had
  16 such warnings: one in `Int`, four in `Parity`, five in `Power`, and six in
  `Euclidean_Rings`.
- The focused `Arith_Examples` session passed with both division regressions.
  The separate `Linear_Arith_Division_Regression` session also passed.
- A sequential build completed 33 Isabelle library and AFP sessions in
  37m15s, with no proof failures or reconstruction warnings. All 22 selected
  sessions passed: `HOL-Analysis`, `HOL-Probability`,
  `HOL-Complex_Analysis`, `HOL-Computational_Algebra`, `HOL-Number_Theory`,
  `HOL-Combinatorics`, `HOL-Hahn_Banach`, `Pell`,
  `Lower_Bound_Certificates_Planning`, `Projected_Gradient_Descent`,
  `Schwartz_Zippel`, `Continued_Fractions`, `Hermite_Lindemann`,
  `Diophantine_Universal_Pairs`, `Berlekamp_Zassenhaus`,
  `Linear_Inequalities`, `Green`, `Amicable_Numbers`,
  `Hidden_Number_Problem`, `Dynamic_Tables`, `Extreme_Value_Theory`, and
  `Zeta_5_Irrational`.
- A separate identity-conversion probe for the Roth example emitted the
  unchanged original warning nine times. Thus unresolved reconstruction still
  reports the warning.
- `git apply --check --whitespace=error` passes against the unmodified
  Isabelle2026 source.

The `afp/release` copy used for testing has compatibility edits to references
to the old qualified name of `semiring_normalization_rules` in
`Diophantine_Universal_Pairs`, `Green`, and `Amicable_Numbers`. They are
separate from the Isabelle source patch. `Arith_Examples` was built
separately. The later `HOL-ex` attempt and its `SOS` regression are described
below.

## SOS certificate regression (2 December 2026)

A full `HOL-ex` run exposed a regression in `SOS_Cert`: certificate replay
failed at the comparison `c * (2 * a + b)^3 / 27 ≤ x`. The polynomial
conversion raised `CTERM ("Type not of sort numeral", ...)` on the cubic
expression, leaving a comparison that the certificate rules could not use.
A small probe showed that `(a+b)^2` and an explicit product
`(a+b) * (a+b)^2` normalized, while `(a+b)^3` did not.

The cause was an early certified type, not the numeral parser. The core's
`num_conv` uses the static antiquotation `\<^ctyp>\<open>nat\<close>` when it calls
`Numeral.mk_cnumber`. Originally, this ML code was compiled near line 308 of
`Num.thy`, before `semiring_numeral` was declared a subclass of `numeral`
near line 548. Thus the captured `nat` type was certified in a theory where
`nat` did not yet have sort `numeral`. `mk_cnumber` treats 0 and 1 specially,
but for 2 or greater it instantiates the overloaded `numeral` constant,
which fails the sort check on that early certified type. In the polynomial
power conversion, exponent 2 requests 1, while exponent 3 requests 2;
this exactly matches the observed boundary. Monomial powers take a separate
conversion path and were unaffected in the probe.

Loading the core in `Power`, after the class relation is established, gives
`num_conv` a certified `nat` type with the required sort. The patched HOL
image, a focused cubic-normalization session, and a focused session
containing the original `SOS_Cert` theory all built successfully. The latter
uses the original certificate examples and SOS implementation, without
building the rest of `HOL-Library`. An attempted full library build was
stopped after the focused tests were available; `RBT_Impl` took 107 seconds
but completed, so it was not nonterminating.
