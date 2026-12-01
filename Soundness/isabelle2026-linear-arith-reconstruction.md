# Isabelle2026 linear arithmetic reconstruction

`isabelle2026-linear-arith-reconstruction.patch` addresses the warning
“Linear arithmetic should have refuted the assumptions but failed to.”
The arithmetic search has already found a contradiction at that point. Its
proof reconstruction is a theorem of a false comparison, but the restricted
simplifier does not always reduce differently arranged products to `False`.

The patch shares the proof-producing polynomial conversion used by `algebra`
with linear arithmetic. It loads the conversion core in `Num`, declares its
semiring and ring rules in `Power`, and lets the later algebra method use those
same rules. The arithmetic client expands `Suc` and division by checked
conversions, normalizes the two sides of an unresolved comparison, then runs
the existing restricted simplifier again. The first simplification remains in
place, so ordinary reconstruction does not pay for polynomial normalization.

## Checks (1 December 2026)

- Built HOL in an isolated Isabelle2026 source clone. The stock HOL image
  records 16 reconstruction warnings: `Int` 1, `Parity` 4, `Power` 5, and
  `Euclidean_Rings` 6. The patched image records 0.
- Built `HOL/ex/Arith_Examples.thy` in a small session against the patched
  image, including the named `linarith_roth_division` regression example from the Roth proof.
- The `roth_sum_cutoff_lower` proof step in `Det_Factor_Bounds.thy` had 14
  warnings in an earlier Roth build, all at one `linarith` command. A small
  reproduction of that step records 9 warnings with stock Isabelle2026 and 0
  with the patch. The full Roth session has not been rebuilt with this patch.
- Built `HOL-Analysis` and `HOL-Probability` with the patch in the isolated
  Isabelle2026 source clone. Both sessions passed.
- `git apply --check --whitespace=error` succeeds against the unmodified
  Isabelle2026 source.

An experiment that ran polynomial normalization before the first reconstruction
simplification failed four existing proofs in `HOL-Analysis`. Two short `min`
inequalities from those failures pass with stock Isabelle2026 but fail with
that replacement. Controlled fixed rewrites for field coefficients suffice in
focused probes, but do not cover these order arguments. The patch therefore
retains the original restricted simplification, followed by normalization
only when needed. An earlier version of the one-pass experiment also failed
an existing `by auto` in `HOL/Transcendental.thy:5622`. Polynomial
normalization alone does not reduce a false inequality to `False`; order
simplification is still needed.
