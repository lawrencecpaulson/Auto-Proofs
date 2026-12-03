# Combined linear arithmetic patch test

Apply `isabelle2026-linear-arith-reconstruction.patch` and then
`isabelle2026-linarith-disequality-cap.patch` to the Isabelle2026 sources.
The second patch searches disequality splits as needed: it tries linear
arithmetic before each split, chooses a disequality related to the active
inequalities, and limits the total split search. At the default setting
`linarith_neq_limit = 9`, it permits at most 511 split nodes. It does not
discard all disequalities merely because more than nine occur. When basic
reconstruction does not yield `False`, it tries a final simplifier pass using
the caller's simpset, with linear arithmetic disabled during that pass.
Failed reconstruction leaves the method able to fail without a
theorem-composition exception.

The focused session checks limits 0 and 1, duplicate premises, preprocessing,
the negation of a conclusion, natural numbers, and a 12-way natural-number
case. It also checks a closed rational equality proved directly by `linarith`
through the final simplifier pass.
These are regression checks, not examples of a legacy proof made shorter:
the unpatched Isabelle2026 system also proves the 12-way case.

To rebuild the combined test set, set `ISABELLE_APP` to a copy of Isabelle2026
containing both patches and run `./run-linear-arith-combined.sh`. The script
checks the patch signatures and builds sessions in sequence. It writes build
output to `/private/tmp/linear-arith-combined-logs`. The patched Isabelle
copy should use its own `ISABELLE_IDENTIFIER` and heaps.

The final patch was checked on 3 December 2026 by building HOL,
`HOL-Library`, `HOL-ex`, `HOL-Analysis`, `HOL-Probability`, the focused
regression, and AFP sessions `Universal_Turing_Machine` and `Busy_Beaver`.
These builds passed. A temporary copy of AFP `S_Finite_Measure_Monad` also
built with `Query.thy` line 275 changed to
`by (simp only: twoUs_prob2 twoUs_prob1; linarith)`. The same line with only
`by linarith` did not pass. The final simplifier pass makes the rational
reconstruction work, but the two probability facts are still needed. The AFP
checkout was not changed.
