# Cyclic higher-order unifier regression

This HOL-only session checks the failed `rule refl` step from upstream
`Unpatched_04_Unify_Cyclic.thy`. The vulnerable pre-04 unifier accepts that
step and the session fails at `fails`. Patch 04 and the guarded late-assignment
experiment both reject it, so the session succeeds. The example needs no AFP
or HOL-Analysis image.

From `Auto-Proofs`, run:

```sh
isabelle build -d Soundness/Unify_Cycle_Regression Unify_Cycle_Regression
```

Use the Isabelle copy under test.
The `False_aux` theorem is valid; the attempted proof of `False` is closed with
`oops` after checking that its unsound resolution step is unavailable.
