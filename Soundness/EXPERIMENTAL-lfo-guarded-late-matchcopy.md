# Experimental guarded late assignment for LFO resolution

This patch restores the older `matchcopy` search order, keeps patch 05's
η-expansion in `MATCH`, and rejects a proposed final binding if its right-hand
side reaches the bound variable through the proposed environment. It applies
on top of the Isabelle2026 LFO source plus the accepted soundness patches. It
is **an experiment, not a replacement for patch 04 in the standalone
soundness patch stack**. The older algorithm simplifies some equations before
the head variable is bound. The late occurs check rejects the known cyclic
case, but it does not by itself prove that all such simplification is sound.
With the LFO architecture, `thm.ML` separately checks acyclicity, types,
residual equations, and every original equation before returning a resolvent.

On the isolated HOL-only Hermite problem, 32,000 unifiers took 2.153 seconds
with the older matcher and 30.299 seconds with patch 04. The full captured
resolution step took 2.740 seconds with guarded late assignment on the old
theorem kernel and 14.942 seconds with guarded late assignment plus LFO
checking and per-candidate normalization memoization. The current LFO matcher
with patch 04 exceeded 60 seconds. Its first 500 candidates took 6.004 seconds
to check; guarded late assignment reduced that to 0.248 seconds.

The disposable Isabelle2026 copies passed Pure, HOL, the full captured Hermite
replay, and `Unify_Cycle_Regression`. The LFO copy also passed
`Lifted_FO_Kernel_Test`, `Lifted_FO_Kernel_Test_HOL`,
`Completeness_Regression`, and `Hermite_Resolution_Regression`.
`Baseline_Regression` is expected to fail on any of these patched systems:
it asserts that the completeness examples remain unprovable.

Before using this candidate in a release patch, audit the late-assignment
algorithm beyond the known cyclic example and run broader builds. Its
soundness argument must rely explicitly on the LFO kernel's candidate checker,
or a separate proof must justify it for all callers of `Unify.unifiers`.
