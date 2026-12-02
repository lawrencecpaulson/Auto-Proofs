# Isabelle2025-2 with the lifted first-order kernel

The installed app is `/Applications/Isabelle2025-2-patched.app`. Its `etc/ISABELLE_IDENTIFIER` is `Isabelle2025-2-LFO-patched`, so it uses separate session images. The previous app is retained at `/private/tmp/Isabelle2025-2-patched-before-lfo.app` for rollback.

`isabelle2025-2-lfo-combined.patch` applies to the pristine `/Applications/Isabelle2025-2.app` with `patch -p1 --fuzz=0`. It includes accepted patches 01, 02, 03, 04, 05, 07, 08, and 11, together with the lifted first-order kernel and derived-resolution code. It excludes rejected patch 09 and both linear-arithmetic patches. The lifted-kernel port retains the three integration decisions recorded in `ISABELLE2026_LFO_STACK.md`: flexible self-occurrences defer to Huet unification, trivial flex-flex pairs are removed even for an empty substitution, and the derivation hook is an ordinary private ML reference installed once.

## Verification on 2026-12-02

- Combined patch dry run on pristine Isabelle2025-2: passed with zero fuzz.
- Pure and HOL: rebuilt successfully in a staged copy (`/private/tmp/isabelle2025-2-lfo-pure-hol.log`).
- `Completeness_Regression`, `Hook_Once_Regression`, and `Lifted_FO_Kernel_Test_HOL`: passed (`/private/tmp/isabelle2025-2-lfo-focused.log`).
- `Baseline_Regression`: its first negative assertion failed because `rule refl` now succeeds on that witness. This is expected after the completeness change; the test is not a passing regression for this stack.
- The ten NIE sessions are being built separately on NIE branch `unify` at `35bbb2ed2` using `benchmark-nie-10-lfo-2025-2.sh`. The run log is `/private/tmp/isabelle2025-2-lfo-nie-benchmark/build.log`; `NICE_All` is excluded.

The temporary staged build reported failures loading `libsha1.so` and used ML's slow SHA1 implementation. This did not prevent the Pure, HOL, or focused session builds. The NIE benchmark uses the installed app path.
