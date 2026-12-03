# Isabelle2025-2 with the lifted first-order kernel

The installed app is `/Applications/Isabelle2025-2-patched.app`. Its `etc/ISABELLE_IDENTIFIER` is `Isabelle2025-2-LFO-patched`, so it uses separate session images. The previous app is retained at `/private/tmp/Isabelle2025-2-patched-before-lfo.app` for rollback.

`isabelle2025-2-lfo-combined.patch` applies to the pristine `/Applications/Isabelle2025-2.app` with `patch -p1 --fuzz=0`. It includes accepted patches 01, 02, 03, 04, 05, 07, 08, and 11, together with the lifted first-order kernel and derived-resolution code. It excludes rejected patch 09 and both linear-arithmetic patches. The lifted-kernel port retains the three integration decisions recorded in `ISABELLE2026_LFO_STACK.md`: flexible self-occurrences defer to Huet unification, trivial flex-flex pairs are removed even for an empty substitution, and the derivation hook is an ordinary private ML reference installed once.

## Verification on 2026-12-02

- Combined patch dry run on pristine Isabelle2025-2: passed with zero fuzz.
- Pure and HOL: rebuilt successfully in a staged copy (`/private/tmp/isabelle2025-2-lfo-pure-hol.log`), then the images were copied to the app's separate user directory.
- `Completeness_Regression`, `Hook_Once_Regression`, and `Lifted_FO_Kernel_Test_HOL`: passed (`/private/tmp/isabelle2025-2-lfo-focused.log`).
- `Baseline_Regression`: its first negative assertion failed because `rule refl` now succeeds on that witness. This is expected after the completeness change; the test is not a passing regression for this stack.
- All ten separate NIE sessions passed on branch `unify` at `35bbb2ed2` with `quick_and_dirty` and four threads, excluding `NICE_All`. The script is `benchmark-nie-10-lfo-2025-2.sh`; the log and manifest are under `/private/tmp/isabelle2025-2-lfo-nie-benchmark/`.

| Session | Previous 2025-2 patched | New lifted-FO app |
| --- | ---: | ---: |
| MRS | 2m56s | 3m02s |
| Data_Model | 2m44s | 2m41s |
| Abstract_Machine | 2m34s | 2m41s |
| Hardware_Abstraction_Layer | 6m00s | 5m51s |
| Component_Soundness | 8m30s | 8m10s |
| Hypercall_Transitions | 3m00s | 2m59s |
| Hypercall_Soundness | 25m51s | 19m56s |
| Hypercall_Security | 1m57s | 1m51s |
| Invariant_Checks | 10m11s | 9m59s |
| Layer0 | 24m25s | 23m22s |
| **Ten-session sum** | **1h28m08s** | **1h20m32s** |

The new run took 1h25m02s overall, including AutoCorrode (3m47s). The previous overall run took 1h35m21s, including Pure, HOL, and AutoCorrode; these totals are not directly comparable because Pure and HOL were prebuilt for the new run. The ten-session sum was 7m36s lower, mostly from `Hypercall_Soundness` (5m55s). A single timing comparison does not isolate a kernel-patch effect from ordinary run variation.

The temporary staged build reported failures loading `libsha1.so` and used ML's slow SHA1 implementation. This did not prevent Pure, HOL, or the focused session builds. The NIE benchmark used the installed app path and passed.
