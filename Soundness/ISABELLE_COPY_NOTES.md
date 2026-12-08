# Testing a modified Isabelle copy on macOS

On 8 December 2026, a copied `Isabelle2026-LFO-patched.app` bundle under
`/private/tmp` was rejected by macOS: even `bin/isabelle version` exited with
status 137. The copied Isabelle `Contents/Resources` tree worked when moved to
an ordinary directory, `/private/tmp/Isabelle2026-resolution-experiment`.
For a future experiment, copy `Contents/Resources` directly into a fresh,
non-`.app` directory. There is no need to make another macOS application bundle
for command-line builds.

Give the copy its own `etc/ISABELLE_IDENTIFIER` and `ISABELLE_HOME_USER`
(in `etc/settings`) before building, so its heaps and logs cannot overwrite
those of an installed Isabelle. For example, this experiment set
`ISABELLE_HOME_USER` to `/private/tmp/Isabelle2026-resolution-experiment-user`.
Run builds using the copy's `bin/isabelle`. In a sandbox, the build's `sysctl`
probe may require an escalated command even when the sources and heaps are all
under `/private/tmp`.
