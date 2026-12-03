#!/usr/bin/env bash
# Run the ten NICE sessions with the prebuilt Isabelle2025-2-LFO-patched HOL image.
set -euo pipefail

app=/Applications/Isabelle2025-2-patched.app
nie=/Users/lawrpau/NiceProof/src/AwsArgLlcrtNice/theories/isabelle
log_dir=${1:-/private/tmp/isabelle2025-2-lfo-nie-benchmark}
mkdir -p "$log_dir"

if pgrep -f 'isabelle.Isabelle_Tool build|/poly -q' >/dev/null; then
  printf 'Another Isabelle build is running; run this benchmark when it finishes.\n' >&2
  exit 1
fi
if ! find /Users/lawrpau/.isabelle/Isabelle2025-2-LFO-patched/heaps -type f -name HOL -print -quit 2>/dev/null | grep -q .; then
  printf 'No prebuilt HOL image found for Isabelle2025-2-LFO-patched.\n' >&2
  exit 1
fi

"$app/bin/isabelle" components -u "$nie/dependencies/afp/Word_Lib"
"$app/bin/isabelle" components -u "$nie/dependencies/afp/Isabelle_Lex-Yacc"
"$app/bin/isabelle" components -u "$nie/AutoCorrode/Fine_Grained_Timing_Panel"

printf 'App: %s\nNIE: %s\nStart: %s\n' "$app" "$nie" "$(date -u '+%Y-%m-%dT%H:%M:%SZ')" | tee "$log_dir/manifest.txt"
git -C "$nie" rev-parse HEAD | tee -a "$log_dir/manifest.txt"
cat >> "$log_dir/manifest.txt" <<'BASELINE'
Previous 2025-2 patched build (2026-11-30; quick_and_dirty; fresh, including Pure/HOL/AutoCorrode):
MRS 2m56s
Data_Model 2m44s
Abstract_Machine 2m34s
Hardware_Abstraction_Layer 6m00s
Component_Soundness 8m30s
Hypercall_Transitions 3m00s
Hypercall_Soundness 25m51s
Hypercall_Security 1m57s
Invariant_Checks 10m11s
Layer0 24m25s
Total 1h35m21s
BASELINE

"$app/bin/isabelle" build -b -v -j 1 -o quick_and_dirty -o threads=4 -d "$nie" \
  MRS Data_Model Abstract_Machine Hardware_Abstraction_Layer Component_Soundness \
  Hypercall_Transitions Hypercall_Soundness Hypercall_Security Invariant_Checks Layer0 \
  2>&1 | tee "$log_dir/build.log"
printf 'Finish: %s\n' "$(date -u '+%Y-%m-%dT%H:%M:%SZ')" | tee -a "$log_dir/manifest.txt"
