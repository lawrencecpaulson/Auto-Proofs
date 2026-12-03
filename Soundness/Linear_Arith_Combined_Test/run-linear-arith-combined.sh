#!/bin/bash
set -euo pipefail

app="${ISABELLE_APP:?Set ISABELLE_APP to the patched Isabelle2026 directory}"
resources="$app/Contents/Resources"
tests="$(cd "$(dirname "$0")" && pwd)"
logs=/private/tmp/linear-arith-combined-logs
mkdir -p "$logs"

if ! grep -q 'fun refute_items ctxt remaining' "$resources/src/Provers/Arith/fast_lin_arith.ML" ||
   ! grep -q 'fun set_normalizer conv' "$resources/src/Provers/Arith/fast_lin_arith.ML"; then
  echo 'The Isabelle copy does not contain both arithmetic patches.' >&2
  exit 1
fi

run_build() {
  local session="$1"
  shift
  echo "Starting $session at $(date)"
  "$app/bin/isabelle" build -v -j 1 "$@" "$session" 2>&1 | tee "$logs/$session.log"
}

run_build HOL -b
run_build Linear_Arith_Combined_Regression -d "$tests/Linear_Arith_Combined_Regression"
run_build HOL-ex
run_build HOL-Analysis
run_build HOL-Probability
run_build Zeta_5_Irrational -d /Users/lawrpau/isabelle/afp/release/thys

echo "All combined-patch builds completed at $(date). Logs: $logs"
