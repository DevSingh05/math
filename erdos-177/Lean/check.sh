#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
log=$(mktemp)
trap 'rm -f "$log"' EXIT
for source in Local.lean Defects.lean Pruning.lean Refine.lean Dyadic.lean; do
  printf '\nChecking %s\n' "$source"
  lean "$source" 2>&1 | tee "$log"
  if grep -Eiq 'sorryAx|declared axiom|declaration uses .sorry.|ofReduceBool|ofReduceNat' "$log"; then
    exit 1
  fi
  expected=$(grep -c '^#print axioms' "$source")
  found=$(grep -Ec 'depends on axioms|does not depend on any axioms' "$log")
  test "$expected" = "$found"
done
