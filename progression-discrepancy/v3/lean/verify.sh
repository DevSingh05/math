#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -z "${MATHLIB_PROJECT:-}" ] || [ ! -d "$MATHLIB_PROJECT/.lake/packages/mathlib/.lake/build/lib/lean" ]; then
  echo "Set MATHLIB_PROJECT to an absolute project path with the Mathlib dependency already built." >&2
  exit 2
fi
build="$(mktemp -d "$PWD/build.XXXXXXXX")"
printf 'Fresh build in %s\n' "$build"
LEAN_PATH="$build:$(printf '%s:' "$MATHLIB_PROJECT"/.lake/packages/*/.lake/build/lib/lean)"
export LEAN_PATH
lean +leanprover/lean4:v4.33.1 --version > "$build/version.txt"
cat "$build/version.txt"
check_module() {
  name="$1"
  file="$2/$name.lean"
  printf 'Checking %s\n' "$name"
  if ! lean +leanprover/lean4:v4.33.1 -j2 -R "$2" -o "$build/$name.olean" "$file" > "$build/$name.log" 2>&1; then
    cat "$build/$name.log"
    exit 1
  fi
  if grep -E 'warning:|error[:(]|sorryAx' "$build/$name.log"; then
    exit 1
  fi
}
for name in Repeat Slice Keep Lanes Weighted Shadow AllProducts FourthPower Padding Chords
do
  check_module "$name" ../../lean
done
for name in ChargeWeights ChargeBounds ChargeCount ChargeDigits ChargeTernary ChargeStrip ChargeAverage Charge Collisions ResidueEdit Trace Gap Profile Nonmultiples ThirdAudit
do
  check_module "$name" .
done
count=$(grep -c -E "depends on axioms|does not depend on any axioms" "$build/ThirdAudit.log")
printf 'Axiom reports: %s\n' "$count"
test "$count" -eq 74
grep '^ChargeWeights.exact_margin' "$build/ThirdAudit.log"
