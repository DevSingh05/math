#!/bin/sh
# Uses a fresh working directory and keeps every generated file there.
set -eu
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
  printf '%s\n' 'Use sh recheck-second.sh NEW_DIRECTORY [PRIMARY_CHECKS_DIRECTORY]' >&2
  exit 1
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
primary=$(CDPATH='' cd "${2:-$here}" && pwd)
mkdir "$1"
cd "$1"
python3 -B "$here/ComparePrefix.py" "$primary/OrbitPass.cpp" > BeforeOrbit.cpp
python3 -B "$primary/UniformCases.py" > cases.txt
"${CXX:-clang++}" -O3 -std=c++17 "$primary/OrbitPass.cpp" -o Original
"${CXX:-clang++}" -O3 -std=c++17 BeforeOrbit.cpp -o BeforeOrbit
"${CXX:-clang++}" -O3 -std=c++17 "$here/Second.cpp" -o Second
run_pair () {
    ./Original "$1" "$2" 8 < cases.txt > "orbits-$1 $2"
    ./BeforeOrbit "$1" "$2" 8 < cases.txt > "a$1.txt"
    ./Second "$1" "b$1.txt" "z$1.txt" > "degree$1.log"
}
run_pair 6 -16 &
job=$!
run_pair 10 16
wait "$job"
cat degree6.log degree10.log
python3 -B "$here/CompareAll.py" . . .
