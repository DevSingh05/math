# A lower bound of 11.66 for the growth rate of 25314-avoiding permutations

Dev Pratap Singh · Second edition · 30 December 2026

The Stanley–Wilf limit for the classical pattern 25314 is at least 583/50. Reversing positions gives the same result for 41352. The increase over the [first edition](https://github.com/DevSingh05/math/blob/e86729b62c093a10d2f270eefe5175c65e2a58ec/growth-25314/Growth.pdf) is 41/100.

This edition fills groups of deferred slots together. Each group receives a permutation cut into nonempty pieces. The cuts must avoid separating the first two entries of a 312 occurrence from its last entry. The paper gives the additional condition on the original separators that makes these choices safe.

## Reproducing the finite certificate

Use a C++17 compiler on a 64-bit machine supporting unsigned 128-bit integers. Run from the directory containing the source.

    c++ -std=c++17 -O3 CheckGroups.cpp -o check
    ./check

Allow about 2 GB of available memory. The program enumerates the fillings through length eleven, constructs the graph and carries out 315 integer updates. Expected output

    q[1] = 106784
    q[2] = 28263
    q[3] = 10140
    q[4] = 4107
    q[5] = 1694
    q[6] = 657
    q[7] = 222
    States 3190578 edges 157522358
    Step 315 root 8722158186813 to 8732780157512 violations 0
    PASS

## Formal scope

Groups.lean uses Lean 4.34.1 with Mathlib at d13f23b723b8a846827a245b89c10fc7d3f11612. From a checkout with dependencies installed, run

    lake env lean /path/to/Groups.lean

GroupGrowth.completion checks the seven floors from the given count table. GroupGrowth.comparison checks the improvements. GroupGrowth.lower and GroupGrowth.uniformBound derive the rational path estimate from the vector inequality and the stated positivity and boundedness hypotheses. The only axioms reported are propext, Classical.choice and Quot.sound. Graph construction, filling counts and the actual vector iteration are checked by the C++ program. The injection and limit argument are in the paper.

Build Growth.tex with three passes of pdfLaTeX in a fresh directory.
