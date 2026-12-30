# A lower bound of 11.67 for the growth rate of 25314-avoiding permutations

Dev Pratap Singh · Third edition · 30 December 2026

The Stanley–Wilf limit for the classical pattern 25314 is at least 1167/100. Reversing positions gives the same bound for 41352. The gain is 1/100 over the [second edition](https://github.com/DevSingh05/math/blob/de9a9acf46d77f3f4b99e22de7fee1d7d76808d4/growth-25314/v2/Growth.pdf) and 21/50 over the [first edition](https://github.com/DevSingh05/math/blob/e86729b62c093a10d2f270eefe5175c65e2a58ec/growth-25314/Growth.pdf).

The [paper](Growth.pdf) keeps the second edition’s insertion graph and allows fillings of arbitrary length in the deferred groups. Lemma 6 identifies which cuts survive inflation of a simple permutation. Proposition 7 gives the resulting generating functions. For the lower bound we use only simple quotients of size at most thirteen, iterate the scalar and marked equations for one hundred steps each and round down throughout.

## Reproducing the finite certificate

Use a 64-bit machine with about 2 GB of available memory and a C++17 compiler supporting unsigned 128-bit integers and `__builtin_ctz`, such as Clang or GCC. Run from the directory containing the source.

    c++ -std=c++17 -O3 CheckGroups.cpp -o verify
    ./verify

The program enumerates the simple avoiders, computes the seven lower weights in millionths from Proposition 8, constructs the graph and checks the componentwise comparison in Proposition 10. One run with Apple Clang 21 on arm64 took about 142 seconds. A successful run prints

    q[1] = 106778
    q[2] = 28490
    q[3] = 10521
    q[4] = 4585
    q[5] = 2205
    q[6] = 1131
    q[7] = 606
    States 3190578 edges 157522358
    Step 472 root 7697307105029 to 7699127950282 violations 0
    PASS

## Formal scope

[Marked.lean](Marked.lean) uses Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. From a checkout with dependencies installed, run

    lake env lean /path/to/Marked.lean

`MarkedGrowth.comparison` checks the three numerical improvements. `MarkedGrowth.lower` and `MarkedGrowth.uniformBound` derive the rational path estimate from the vector inequality and the stated positivity and boundedness hypotheses. The C++ program handles the finite certificate. The injection, generating functions and convergence argument are proved in the paper.

## Building the paper

Copy Growth.tex into a fresh directory and run the following command three times there.

    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode Growth.tex
