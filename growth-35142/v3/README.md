# A lower bound of 12.260699 for the growth rate of 35142-avoiding permutations

Dev Pratap Singh · Third edition · 30 December 2026

The nth root of the number of length-n permutations avoiding 35142 tends to a limit of at least 12260699/1000000. Complementation gives the same result for 31524. The [second edition](https://github.com/DevSingh05/math/blob/8ff3a6705fdd92da03397a43873890068ec32e3b/growth-35142/v2/Frontier.pdf) proved 195/16. The improvement is 73199/1000000.

## How a row is used

The table keeps some of the possible states of the insertion encoding. Each row has an integer potential. If the ordinary successor of a move is absent, we may use a row of the same width that imposes stronger constraints. Even if several rows qualify, the move has only one successor. The proof in Frontier.tex explains why the resulting paths inject into avoiders.

## Checking the certificate

Download both Verify.cpp and Potentials.txt. In their directory run the following with a C++17 compiler supporting unsigned 128-bit arithmetic, such as GCC or Clang on a 64-bit machine.

    c++ -std=c++17 -O3 Verify.cpp -o verify
    ./verify < Potentials.txt

Expected output

    States 674795 width 30 root 100000000000000000
    Moves 48020459 retained 35420618
    Minimum scaled slack 4077837469
    PASS

The SHA-256 digest of Potentials.txt is 3d9c6803c866d8fd28d91569b2b5ff3298d3db7a049012966634bca52875f2df. The first line gives the row count. Each row gives potential, width and number of positive-index pairs copied from the previous row of equal width. A change of width requires zero copied pairs. The remaining triples are the run length, threshold and decimal mask. The checker reconstructs the transitions using integers. It tests every row, including any unreachable ones.

## Formal scope

Use Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. From a checkout of that revision with dependencies present, run

    lake env lean /path/to/Cover.lean

CoverGrowth.lower and CoverGrowth.uniformBound prove the abstract path estimate from the matrix inequality. CoverGrowth.comparison checks the improvements over both earlier editions and Frazier’s bound. CoverGrowth.productLimits checks the comparison sizes. Only propext, Classical.choice and Quot.sound occur in the axiom reports. The finite table check is in C++. The correspondence with permutations and the limit argument are in the paper.

Frontier.tex builds in three passes of pdfLaTeX in a fresh directory.
