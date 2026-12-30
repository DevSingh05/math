# A lower bound of 12.1875 for the growth rate of 35142-avoiding permutations

Dev Pratap Singh · Second edition · 30 December 2026

The nth root of the number of length-n permutations avoiding 35142 tends to a limit of at least 195/16. Complementation gives the same result for 31524. This raises the [first edition's bound](https://github.com/DevSingh05/math/blob/10cf825aa8ca26273d529eb472fb5683c71527a2/growth-35142/Frontier.pdf) by 7/16.

## How a row is used

The table keeps some of the possible states of the insertion encoding. Each row has an integer potential. If the ordinary successor of a move is absent, we may use a row of the same width that imposes stronger constraints. Even if several rows qualify, the move has only one successor. The proof in Frontier.tex explains why the resulting paths inject into avoiders.

## Checking the certificate

Download both Verify.cpp and Potentials.txt. In their directory run the following with a C++17 compiler supporting unsigned 128-bit arithmetic, such as GCC or Clang on a 64-bit machine.

    c++ -std=c++17 -O3 Verify.cpp -o verify
    ./verify < Potentials.txt

Expected output

    States 301459 width 26 root 100000000000000
    Moves 18594367 retained 12618808
    Minimum scaled slack 256039
    PASS

The SHA-256 digest of Potentials.txt is 08dbf712c6a5e02f3a73d44f76871ad272df03bf57278dc7a88cab1170e6c09b. The first line gives the row count. Each following line gives the potential, width and pairs of threshold and mask for the positive interior indices, all in decimal. The checker reconstructs the transitions using integers. It tests every row, including any unreachable ones.

## Formal scope

Use Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. From a checkout of that revision with dependencies present, run

    lake env lean /path/to/Cover.lean

CoverGrowth.lower and CoverGrowth.uniformBound prove the abstract path estimate from the matrix inequality. CoverGrowth.comparison checks the two improvements. Only propext, Classical.choice and Quot.sound occur in the axiom reports. The finite table check is in C++. The correspondence with permutations and the limit argument are in the paper.

Frontier.tex builds in three passes of pdfLaTeX in a fresh directory.
