# A lower bound of 11.25 for the growth rate of 25314-avoiding permutations

Dev Pratap Singh · 30 December 2026

Count permutations of length n that contain no subsequence with relative order 25314. The limit of the nth roots of these counts is at least 45/4. Reversal gives the same result for 41352. The improvement over [Zachary Frazier, Theorem 1.1, equation (1.5)](https://hexagonmath.org/pdf/2612.02247v1#page=5) is exactly 0.243697478992. Both results are unconditional.

The construction reveals entries in order of value. It keeps track of at most nineteen open slots at the left and sets aside some slots on the right. There is no fixed bound on the number set aside. Each can eventually hold an arbitrary permutation of one to four entries. The paper proves that these completions preserve avoidance and that the total weight of paths supplies a lower bound for a tail of the counting series.

## Reproducing the certificate

Use a C++17 compiler with unsigned 128-bit integer support, such as Clang or GCC on a 64-bit target. Run these commands from the directory containing the source.

    c++ -O3 -std=c++17 Check25314.cpp -o check25314
    ./check25314

The program takes no arguments or input files. On an arm64 machine using Apple Clang 21 the run took about 12 seconds and used about 307 MiB of resident memory. The expected output is

    States 652668 edges 20342293
    By exponent 15679911 3090905 1271494 299983
    v443 min 66880 max 37151398558534844
    Root 280145600665 -> 280622311477 violations 0
    PASS

Each edge represents one move. The four counts group the edges by the number of newly deferred slots, from zero to three. The program reconstructs the graph and iterates the integer recurrence in Section 5. It checks that no coordinate decreases on the 444th update and that the initial state's coordinate before this update is positive. This establishes the finite vector inequality used in the proof. The combinatorial justification of the state transitions and the counting argument are in the paper.

## Building the paper

The source uses the AMS article class and Latin Modern fonts. To build in a fresh directory, run

    mkdir build
    cd build
    pdflatex -no-shell-escape -halt-on-error ../Growth.tex
    pdflatex -no-shell-escape -halt-on-error ../Growth.tex
    pdflatex -no-shell-escape -halt-on-error ../Growth.tex

## Formal scope

Prefix.lean uses Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. From a checkout of that revision with its dependencies available, run

    lake env lean /path/to/Prefix.lean

PrefixGrowth.lower and PrefixGrowth.uniformBound prove the implication from a rational matrix inequality to a positive uniform lower bound for the rescaled path sums. They assume nonnegative entries, a bounded vector with positive root coordinate and the componentwise inequality. PrefixGrowth.completion and PrefixGrowth.comparison verify the two numerical comparisons. Only propext, Classical.choice and Quot.sound appear in the axiom reports.

The formal proof does not construct the graph, check the integer iteration, verify the injection or deduce the Stanley–Wilf limit. Those steps use the separate certificate and the argument in the paper.
