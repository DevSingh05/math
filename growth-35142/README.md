# A lower bound of 11.75 for the growth rate of 35142-avoiding permutations

Dev Pratap Singh · 30 December 2026

The number of length-n permutations avoiding 35142 has nth root tending to a limit of at least 47/4. Complementation preserves the counts and gives the same bound for 31524. The improvement over [Zachary Frazier, Theorem 1.1](https://hexagonmath.org/pdf/2612.02247v1#page=5) is exactly 0.244631070831.

This is a companion to the [paper on 25314](https://devsingh05.github.io/math/results/growth-25314/). The graph tracks increasing pairs and sets of slots that can complete a forbidden occurrence. When a pair reaches beyond the active slots, its right endpoint is kept at the boundary. The article proves the invariant and the weighted completion argument.

## Reproduction

Build and run in this directory with a C++17 compiler supporting unsigned 128-bit arithmetic, for example GCC or Clang on a 64-bit machine.

    c++ -O3 -std=c++17 Check35142.cpp -o check35142
    ./check35142

Expected output

    States 1166906 edges 33296196
    By exponent 18321011 6201914 4992556 3780715
    v289 min 160292 max 6058094364694109895
    Root 1038433883367 -> 1038591318609 violations 0
    PASS

The checker constructs all reachable states and counts parallel edges with multiplicity. The four exponents count moves deferring zero through three slots. The certificate is the comparison of two integer vectors on the last iteration. At the prescribed scale, every coordinate of the new vector must be at least the corresponding old one.

## Formal scope

Mask.lean uses Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. In a checkout of that revision with the dependencies available, run

    lake env lean /path/to/Mask.lean

MaskGrowth.completion and MaskGrowth.comparison check the arithmetic. MaskGrowth.lower and MaskGrowth.uniformBound derive the rational weighted path estimate from a nonnegative matrix and a bounded vector satisfying the stated inequalities with positive initial coordinate. Only propext, Classical.choice and Quot.sound appear in the axiom reports. Graph construction, integer iteration, the combinatorial injection and the analytic conclusion remain outside Lean.

Compile Frontier.tex with three passes of pdfLaTeX in a fresh directory. The bibliography is included in the source.
