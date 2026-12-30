# Finite bases and maximal basis width in extended permutation machines

Dev Pratap Singh · Second edition · 30 December 2026

A machine reads increasing input, can bypass entries and can remove any of the first s entries of its holding list. Every list must belong to the chosen permutation class. A basis element is an output that fails even though every single deletion succeeds.

## A container with unbounded basis width

The first theorem gives a fixed container defined by forbidden patterns of length at most twenty. Every entry of a legal list has at most six smaller predecessors. With two removal positions the output basis contains arbitrarily long permutations beginning with their maximum. Their positive displacement width equals their entire length.

For each fixed removal bound s at least two, a second construction uses insertion rank at most 4s and gives the same maximal-width behavior. Its templates retain a monotone subsequence of length s + 1 after s − 1 deletions.

This answers an existence question left by the [general decision procedure](https://github.com/DevSingh05/math/blob/bf6d5d9e7d8afbde0f7943f8771d9079e0373981/extended-machines/Machines.pdf). The bounded-width result of [Columbus Labs](https://github.com/ColumbusLabs/generalized-stack-sorting/blob/45aeb8812237bba2b3f2b25fc0f7e285f8b34497/docs/generalized-basis-width.md) addresses the maximal container at each insertion bound. The construction here uses a proper subclass.

## The Fibonacci container

Forbid 123, 132 and 213 in the holding list. For every s at least two the paper classifies the entire finite basis and counts its elements by length. Its lengths are exactly s + 3 through 2s + 2. For s = 4 the counts at lengths 7 through 10 are 144, 96, 96 and 144.

## The distribution of basis lengths

The [first edition](https://github.com/DevSingh05/math/blob/c55eb0a5153de2b481553c6c88029b5cbbe6400c/container-bases/Bases.pdf) classified the minimal exclusions and counted them recursively. Section 7 now counts them directly. It also determines the limiting distribution of the difference between the greatest possible length and the actual length of a uniformly chosen basis element.

As s increases, about 31.7211 percent of the basis elements have the greatest length. The normalizing constant is the exponential generating function of [OEIS A026898](https://oeis.org/A026898) evaluated at one.

## Reproduction

With Python 3.10 or later and assertions enabled, run

    python3 -B check.py

The script verifies both numerical intervals by exact arithmetic and checks the closed count against the recurrence for all 820 pairs through s = 41. It prints the recurrence for s from 2 through 9. For s equal to 2, 3 and 4 it compares the classification against all permutations of lengths one through eight by testing legal schedules and single deletions. The finite tests do not establish the formulas for all sizes.

Blocks.lean uses Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. From a checkout of that revision run

    lake env lean /path/to/Blocks.lean

PathBlocks.allowed, PathBlocks.incompatible and PathBlocks.distinct verify the positive removals and the four-entry tests on the five-entry blocks. Each reports no axiom dependencies. The general path argument and the characterization and counting results for Fibonacci lists are on paper.

Compile Bases.tex with three passes of pdfLaTeX in a fresh directory.
