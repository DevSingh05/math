# Effective bases and enumeration for extended permutation machines

Dev Pratap Singh · 30 December 2026

An extended machine reads the integers in increasing order. It can send the next integer directly to output, insert it into a holding list, or output any of the first s entries of the list. At all times the list must belong to a prescribed permutation class.

Theorem 1 gives an algorithm for the output class and its minimal forbidden patterns. The input is a monadic second-order description of a nonempty hereditary container class, positive s and a positive bound r such that each entry has fewer than r smaller predecessors. Every finitely based container satisfying that bound qualifies. The algorithm decides whether the output basis is finite and produces an algebraic system for counting the outputs and another for counting the basis.

## What changes for a proper container

With the first two positions available for removal, forbid 123, 213 and 132 in the list. The output 51324 fails even though deleting an eligible token restores feasibility. The minimal forbidden output 416235 shows that no leftmost-removal machine with any hereditary container can give the same class. Proposition 5 proves both assertions. The argument in Section 2 tracks the depth of one token at a time to recover the exact order in the list.

Theorem 2 computes the eventual maximum displacement width of basis elements on residue classes of their lengths. It detects whether this width is bounded and gives a rational basis series in the bounded case. Corollary 10 also covers fixed deletion distances. Proposition 12 bounds the treewidth of the time path with actual token matching by three times the larger access width minus one.

The paper builds on [Albert, Homberger, Pantone, Shar and Vatter](https://doi.org/10.1016/j.jcta.2018.02.006), [Columbus Labs](https://github.com/ColumbusLabs/generalized-stack-sorting/tree/45aeb8812237bba2b3f2b25fc0f7e285f8b34497), and [Braunfeld](https://doi.org/10.1090/proc/17083). Section 7 gives a second comparison using the triangulation bound of [Firman, Gutowski, Kryven, Okada and Wolff](https://doi.org/10.4230/LIPIcs.GD.2024.14). The unrestricted case with both widths one already has an outerplanar diagram.

## Reproduction

Run with Python 3.10 or later, with assertions enabled and no extra packages.

    python3 -B check.py

The program compares unrestricted schedules with the logical test through length six in seven machines. It also checks the padded-register encoding, one-point extensions, example slot words and the relation between lazy height and displacement on the tested bases. The model with the additional forbidden pattern 132 and both widths two has 112 outputs at length five and 568 at length six. A zero in the widths column denotes an empty tested basis level. The program neither constructs the general automata nor establishes an infinite sequence identity.

Witness.lean checks the specific finite histories in Proposition 5. Use Lean 4.34.1 and Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612. From a checkout of that revision with its dependencies available run

    lake env lean /path/to/Witness.lean

The declarations ContainerWitness.peelExample and ContainerWitness.basisExample take the concrete input and output lists and search all bypasses, admissible pushes and admissible removals. A newly inserted maximum in slot one would form a forbidden 132 precisely when a later entry exceeds the first one. The proof on paper explains the pattern interpretation. Each transition consumes at least one input or one requested output entry, so the sum of the two initial lengths suffices as fuel. Both declarations compile with no axioms. The general theorems and the connection between this finite program and the abstract definitions remain on paper.

The source Machines.tex includes its bibliography. Compile with three passes of pdfLaTeX in a fresh directory.
