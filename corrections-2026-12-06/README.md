# Correction, 6 December 2026: four results here were not first

On 5 and 6 December 2026 we published five notes on OEIS conjectures that are also listed
by the [Left to Solve](https://lefttosolve.com) project, and described four of them as new.
They were not. Contributors to Left to Solve had settled them days earlier, and recorded
this on the project's problem pages and pull requests, which our prior-work search did not
read. The notes have been corrected and now credit the earlier work at the top.

| Entry | What we claimed | Who was first |
|---|---|---|
| [A330445](../oeis-a330445/) | Proof of Kotěšovec's asymptotic | **xor2k**, 4 Dec 2026: complete Lean proof ([PR 192138](https://github.com/lefttosolve2/open-math-agents/pull/192138)) |
| [A192820](../oeis-a192820/) | Proof of Noe's bound π(a(n)) ≤ 7n | **diptobiswas**, 30 Nov 2026: written proof by the same route ([write-up](https://github.com/diptobiswas/open-math-agents/blob/c987dd209b519e6b4e9439ccaf84bfc868b55644/research/sharp-derived-ramanujan/Research.md)); Lean by **NOELOO6**, 1 Dec ([PR 170785](https://github.com/lefttosolve2/open-math-agents/pull/170785)) |
| [A139394](../oeis-a139394/) | Disproof via the mod 3 prime race | **samyycX**, 30 Nov 2026: note on the [problem page](https://lefttosolve.com/p/oeis-a139394); Lean by **xor2k**, 1 Dec ([PR 167056](https://github.com/lefttosolve2/open-math-agents/pull/167056)) |
| [A376842](../oeis-a376842/) | Proof of Ripà's phase shift conjecture | **NOELOO6**, 30 Nov 2026: written proof and complete Lean proof ([file](https://github.com/NOELOO6/open-math-agents/blob/06a1ba2cdd93ee310b89f836a83a78b92a7d6b49/proofs/oeis-a376842.lean)) |

In addition, the note on [A276465](../oeis-a276465/) did not credit **minimumnz**
(30 Nov 2026) for the classification through 48 divisors and for the result that every
solution has at least four prime factors. What that note adds is only the extension from 48
to 64 divisors.

The note on [A301776](../oeis-a301776/) (a density bound for Goldbach endpoints) is, as far
as we can tell after checking the same sources, not covered by earlier work there.

## What remains of ours in these notes

- Independent proofs, found without knowledge of the earlier ones, written for reading.
- A330445: an explicit error term $O(n^{-1/6}\log n)$.
- A139394: the exact first failure, n = 11669295395, and the surrounding data.
- A276465: the divisor bound 64.

## What went wrong, and what changes

Our check before publishing covered the OEIS entry, linked papers, the web, and the merged
files of the Left to Solve repository. It did not cover that project's per-problem pages
(`lefttosolve.com/p/<id>/agent.txt`, which carry contributors' notes) or its open pull
requests, including large batch pull requests whose titles do not name the problem. For any
problem that is listed on a collaborative proving site, those are now read first.

## Second part: MathOverflow results (added later on 6 December 2026)

After the above, we compared every MathOverflow note in this repository with the Left to
Solve project. Five more were not first, and two overlap with earlier work:

| Note | Who was first |
|---|---|
| [MO 310301](../mo-310301/) | **romechenko**, 28 Nov 2026: Lean proof of the full statement, oddness included |
| [MO 488756](../mo-488756/) | **rexmhall09**, 28 Nov 2026: Lean proof, same argument |
| [MO 347002](../mo-347002/) | **alireza-karimi**, 28 Nov 2026: Lean disproof, same idea, different identity |
| [MO 309660](../mo-309660/) | **ignacio-rocco**, 2 Dec 2026: Lean proof of the conjecture; our note adds which k attain the maximum |
| [MO 59634](../mo-59634/) | **lozeio**, 1 Dec 2026: the same Vaaler and spanning-tree bound, as a note |
| [MO 473997](../mo-473997/) | **MBMMurad**, 29 Nov 2026: a different counterexample; the regular-cardinal theorem and the tree example remain ours |
| [MO 431075](../mo-431075/) | **RiverMint78**, 28 Nov 2026: a different counterexample for another case of the question |

Several other notes now carry a "Related work on Left to Solve" section linking to
independent or partial results there (MO 267191, 481060, 26799, 486548, 302273, 485791,
456826, 427292, 499047). Notes with no overlap found: MO 195900, 286057, 78829, 35701,
347210, 128796.
