# The minimum subcover of the circle by random shrinking arcs

An answer to [MathOverflow question 485791](https://mathoverflow.net/questions/485791)
("Expected size of minimal subcovering of compact space", January 2025, unanswered as of
29 November 2026).

## The question

Take the circle of circumference 1. For each j ≥ m put down an open arc A_j of length c/j
with a uniformly random centre, independently. Let N be the least number of these arcs
whose union is the whole circle.

The question as posted has balls of radius 1/j, so c = 2, and asks whether E[N] is finite
and how it depends on m. A comment by fedja points to the borderline case c = 1.

## Results

Assume m ≥ c, so no arc is longer than the circle, and m ≥ 2.

**Theorem 1 (c > 1).** N is finite almost surely and

    (m − 1)/(c − 1)  ≤  E[N]  ≤  (e − 1)·m + 2 + e·m/(c − 1).

For the posted question (c = 2): **m − 1 ≤ E[N] ≤ (2e − 1)·m + 2**. So the expectation is
finite and grows linearly in m.

**Theorem 2 (c = 1).** N is finite almost surely, but **E[N] = ∞** for every m ≥ 2.

## Proofs

Write T(x) for the first index j with x ∈ A_j (infinite if there is none), and
q_j = P(T(x) > j). The arcs are independent and x lies in A_i with probability c/i, so
q_j = ∏_{i=m..j} (1 − c/i) for j ≥ m, and q_j = 1 for j < m. This does not depend on x.

### Lower bound (charging)

Let S be any finite set of indices whose arcs cover the circle. Every x lies in some A_i
with i ∈ S, and then T(x) ≤ i. So T(x) ≤ Σ_{i∈S} i·1[x ∈ A_i]. Integrating over the circle,

    ∫ T(x) dx  ≤  Σ_{i∈S} i · (c/i)  =  c·|S|.

Hence c·N ≥ ∫ T(x) dx, and taking expectations, c·E[N] ≥ E[T(0)] = Σ_{j≥0} q_j.

From q_j = q_{j−1}(1 − c/j) we get (c − 1)·q_{j−1} = (j − 1)·q_{j−1} − j·q_j for j ≥ m.
For c > 1, j·q_j → 0 (it is of order j^{1−c}), so the sum telescopes:

    (c − 1) · Σ_{j ≥ m−1} q_j = (m − 1)·q_{m−1} = m − 1.

Adding the m − 1 terms q_0 = … = q_{m−2} = 1 gives **E[T(0)] = c(m − 1)/(c − 1)** and so
E[N] ≥ (m − 1)/(c − 1).

For c = 1 the product is q_j = (m − 1)/j, whose sum diverges. So E[N] = ∞.

### Upper bound (c > 1)

Call arc j *kept* if it is not contained in any single earlier arc A_i, m ≤ i < j. By
induction on j every arc is contained in a kept arc, so the kept arcs have the same union
as all the arcs.

For i < j, A_j ⊂ A_i exactly when the centre of A_i is within (c/i − c/j)/2 of the centre
of A_j, which has probability c/i − c/j. These events are independent over i, so

    P(j kept) = ∏_{i=m..j−1} (1 − c/i + c/j) ≤ exp(−c·Σ_{i=m..j−1} 1/i + c·(j − m)/j) ≤ e^c·(m/j)^c,

using Σ_{i=m..j−1} 1/i ≥ ln(j/m). Let K be the number of kept arcs. Bounding the terms
with j ≤ e·m + 1 by 1 and the rest by the integral,

    E[K] ≤ (e − 1)·m + 2 + e^c·m^c·∫_{em}^∞ x^{−c} dx = (e − 1)·m + 2 + e·m/(c − 1).

So K is finite almost surely. Each fixed x is covered almost surely (P(T(x) = ∞) = lim q_j = 0),
so by Fubini the union of the kept arcs almost surely has full measure. It is a finite union of open arcs, so its
complement is a finite union of closed arcs of total length 0, that is, finitely many
points; and a leftover point would need two arc endpoints to coincide, which has
probability 0. So the kept arcs cover the circle, and N ≤ K.

### Finiteness for c = 1

By Shepp's theorem (1972), arcs of lengths ℓ_n cover the circle almost surely if and only
if Σ n^{−2}·exp(ℓ_1 + … + ℓ_n) diverges. For lengths 1/j this is a sum of order 1/n, which
diverges. Compactness then gives a finite subcover. (The kept-arc count is no help here:
its expectation is infinite.)

## Numerical check

`simulate.py` draws the arcs m..60m and computes the kept count K, the charging integral
and the exact minimum cover among those arcs. `simulation_c2.txt`, c = 2, 300 trials each:

| m | lower bound m − 1 | mean of ∫T/c | mean minimum cover | mean K | upper bound |
|---|---|---|---|---|---|
| 3 | 2 | 1.98 | 3.1 | 5.9 | 15.3 |
| 5 | 4 | 4.00 | 6.1 | 12.4 | 24.2 |
| 10 | 9 | 8.94 | 13.7 | 27.9 | 46.4 |
| 20 | 19 | 18.89 | 28.4 | 58.3 | 90.7 |

The simulation is only a sanity check; the theorems do not depend on it. It suggests
E[N] is roughly 1.4·m for c = 2. The exact constant is open.

## Status

A written proof, checked by hand by a second reader. Not formalised in Lean. Before
posting we searched MathOverflow, GitHub, Left to Solve, isitsolved and the literature on
random arc coverings (Shepp 1972; Huffer–Shepp 1987; Siegel–Holst 1982; Fan–Kahane 2002)
and found no earlier answer. If you know of one, please open an issue and it will be
credited.

The argument was found with OpenAI Codex and checked independently with Claude (Anthropic).

## Reference

L. A. Shepp, *Covering the circle with random arcs*, Israel J. Math. 11 (1972), 328–345.

## Related work on Left to Solve (added 6 December 2026)

This result was first announced on our index page on 29 November 2026. A Lean 4 proof that E[N] is finite for radius 1/n, by the GitHub user FelixGraeber, was merged on 1 December 2026 ([file](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-485791.lean)). The linear bounds and the case c = 1 here are not covered by it.
