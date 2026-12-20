# Letac's dice problem · fairness criteria on the attainable sums, and the one-lighter-label case

**Status: partial result (a special case), written proof not yet independently reviewed.**

Letac asked whether two independent dice with finite integer labels must both be fair whenever every attainable sum is equally likely (equivalently, Ghidelli's unfair 0-1 polynomial conjecture, [arXiv:2209.09843, Conjectures 1.1 and 1.2](https://arxiv.org/abs/2209.09843)). The general problem is open.

There are two groups of results here. Theorems 3 to 5 put a condition on the set of attainable sums and allow any probabilities on both dice; they do not depend on any unreviewed preprint. Theorems 1 and 2 put a condition on one die and build on the preprint OL below.

**Theorem 1.** Suppose one die has exactly five labels: four with the same probability and the fifth with a strictly smaller positive probability. Then the sum with any independent second die (any number of labels, any probabilities, any spacing) is not uniform on its support.

This is the smallest configuration left open by twinheterodox, [*One lighter label in Letac's dice problem*, Hexagon 2612.03716v1](https://hexagonmath.org/abs/2612.03716) (17 Dec 2026), here called OL. OL shows that with one lighter label the most likely labels must sit symmetrically, at least two on each side, and excludes the evenly spaced case. The remaining four-label shape $U=(1+x^r)(1+x^L)$ with $L>2r$ is ruled out here by comparing five coefficients of the product. So, in the one-lighter-label setting, a counterexample needs at least five most-likely labels on that die.

The proof is in [Proof.md](Proof.md).

**Theorem 2 (any number of labels).** Let one die have exactly one label of smaller probability and any number of equally likely labels. Put its least label at 0, let $m$ be its span, $r$ the first gap between the equally likely labels, and $t$ the distance from the lighter label to the nearer end. If the sum with some second die is uniform, then
$$mr<9t^2.$$
So, for example, first gap 100, lighter label at 150 and span 2025 or more is impossible, wherever the other labels sit. For large $t/r$ the bound improves to $m/t=O((\log(t/r)/\log\log(t/r))^2)$. The proof is in [Spacing.md](Spacing.md); it uses Theorem 1 and the same inputs from OL.

**Theorem 3 (ramification criterion).** Let $C$ be the 0-1 polynomial of attainable sums (shifted to start at 0). If, modulo every prime, the repeated roots of $C$ are few enough (the count $b_p\le2$ defined in [Inertia.md](Inertia.md)), then both dice are fair. In particular this holds whenever $C$ is squarefree and its discriminant is not divisible by the cube of any prime. The key lemma: a Galois automorphism cannot exchange exactly two roots between the two factors unless they are roots of unity.

**Theorem 4 (trinomial products).** If $C=H(x)\prod_i(1+x^{u_i}+x^{v_i})$ with $\gcd(u_i,v_i)=1$, distinct $v_i$, and all zeros of $H$ roots of unity, then both dice are fair. Any number of trinomials is allowed. Proof in [Trinomials.md](Trinomials.md).

**Theorem 5 (doubled and tripled exponents).** The same holds for $C=H(x)\prod_i T_i(x^{e_i})$ with $e_i\in\{1,2,3\}$, when the non-cyclotomic parts of the trinomials $T_i$ have distinct degrees at least five. Proofs in [Double.md](Double.md) and [Triple.md](Triple.md).

## What has been checked, and what has not

- [FiveLabels.lean](FiveLabels.lean), [LongGap.lean](LongGap.lean), [Spacing.lean](Spacing.lean) and [Inertia.lean](Inertia.lean) compile against Mathlib with no `sorry` and only the standard axioms. They check the final integer obstructions after the coefficients are extracted, not the polynomial argument.
- `python3 inertia.py` checks the worked examples for Theorems 3 to 5.
- An independent program re-derived every coefficient formula used in Theorems 1 and 2 (equations (4), (8) of Proof.md and (3), (4) of Spacing.md) as exact linear forms, on 22,556 and 15,918 parameter choices, with no mismatch.
- The written arguments of all five theorems were read line by line by a second AI reviewer (Claude), who found no gap. That is not a substitute for review by a specialist.
- `python3 verify.py` checks the 896 short-gap parameter rows and excludes the single long-gap equality.
- **Theorems 3 to 5 are self-contained** apart from standard algebraic number theory (inertia groups generate the Galois group, Ljunggren's theorem on trinomials, Minkowski's bound) and the short reversal and trace arguments, which are reproved in the notes.
- **Theorems 1 and 2 depend on OL's Theorems 1–3, Lemmas 6 and 8 and equation (18), and on Baravelli's norm reversal ([Hexagon 2611.00674](https://hexagonmath.org/pdf/2611.00674v3)).** OL is a preprint labelled as primarily AI-generated, and it has not been independently reviewed either. The coefficient extraction in §§2–5 of Proof.md and the whole of Spacing.md are written mathematics. A separate AI referee re-derived Sections 2 to 6 of OL and Baravelli's Sections 1 to 3 line by line, with exact computer tests of every identity and enumeration of truncated solutions, and found no error (only small omitted steps). That is still not a specialist's review.

## Prior work

Checked on 20 Dec 2026.

- **Conditions on one die's labels only (any weights).** Yi Yu's three Zenodo preprints ([24803286](https://zenodo.org/records/24803286), [24805571](https://zenodo.org/records/24805571), [24808869](https://zenodo.org/records/24808869), Dec 2026) and Hasanbegović ([arXiv:2611.14596](https://arxiv.org/abs/2611.14596), Theorem 3) prove fairness when a die's set of labels is symmetric or reduces to a symmetric set by certain cuts, for example when every gap is shorter than every run. A five-label die with gaps larger than one and an off-centre lighter label does not meet these tests, so Theorems 1 and 2 are not covered.
- **One lighter label.** The Hexagon papers 2612.00708, 2612.00755, 2612.00827, 2612.01146, 2612.03716 (OL) and 2612.03877, and mariebks's Left to Solve notes, bound the second die but do not exclude the five-label configuration; OL names it as open and has no bound of the form $mr<9t^2$. Baravelli (Hexagon 2611.00674), Ghidelli ([arXiv:2209.09843](https://arxiv.org/abs/2209.09843)) and Dvorsky ([arXiv:2608.19173](https://arxiv.org/abs/2608.19173)) treat three-label dice.
- **Conditions on the attainable sums.** Known cases are the full interval (Krasner and Ranulac, 1937), palindromic sum polynomials, and Hasanbegović's Theorem 4 (a fair polynomial plus a far-away block). We found no criterion in terms of ramification, discriminants or Galois groups, and no result for products of trinomials, in these papers, in Hare's computational paper ([arXiv:2307.07363](https://arxiv.org/abs/2307.07363)), on Hexagon or on Left to Solve.

Priority confirmation is pending.

Found with AI assistance (Codex, then checked by Claude).
