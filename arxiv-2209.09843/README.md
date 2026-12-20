# Letac's dice problem · five labels, four equally likely and one lighter

**Status: partial result (a special case), written proof not yet independently reviewed.**

Letac asked whether two independent dice with finite integer labels must both be fair whenever every attainable sum is equally likely (equivalently, Ghidelli's unfair 0-1 polynomial conjecture, [arXiv:2209.09843, Conjectures 1.1 and 1.2](https://arxiv.org/abs/2209.09843)). The general problem is open.

**Theorem.** Suppose one die has exactly five labels: four with the same probability and the fifth with a strictly smaller positive probability. Then the sum with any independent second die (any number of labels, any probabilities, any spacing) is not uniform on its support.

This is the smallest configuration left open by twinheterodox, [*One lighter label in Letac's dice problem*, Hexagon 2612.03716v1](https://hexagonmath.org/abs/2612.03716) (17 Dec 2026), here called OL. OL shows that with one lighter label the most likely labels must sit symmetrically, at least two on each side, and excludes the evenly spaced case. The remaining four-label shape $U=(1+x^r)(1+x^L)$ with $L>2r$ is ruled out here by comparing five coefficients of the product. So, in the one-lighter-label setting, a counterexample needs at least five most-likely labels on that die.

The proof is in [Proof.md](Proof.md).

## What has been checked, and what has not

- [FiveLabels.lean](FiveLabels.lean) and [LongGap.lean](LongGap.lean) compile against Mathlib with no `sorry` and only the standard axioms. They check the final integer obstructions after the coefficients are extracted, not the polynomial argument.
- `python3 verify.py` checks the 896 short-gap parameter rows and excludes the single long-gap equality.
- **The proof depends on OL's Theorems 1–3, Lemmas 6 and 8 and equation (18), and on Baravelli's norm reversal ([Hexagon 2611.00674](https://hexagonmath.org/pdf/2611.00674v3)).** OL is a preprint labelled as primarily AI-generated, and it has not been independently reviewed either. The coefficient extraction in §§2–5 of Proof.md is written mathematics.

## Prior work

Checked on 20 Dec 2026: the Hexagon papers on Letac's problem (2612.00708, 2612.00755, 2612.00827, 2612.01146, 2612.03716, 2612.03877), the Left to Solve notes and open pull requests for arxiv-2209.09843, and the source paper. Results there bound the second die in the one-lighter-label case (for example, at least 303 labels by OL, or a weight below 1/3 by mariebks's Left to Solve notes), but none excludes this configuration, and OL names it as open. Priority confirmation is pending.

Found with AI assistance (Codex, then checked by Claude).
