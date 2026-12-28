# How rare can the rarest pair be?

Dev Pratap Singh · 28 December 2026 · Sixth edition

[Paper](Thresholds.pdf) · [LaTeX](Thresholds.tex) · [All editions](https://devsingh05.github.io/math/results/boolean-interpolation/) · [Checksums](SHA256SUMS)

Pick two spaces of possible top terms. Someone else gets to choose one nonzero top from each space and every lower coefficient of both polynomials. On a random input, how often do you still see each of 00, 01, 10 and 11?

At one sixty-fourth of the top layer per space, we can guarantee **more than 23.822322%** for every pair. A perfectly balanced pair would have 25% each. No choice of spaces can guarantee 23.8264% for all sufficiently large numbers of bits.

## How big can the most common pair get?

Now turn the question around. You want to keep any one of the four pairs from taking up too much of the cube. The other person wants to make one pair as common as possible. At the same width, [Theorem 13](Thresholds.pdf#page=18) gives the exact limiting answer, about **26.572018%**. For a single output, the best guarantee for its less common bit is about **48.892621%**.

Here is why a union enters the picture. Swap the labels of the output bits so that the most common pair is 00. All the remaining inputs form the union of two supports. By keeping only a band of degrees, we can count exactly on the exponential scale how often that union can be small.

The two bounds can hold on the same spaces. The most common pair has a sharp limit, while the best lower guarantee for the rarest pair still has a gap.

## Same degree, same dimensions

| Edition | Guaranteed frequency of each pair |
|---|---:|
| [v1](https://devsingh05.github.io/math/results/boolean-interpolation/Interpolation.pdf) | More than 1/1024 |
| [v2](https://github.com/DevSingh05/math/blob/52f0f2822fe2ce422e1ef3a0291f520c4b439122/boolean-interpolation/v2/Thresholds.pdf) | More than 4/25 |
| [v3](https://github.com/DevSingh05/math/blob/d67d2f5c4debb1003be9443f405c851f91366dd0/boolean-interpolation/v3/Thresholds.pdf#page=10) | More than 118323/500000 |
| [v4](https://github.com/DevSingh05/math/blob/0267adfeb89861817a0bcab7836f232f162072da/boolean-interpolation/v4/Thresholds.pdf#page=17) | More than 1191093/5000000 |
| [v5](https://github.com/DevSingh05/math/blob/04fb7575e6e56a2a7623230a530a879d7250eb9d/boolean-interpolation/v5/Thresholds.pdf#page=17) | Same guarantee, now with the sharp limit for the most common pair |
| [v6](Thresholds.pdf#page=21) | More than 11911161/50000000 |

The degree is $d=\lfloor D/2-2\sqrt w\rfloor$ and the dimension on each side is $\lfloor B/64\rfloor$. Here $w$ counts the bits, $D$ is their total weight and $B$ counts monomials of weight $d$. All ordinary weights are one. The exceptional weights are positive integers with sum $o(\sqrt w)$. Each edition gives an existence result and can choose the spaces anew. The formula in v2 already gives any constant below about 16.3824%. The [32-bit example](https://devsingh05.github.io/math/results/boolean-interpolation/Interpolation.pdf#page=5) is separate.

## What changed in the proof?

The second edition fixes bits until just one point is left. That last step loses the relations among the outputs. In the third edition, reproduced in Section 7, we stop early and use the remaining relations to count how many pairs can have an unusually small intersection. Lemma 8 turns that count into a question about the rank of a binary matrix on a random set of columns.

In the fourth edition we look at the inputs where the first word is one. On those inputs, the second word has to supply the common ones. How many independent conditions does that impose? Lemma 9 lets us estimate the rank even if every column has its own sampling probability. Lemma 10 uses a second sample to count the sets that can make that rank small.

[Theorem 12](Thresholds.pdf#page=17) leaves less than 0.00454 percentage points between the lower and upper bounds. Section 8.5 explains a limitation of the argument. Even a perfect estimate of this kind cannot close the entire gap, because the count includes the zero word.

The sixth edition breaks the symmetry between 00, 01 and 10 while counting pairs that rarely produce 11. Why give those three outputs different weights? It lets the proof use information from the inputs where the first polynomial is zero. We average over all six ways to label the three outputs at the end. [Theorem 15](Thresholds.pdf#page=21) leaves less than 0.00406 percentage points between the bounds for the rarest pair.

For the upper bound, add the two spaces. We can find a nonzero sum that vanishes on almost one thirty-second of the inputs, arranged in whole slices. On those slices we can keep the outputs from both being one. Theorem 4 handles the remaining slices. The exact value at this width is open.

## Checks

Run each program from this directory with Python 3.10 or later. They use only the standard library.

```sh
python3 -IB checks/asymmetric.py
python3 -IB checks/union.py
python3 -IB checks/sampling.py
python3 -I checks/fixed.py
python3 -I checks/shorten.py
python3 -I checks/entropy.py
python3 -I checks/character.py
python3 -I checks/rank.py
```

[Unequal weights](checks/asymmetric.out.txt) verifies the four signs and the numerical threshold in Theorem 15. [Union of supports](checks/union.out.txt) checks the numerical limits, quotient ranks and erasure comparisons. [Unequal sampling](checks/sampling.out.txt) checks all four endpoint inequalities and the new lower bound with rational intervals. It also tests the rank inequalities on small cubes. [Fixed width](checks/fixed.out.txt) includes rational enclosures and enumerates every binary linear space of lengths one to five. [Shortening](checks/shorten.out.txt) tests the construction on ordinary and weighted cubes. [Entropy](checks/entropy.out.txt), [characters](checks/character.out.txt) and [ranks](checks/rank.out.txt) check the arguments carried over from v2. The programs check finite cases and numerical inequalities. The asymptotic proofs are in the paper.

To build the paper, run `pdflatex -halt-on-error Thresholds.tex` three times in a fresh directory with TeX Live. The bibliography is included.

© 2026 Dev Pratap Singh. The paper and LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification programs use the repository’s MIT license.
