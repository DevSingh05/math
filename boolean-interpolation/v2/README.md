# A four-pattern guarantee, from 1/1024 to 4/25

Dev Pratap Singh · 28 December 2026 · Second edition

[New paper](Thresholds.pdf) · [LaTeX](Thresholds.tex) · [First edition](https://devsingh05.github.io/math/results/boolean-interpolation/Interpolation.pdf) · [Checksums](SHA256SUMS)

## What changed?

Pick the highest-degree terms of two Boolean polynomials. Now hand someone else every lower coefficient. Can they stop the two outputs from ever being 1 together?

The first paper gives a way to choose two large spaces of top terms so that the answer is no. It guarantees each of the four outputs on more than one input in 1,024. The new argument raises that fraction to **more than 16 in 100**. The degree and the two dimensions are the same. We choose the spaces anew.

Both editions take $d=\lfloor D/2-2\sqrt w\rfloor$ and dimension $\lfloor B/64\rfloor$ on each side. Here $w$ counts the bits, $D$ is their total weight and $B$ counts the weight-$d$ monomials. The exceptional weights sum to $o(\sqrt w)$. For all sufficiently large $w$, the guarantee holds for any nonzero top from each space and every choice of lower terms.

## Why one bit helps

Fix one input bit first to zero and then to one. The resulting two polynomials have a common top layer. Together they recover more coefficients than either one alone. Theorem 2 counts both kinds of information. Repeating the calculation one bit at a time gives an exact binomial tail in the entropy inequality.

Theorem 1 also tells us how close to the middle degree we can go. At $d=\lfloor D/2-C\sqrt w\rfloor$, a fixed positive density is possible with a fixed positive fraction of the top layer precisely when $C>0.4075304\ldots$. The best density at a prescribed fraction such as $1/64$ is still open.

## Looking for the 32-bit example?

[Section 4.1 of the first edition](https://devsingh05.github.io/math/results/boolean-interpolation/Interpolation.pdf#page=5) gives two lists of 3,038 quartics and more than four million occurrences of each output pair. It proves that such lists exist. The new asymptotic estimate does not replace that finite calculation.

## Checks

- [Entropy](checks/entropy.py) tests the restriction argument and the strict constants. [Output](checks/entropy.out.txt)
- [Characters](checks/character.py) tests a small channel with dependent noise and side information. [Output](checks/character.out.txt)
- [Ranks](checks/rank.py) checks finite restrictions used in the converse for nonempty intersection. [Output](checks/rank.out.txt)

Run these programs from the source directory with Python 3.10 or later. Only the standard library is required.

```sh
python3 -I checks/entropy.py
python3 -I checks/character.py
python3 -I checks/rank.py
```

## Build and cite

The bibliography is included in the source. Run `pdflatex -halt-on-error Thresholds.tex` three times in a fresh directory with TeX Live. The [result page](https://devsingh05.github.io/math/results/boolean-interpolation/) links the paper and its citation.

© 2026 Dev Pratap Singh. The paper and LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification programs use the repository’s MIT license.
