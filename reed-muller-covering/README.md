# How far can a word be from a Reed–Muller code?

Dev Pratap Singh · 28 December 2026 · First edition

[Paper](Covering.pdf) · [LaTeX](Covering.tex) · [Checksums](SHA256SUMS)

## The worst word

Imagine every binary string as a point. A code picks out some of these points. Starting with the worst possible string, what fraction of its bits must you change to reach the code?

For Reed–Muller codes at half degree, the limiting answer is **about 11.003%**. This is a worst-case guarantee as the number of variables grows. It does not assert that every finite code has exactly that radius.

[Dor Elimelech, Hengjia Wei and Moshe Schwartz](https://www.ece.mcmaster.ca/~schwam10/publications/MSjrnl60.pdf#page=10) asked after equation (22) whether the limit exists and what it is. In the ordinary binary half-degree case they recorded a gap between the sphere lower bound and 1/4. Theorem 1 closes that gap.

## Why the average can answer a worst-case question

Split the input variables into two blocks. On the first, interpolate one random shift that works on almost all positions. Each slice now looks uniform on its own. On the second block, interpolate corrections selected separately for the different slices. The same shift serves on all of them. Lemma 4 gives the finite inequality behind the argument.

## More than one word

The proof also treats a fixed number of target words, with a column counted once if any row differs. The limiting radius is $H_{s^\ell}^{-1}(1-R)$ at limiting rate $0<R<1$ over a fixed prime-power alphabet of size $s$. The inverse is taken on the increasing branch.

[Hengzhuo Li, Chong Shangguan and Hengjia Wei](https://arxiv.org/pdf/2608.24856v2#page=16) established the optimal asymptotic rate and asked for explicit constructions. Theorem 2 gives a degree rule and a product construction. The polynomial-time search guarantee uses repeated short blocks. Efficient search in one long block is a separate question.

## Checks

The [finite program](checks/finite.py) checks 356 transfer inequalities, 420 retention masks and 864 mixed-alphabet masses. [Output](checks/finite.out.txt)

Run this program from the source directory with Python 3.10 or later. Only the standard library is required.

```sh
python3 -I checks/finite.py
```

## Build and cite

The bibliography is included in the source. Run `pdflatex -halt-on-error Covering.tex` three times in a fresh directory with TeX Live. The [result page](https://devsingh05.github.io/math/results/reed-muller-covering/) links the paper and its citation.

© 2026 Dev Pratap Singh. The paper and LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification programs use the repository’s MIT license.
