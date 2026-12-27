# Sign sequences with square-root progression discrepancy: counts, local laws and a vector solution

**Dev Pratap Singh** · Preprint v1 · 27 December 2026 · 65 pages · [Hexagon 2612.09297v1](https://hexagonmath.org/2612.09297v1)

[Paper (PDF)](Endpoint-Counting.pdf) · [LaTeX source](source/) · [Source archive (ZIP)](Endpoint-Counting-Hexagon.zip) · [Verification files](https://github.com/DevSingh05/math/tree/0ac8f8106dccb42c01ca2364d17ea5b4011518e4/erdos-177)

Can you choose an infinite sequence of signs so that every finite arithmetic progression of step $d$ has sum at most $C\sqrt d$ in absolute value? This case of [Erdős problem 177](https://www.erdosproblems.com/177) remains open.

We bound how many finite sign sequences could be initial segments of such a sequence. For fixed $C\ge 1$, let $A_N(C)$ denote the words of length $N$ that satisfy the bound on their internal progressions. Theorem A gives

$$
\log\max\{1,|A_N(C)|\} \le K_C N \exp\bigl(-a(\log\log N)^2\bigr)
\quad (N\ge 3)
$$

for an absolute $a>0$. The estimate leaves open whether any words survive for every length.

## Reading the paper

- Theorem A and Sections 3–8 give the counting bound. The sharpest estimate in the paper is Theorem 8.1 on page 26.
- Theorems B and C treat the vector problem and consistent laws on small sets of sites. The vector construction follows an approach proposed by [C. Davis](https://github.com/1337isnot1337/solved-conjectures/tree/2e8c41a7e1565e0fb4b33a188638fb5485cfe781/research/erdos-177-discrepancy/endpoint). Section 18 studies how much mass the spectral measures assign to short arcs.
- Theorem D concerns rigidity for a fixed finite set of primes. The stronger all-primes hypothesis in Section 19 remains conjectural.

## Build the paper

From the source directory, run pdfLaTeX on `main.tex`, BibTeX on `main`, then pdfLaTeX three more times. The archive also includes the compiled bibliography. The paper and its TeX source are © 2026 Dev Pratap Singh, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification code remains under the repository’s [MIT license](../LICENSE).

## Verification

Section 20 specifies which finite statements are checked. The Lean files prove selected finite lemmas. The main counting, vector, local-law and rigidity theorems rely on written arguments. The computations below cannot establish those asymptotic results.

## Reproduce the checks

Run these commands from the root of the math repository. Use Python 3.10 or newer with assertions enabled, Bash and Lean 4.28.0. The Lean files import only Std. The toolchain file pins the version for elan.

```bash
cd erdos-177
python3 Checks/validate.py
bash Lean/check.sh
```

[Expected Python output](Checks/Results.txt) includes four exact counts and a floating-point check of the root-of-unity average. The last error can vary slightly by platform. The script requires it to be below 1e-8. The Lean script compiles five files with 29 theorem declarations and prints the axiom dependencies of 20 selected results.

| Source | What it checks |
| --- | --- |
| [Local.lean](Lean/Local.lean) | Nonnegative weights, permutation invariance and consistent marginals for the quadratic sign laws |
| [Defects.lean](Lean/Defects.lean) | The auxiliary flip distribution on sets of size at most two, its deletion rules and pair identity |
| [Pruning.lean](Lean/Pruning.lean) | The integer bound used to discard overloaded bins in the measure construction |
| [Refine.lean](Lean/Refine.lean) | Finite Cauchy–Schwarz, the absorption inequality and exponent identities in the counting argument |
| [Dyadic.lean](Lean/Dyadic.lean) | Weighted summation after the pigeonhole step in the square-wave lower bound |
| [validate.py](Checks/validate.py) | Restricted grids, dilation, translated denominators, flip restrictions and the root average |

The references to *Spectrum* and *Biased* in source comments are earlier working titles for the measure and local-law arguments. The files retain their reviewed names and contents. [SHA256SUMS](SHA256SUMS) records the exact inputs and reference output. Use `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS from this directory.
