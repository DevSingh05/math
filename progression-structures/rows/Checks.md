# Checking the seven papers on row entropy

[Overview](README.md) · [Combined PDF](https://devsingh05.github.io/math/progression-structures/rows/RowEntropy.pdf) · [Archive](https://devsingh05.github.io/math/progression-structures/rows/RowEntropy.zip) · [Checksums](SHA256SUMS)

Eight Lean modules contain 122 selected statements. The complete theorems are research drafts. There has been no external peer review. Separate proof reviews checked the reversal argument, the spectral estimates, the shifted grid, the walk construction, the information estimates and the use of Hecke operators. The new examples do not settle the unrestricted question.

## Finite comparison

For each pair in the [interactive comparison](https://devsingh05.github.io/math/results/progression-structures/#same-spectrum), the [example script](checks/Twins.py) checks every nonnegative lag up to the word length minus one. It stores the signs as bits. An exclusive-or counts disagreements between shifted copies. The signed lag sum equals the overlap length minus twice that count. To check all lengths of a progression at one step, it subtracts the minimum running sum from the maximum on each residue. See the [output](logs/Twins.log).

| Step | Word length | Best reversed score | Best original score |
| ---: | ---: | ---: | ---: |
| 16 | 272 | 16 | 8 |
| 32 | 1,056 | 32 | 12 |
| 64 | 4,160 | 64 | 23 |
| 128 | 16,512 | 128 | 36 |

The examples were chosen by a finite search for a visible separation. They neither certify optimality of these numbers nor replace the proof for infinite signings.

## Formal scope

- [Reverse](lean/Reverse.lean) has 25 checks on word polynomials, reversal, the two row formulae, reflected pairs and boundary terms in the entropy estimate.
- [NearMax](lean/NearMax.lean) has 14 checks on random word estimates, carries, the sum over row frequencies and entropy. [Periods](lean/Periods.lean) has seven on prime periods, including the bound on the number of exceptional indices after erasing one piece.
- [Wrap](lean/Wrap.lean) has 15 checks on the shifted grid, including the two pieces of the wrapped progression, orthogonality, Parseval and the geometric-sum test. [Loss](lean/Loss.lean) has seven on overlap, relative entropy and inversion.
- [Match](lean/Match.lean) has 18 checks on matrix updates, deferrals and covariance estimates in the finite construction.
- [Hidden](lean/Hidden.lean) has 19 checks on prediction, conditioning and sampling. [Hecke](lean/Hecke.lean) has 17 on coordinate changes and estimates in the averaging argument.

The existence arguments for the random words, asymptotic estimates, stochastic walk, operator norm input, measure and spectral arguments, the use of prior results and assembly of the proofs remain written mathematics.

## Reproduction

In the extracted directory, run the following commands with Python 3 and assertions enabled.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B checks/Twins.py
~~~

From a built Mathlib project using Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, run the checking script with its absolute path.

~~~sh
lake env sh /absolute/path/to/rows/checks/recheck.sh
~~~

The script compiles the modules with warnings treated as errors in a new directory. The [audit](checks/audit.py) compares each named declaration with its axiom report and rejects proof placeholders. The original reports are in the logs directory.

Compile each TeX source with pdfLaTeX three times. With PyMuPDF installed, run the following command from the collection directory to combine the PDFs, add bookmarks and check links within the collection. Choose a fresh output path.

~~~sh
python3 checks/collect.py /path/to/new-copy.pdf
~~~
