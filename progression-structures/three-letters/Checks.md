# Checking the seven papers on long chains

[Overview](README.md) · [Combined PDF](https://devsingh05.github.io/math/progression-structures/three-letters/Chains.pdf) · [Source archive](https://devsingh05.github.io/math/progression-structures/three-letters/Chains.zip) · [Checksums](SHA256SUMS)

There are 127 selected statements across ten Lean files. The full theorems depend on written proofs. In particular, the comparison of formal series at different levels and the earlier graph and spectral inputs do not have end-to-end formal verification.

## Three letters

- [ManyArrays](lean/ManyArrays.lean) has eight checks. These include the selection of independent coordinates, the total rank of their restrictions and survival of a nonzero solution after imposing the boundary equations.
- [Cramer](lean/Cramer.lean) has seventeen checks. It gives an alternative proof of the final inference in Section 2 by eliminating one column at a time with two-row minors. The input is a family of relations of arbitrarily high precision in a strip of bounded width.
- [Slow](lean/Slow.lean) has twelve checks on projective transformations, the vertical update, changes of scale, separation of exponents and persistence of a nonzero coefficient.
- [LastLevels](lean/LastLevels.lean) has six checks. They include the exact change in a sliding sum, a low score from the column bound, and the full selection of a strictly ordered chain from a finite score path with the stated endpoints.
- [Cycles](lean/Cycles.lean) has twenty checks including concatenation and reversal, the parity obstruction, collapse and the complexity estimate.
- [Spacers](lean/Spacers.lean) has nine checks including the parity change caused by an extra reading, single-residue identification and rejoining the coded pieces.

Read the [three-letter proof](ThreeLetters.pdf) first, then [the cycle argument](Cycles.pdf) and [the reduction without primitivity](Spacers.pdf). The first paper uses the earlier irrational-growth and prime-grid results cited in it. The rank reduction, analysis of formal series, prime comparisons and limiting arguments still require mathematical review.

## Fourier tests, many steps and rotation models

- [Flat](lean/Flat.lean) has fifteen checks for the finite-scale estimates, extraction of internal starts and choice of last visits.
- [Broad](lean/Broad.lean) has fifteen checks covering the grid overlap estimates, entropy comparison, conditional innovations and extraction of starts.
- [Fans](lean/Fans.lean) has nine checks on the common information, cell estimates and simultaneous choice of origins.
- [Matrices](lean/Matrices.lean) has sixteen checks for concentration, transport and entropy bounds.

The continued-fraction estimates, weak limits, spectral arguments and reduction to matrix products are written proofs.

## Reproduction

From the extracted directory verify the checksums and reconstruct the three finite examples with Python 3 and assertions enabled.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B checks/Examples.py
~~~

[The script](checks/Examples.py) expands the three rules, codes every letter, checks each sliding score, and finds the last visits. The [recorded output](logs/Examples.log) gives the actual starting indices, numbered from zero. These finite examples illustrate the selection rule.

For Lean use a built Mathlib project with Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. From the project run the included script with its absolute path.

~~~sh
lake env sh /absolute/path/to/three-letters/checks/recheck.sh
~~~

The script compiles in a new directory with warnings treated as errors. The [audit](checks/audit.py) checks the named declarations against their axiom reports, with only standard dependencies permitted.

For the PDF, run pdfLaTeX three times per source. With PyMuPDF installed, use the command below from the collection directory with a fresh output path. The script combines the seven papers, adds bookmarks and checks the internal links.

~~~sh
python3 checks/collect.py /path/to/new-copy.pdf
~~~
