# Monochromatic progressions in automatic words

Dev Pratap Singh · 27 December 2026 · Preprint · [Hexagon 2612.09249v1](https://hexagonmath.org/2612.09249v1)

[Paper (PDF)](Automatic-Progressions.pdf) · [LaTeX](Automatic-Progressions.tex) · [Source ZIP](Automatic-Progressions-Hexagon.zip)

## The problem

Pick a starting position in an infinite word and read every $d$th letter. How many identical letters can you read before you encounter a different one? Write $A_w(d)$ for the supremum of these lengths over all starting positions.

For every automatic word, $A_w(d)$ grows at least as fast as a positive power of $d$ along an infinite sequence of steps. If every fixed step has a finite maximum, the paper gives a polynomial upper bound. The unrestricted two-color question in [Erdős problem 187](https://www.erdosproblems.com/187) remains open.

## A six-letter example

For the substitution considered by [Aedo, Grimm, Mañibo, Nagai and Staynova](https://arxiv.org/abs/2302.12908), Theorem 5 gives the exact maximum for either fixed point at steps of the form $2^n+2$. At $n=7$ the step is 130 and the longest run has 35 letters. At $n=14$ the step is 16,386 and the longest run has 4,099 letters.

## Reproduce the finite checks

Use Python 3.9 or later with assertions enabled. Both scripts use only the standard library. Run these commands from this directory.

```sh
python3 verify.py 14 > verify-output.txt
diff -u expected-verify.txt verify-output.txt
python3 audit.py > audit-output.txt
diff -u expected-audit.txt audit-output.txt
```

- [verify.py](verify.py) uses summaries of substituted blocks to compute the exact maxima in Section 10. Compare the [saved table](expected-verify.txt).
- [audit.py](audit.py) compares those summaries with direct block calculations for steps 1 through 66 and checks residue and sign arguments. See the [saved output](expected-audit.txt).

These computations check finite cases. The general results depend on the written proofs. The work has not been formally verified or peer reviewed.

## Build the paper

Run `pdflatex Automatic-Progressions.tex` twice. The bibliography is included in the source. The ZIP contains the same TeX file. The verification scripts are independent of the PDF build.

© 2026 Dev Pratap Singh. The [paper and its LaTeX source](https://creativecommons.org/licenses/by/4.0/) are licensed under CC BY 4.0. The verification scripts use the repository’s MIT licence.
