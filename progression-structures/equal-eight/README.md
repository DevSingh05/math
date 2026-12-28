# Eight letters in every replacement

Dev Pratap Singh · 28 December 2026 · Computer-assisted proof for review

[Main argument](Screen.pdf) · [Final twelve cases](Uniform.pdf) · [All proofs, code and logs](https://devsingh05.github.io/math/progression-structures/equal-eight/EqualEight.zip)

Choose three letters. For each one write a replacement containing exactly eight letters. Repeated replacement produces longer and longer words. At the end, turn each letter into a fixed nonempty string of plus and minus signs. The three strings can have different lengths.

Could a clever rule of this kind keep the lead of either sign below a constant times the square root of the step on every arithmetic progression?

## Result

The proof gives a negative answer for every primitive three-letter rule with eight letters in every replacement. Primitive means that after some common number of replacements each of the three words contains every letter.

In fact, it suffices that at every level some tail of the signing can be tiled with the three words at that level. Write $D_x(d)$ for the supremum of the absolute sign sum over progressions of step $d$. Under these assumptions the conclusion is

$$
\limsup_{d\to\infty}D_x(d)/\sqrt d=\infty.
$$

The [previous argument](https://devsingh05.github.io/math/progression-structures/further/Eight.pdf) covers lengths at most eight when at least one replacement is shorter. Together these proofs cover all replacement lengths up to eight on three letters. They leave open the question for unrestricted signings in [Erdős problem 177](https://www.erdosproblems.com/177).

## The part that took a different idea

The calculation narrowed the problem to twelve cases in which testing more coefficients gave no immediate contradiction. Instead, the proof follows a single nonzero coefficient through every later replacement.

Its position $r_n$ satisfies $7r_n=z_n-z_N$, where $z_N$ is a fixed positive integer. A growing common divisor of the tile lengths must divide both $r_n$ and $z_n$. It would therefore have to divide the same $z_N$ forever. This is impossible.

## How the cases were checked

[The initial calculation](Screen.pdf) derives the restrictions on the count matrices and explains two implementations. The second generates all 6,561 possible replacement words directly. It computes eigenvectors by matrix polynomials and uses a different recurrence for the Taylor coefficients.

| Stage | Trace 6 | Trace 10 |
| --- | ---: | ---: |
| Count matrices after parity | 65 | 62 |
| Ordered rules | 729,180,928 | 735,250,432 |
| Passing the signed image test | 98,152,176 | 130,215,872 |
| Passing through degree nine | 62,120 | 910,998 |
| Rule and length-direction pairs | 10,324 | 57,738 |

Both implementations agree on the first rejection or acceptance decision for all 1,464,431,360 ordered rules. The lists of 973,118 Taylor survivors and 68,062 rule and direction pairs agree including multiplicities. The two implementations share the mathematical tests. They do not independently establish that those tests are necessary.

[Two rates of dilation](Scalar.pdf) handles the rules that agree after combining two letters. [A permutation at one end](Permutation.pdf) gives a separate obstruction. [Propagating one coefficient](Uniform.pdf) handles the remaining cases and includes the complete tally. The final classification uses one implementation, [CheckUniform.py](checks/CheckUniform.py).

## Verification and reproduction

Lean checks eight selected statements in [Scalar](lean/Scalar.lean) and [Propagation](lean/Propagation.lean). These include a mask identity, uniqueness and degree inequalities, preservation of a coefficient and the final divisibility contradiction. The analytic proofs and the computer enumeration have no full formal verification. No external peer review.

The bundle includes the earlier eight-letter paper for the recursive Taylor test. Use Python 3.10 or later with assertions enabled and a C++17 compiler with 64-bit unsigned long long and support for signed 128-bit integers. Run from the extracted directory with fresh output paths. The programs retain their output.

~~~sh
sh checks/recheck-second.sh survivors
python3 -B checks/EveryRule.py decisions
python3 -B checks/CheckUniform.py survivors
~~~

The [survivor comparison](logs/Second.log), [per-rule comparison](logs/EveryRule.log), [final tally](logs/CheckUniform.log) and [checksums](SHA256SUMS) are included. From a built Mathlib project use Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

~~~sh
lake env lean -DwarningAsError=true /absolute/path/to/lean/Scalar.lean
lake env lean -DwarningAsError=true /absolute/path/to/lean/Propagation.lean
~~~

Run pdfLaTeX three times on each new source and keep the companion PDFs together.
