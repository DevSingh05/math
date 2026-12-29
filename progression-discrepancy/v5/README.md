# A lower bound for arithmetic progression discrepancy at large steps

Dev Pratap Singh · 29 December 2026 · Fifth edition

[Paper](Chords.pdf) · [Theorem 7 in the web edition](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-7) · [Reproduction guide](REPRODUCE.md) · [Earlier editions](https://devsingh05.github.io/math/results/progression-discrepancy/#history)

Colour the integers red and blue. Start anywhere and read every $q$th integer. How large a lead must one colour build up before you stop?

Write $D(q)$ for the supremum of that lead in absolute value over all starts and finite lengths. Theorem 7 gives

$$
\limsup_{q\to\infty}\frac{D(q)}{\sqrt q}\ge 1.256618.
$$

For arbitrarily large $q$ a single progression with between $q$ and $Kq$ terms beats $1.256618\sqrt q$, with $K$ an absolute constant. The result holds for every colouring. For every sufficiently large $X$, more than $X^{1/4+10^{-14}}$ distinct steps through $X$ work in every word of length at least $LX^2$. The positive-density guarantee under a square-root cap also survives.

## Where the extra digit came from

The two graph calculations use exactly the previous edges and weights. The saving comes from the proof around them. Observing each running sum for longer makes the cost of the ends smaller. Then a better estimate of how often a large digit occurs in a continued fraction lets the proof work with the smaller amount of mass left over. Section 13 gives the argument.

The difference is 0.000008. Even removing all the errors would leave this comparison below 1.256619 with the two numerical coefficients fixed. The [companion studies of prediction](https://devsingh05.github.io/math/results/progression-structures/note/words/zoom/) take another approach to the open question of whether the ratio is unbounded.

Two graph reruns and the row calculations matched the previous records. Lean checks 21 selected statements for this edition. There has been no external peer review of this extension.
