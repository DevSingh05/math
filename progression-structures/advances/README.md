# Can a large lead keep growing on one progression?

Dev Pratap Singh · 29 December 2026 · Research drafts for review

[Five papers](https://devsingh05.github.io/math/progression-structures/advances/Advances.pdf) · [Source and checks](https://devsingh05.github.io/math/progression-structures/advances/Advances.zip) · [Verification](Checks.md) · [Slide a window](https://devsingh05.github.io/math/results/progression-structures/#advance-row)

Colour the nonnegative integers red and blue. Read every $d$th number. A red counts as $+1$, a blue as $-1$. Let $D_x(d)$ be the supremum of the absolute score over all starts and all finite lengths. Could a single colouring keep this score below $C\sqrt d$ for every step, with one fixed constant $C$?

This part of [Erdős problem 177](https://www.erdosproblems.com/177) remains open. The [general large-step bound](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-8) is still 1.25805. The new papers explore what would happen if a colouring obeyed such a bound and rule out more ways of constructing one.

## Gain two points without changing the step or length

Suppose red is ahead. Slide the whole progression forward by one reading. The first sign leaves and the next sign joins. If blue leaves and red joins, red gains two points. Could we make that happen again and again while starting with a big lead?

[Changing the exact score on an intact progression](Wings.pdf) shows that under the assumed cap the answer is yes. For many large steps $d$, we can start with a lead greater than $1.25805\sqrt d$ and gain exactly two at every advance for a number of consecutive advances that tends to infinity. Every gap stays equal to $d$. One can even fix both initial running scores and the list of places near the ends where moving a reading by one site would change its colour.

There is a second version with one start and many lengths at once. Every chosen score stays level or improves at every advance. After $j$ advances each has gained at least $2j/3$.

The distinction between points and a multiplier matters. At step one million, a hundred two-point gains add 200 to the score and only 0.2 to the multiplier. We do not know how to make the number of advances grow faster than $\sqrt d$.

## A family where the multiplier is unbounded

Take a rule that replaces each of three letters by a nonempty string of letters. Suppose after some fixed number of rounds each letter produces all three. At the end replace the letters by any three nonempty strings of colours. The number of letters in the three replacement rules can differ, as can the lengths of the final colour strings.

The earlier [common-length proof](https://devsingh05.github.io/math/progression-structures/checkpoints/Mixed.pdf) covered rules with equally long replacements. The new [irrational-growth proof](Irrational.pdf) handles every rule of this kind whose growth factor, the largest positive eigenvalue of its count matrix, is irrational. For instance, the rows of

$$
                 \begin{pmatrix}4&4&4\\6&4&6\\4&2&4\end{pmatrix}
$$

specify images of lengths 12, 16 and 10. The growth factor is $6+2\sqrt{10}$. The order of the letters in each image can be chosen freely.

The proof gives a dichotomy. Some fixed step has arbitrarily large scores, in which case so does each of its multiples. Or there are constants $c,\eta>0$ for which

$$
                    D_x(p)\ge \exp(c p^\eta)
$$

at all but $O(Q^{3/5})$ primes $p$ between $Q$ and $2Q$. In this second case, for every fixed $R>1$, all but $O_R(X^{1-\delta_R})$ steps $d\le X$ satisfy $D_x(d)\ge\exp((\log d)^R)$ for some $\delta_R>0$. These are ordinary progressions. The proof gives no comparable estimate for arbitrary colourings.

The issue with irrational growth is that equal-sized blocks in the earlier polynomial argument cease to line up. We count how many coefficients can be chosen independently inside a square of a lattice. Only the equations near the edges of the square need repair. This gives a relation in two variables, which we can test at fractions with prime denominator.

## What changes with two steps or several copies?

[When two steps occupy the same interval](Switch.pdf) keeps the endpoints of the intervals identical across the rows. Alternating between any two fixed adjacent steps lets us gain at least a constant times the number of pairs of intervals, in every colouring. More generally this works exactly when the two steps contain different powers of two in their prime factorizations. The argument also identifies an ordinary progression that would work if the widths of the intervals could be controlled well enough.

[Orthogonality to arbitrary stationary Gaussian inputs](Diffusion.pdf) rules out every bounded nonzero observation of a stationary Gaussian process in the mean-square version of the problem. It allows the observation to depend on the entire path. The proof uses [Pablo Shmerkin’s inverse theorem for convolution](https://arxiv.org/abs/1907.07121).

[Three copies at independent offsets](Triple.pdf) starts with three sign words under the assumed cap. Independently rotate each one by a random number of places and multiply them position by position. With probability tending to one, the product agrees with every word obeying the cap on only half the positions, up to a vanishing error. Transferring a large lead in the product back to one original word is still an open step.

These are research drafts without external peer review. The [verification guide](Checks.md) identifies the 101 selected statements checked in Lean.
