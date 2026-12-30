# Long chains with singular spectrum

Dev Pratap Singh · 30 December 2026 · Research drafts for review

[Six papers in one PDF](https://devsingh05.github.io/math/progression-structures/singular/Singular.pdf) · [Source archive](https://devsingh05.github.io/math/progression-structures/singular/Singular.zip) · [Verification](Checks.md) · [Explore the 150 starts](https://devsingh05.github.io/math/results/progression-structures/#singular-row)

Colour the integers with two signs. Take every $d$th sign and stop after any finite number of readings. Write $D_x(d)$ for the largest absolute score, allowing infinity.

Can one colouring keep $D_x(d)\le C\sqrt d$ at every step for a single constant $C$? This part of [Erdős problem 177](https://www.erdosproblems.com/177) is open. The [general large-step multiplier](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-9) remains 1.2580504.

Any counterexample would have zero entropy, meaning the number of different blocks grows subexponentially. Its limiting coordinate spectra would also have to be singular continuous. In ordinary language, the Fourier energy would be concentrated on a set of frequencies of total length zero, without any single frequency carrying positive mass. The previous [long-chain theorem](https://devsingh05.github.io/math/progression-structures/three-letters/Broad.pdf) used energy spread over a set of positive length. Here we work directly with several ways that energy can concentrate.

## One row with 150 rising scores

Start with a single plus. Make two copies and follow them with two copies with the signs flipped. At the next round use four copies of each kind. Then use twelve, then twenty-four. Keep the order of the signs when flipping them.

The fourth word has 36,864 signs. In this word fix the step at **23** and the length at **768**. Give a point for each minus and take a point away for each plus. Starting at site 20 the score is zero. Starting at 9,358 it is 298. The last reading is at 26,999. Sites start at zero.

Every advance drops one sign and picks up another, so we can take the last visit to each even score through 298. This gives 150 starts on one residue. Between selected starts the score stays above the earlier selected value. The delays can vary. [See every score](https://devsingh05.github.io/math/results/progression-structures/#singular-row).

The infinite rule chooses the number of pairs of copies at level $j$ as the least positive multiple of $j+1$ at least the cube root of the current length. In this example **each individual step has finite discrepancy**. Every step eventually divides the length of a word. From the next round on, the two halves of a complete word cancel separately in each residue.

Nevertheless, for every fixed $\epsilon>0$ there are arbitrarily large steps $d$ with chains of at least $d^{1-\epsilon}$ selected starts. Each chain uses one fixed length and step. The proof also shows that this example has zero entropy and singular continuous spectrum.

## How close are the copies?

[A half-scale bound for returns](Resets.pdf) applies beyond this example. Suppose that on one sequence of increasingly long windows the signs nearly repeat at shifts $q_1,q_2,\ldots$. We may flip every sign before comparing. At shift $q_i$ the limiting upper fraction of mistakes is at most $Aq_i^{-\beta}$. For $0<\beta<1$, if the successive shifts satisfy

$$
                 q_{i+1}\le A q_i^{(1+\beta)/(1-\beta)},
$$

then $D_x(d)\ge c\sqrt{d\log d}$ at arbitrarily large steps. With $\beta=1/3$, successive shifts can grow as fast as squaring. When all the separate discrepancies are finite, the same scale is attained by the number of selected starts in a rising chain. The argument counts the frequency resolutions at which approximate repeats leave too little room for the spectrum to spread out.

## Substitutions on larger alphabets

Start with a fixed rule for replacing each letter by a string of letters. Assume that some fixed number of rounds makes each letter produce all the others, including itself. Give each letter a string of signs. How fast do the coded words grow?

[One irreducible length recurrence](OneRate.pdf) rules out a uniform square-root bound if the lengths eventually satisfy a common irreducible rational recurrence. Neither the alphabet size nor the degree of this recurrence is bounded. For a linear recurrence of degree one and a nonperiodic coded language, all but a very sparse set of steps have infinite discrepancy.

[Two integer growth rates](TwoRates.pdf) treats lengths that are sums of fixed multiples of two integer powers. This includes independent powers such as $48^n$ and $18^n$. Together the two results apply whenever the vectors of coded lengths on a tail span at most two dimensions over the rationals. The cycle versions can apply even when the lengths of the individual tiles fail this test.

In the irreducible case and the independent two-rate case specified in the papers, if every individual discrepancy is finite, there is a fixed integer $g$ such that $D_x(gp)\ge\exp(c p^\eta)$ for almost every prime $p$, with $c,\eta>0$. Sections 9 and 10 of the first paper transfers the gains to chains at steps $gn$ for a set of $n$ of natural density one. The proof gives no useful bound on how far one must search for a successful length.

The formal change of basis draws on work by [Colin Faverjon and Julien Roques](https://arxiv.org/abs/2512.10661). The prime step argument uses [David Boyd’s theorem on Mahler measure](https://doi.org/10.1016/0022-314X(81)90033-0).

## Three further tests

[The steps forced by a compact Lie extension](Forced.pdf) studies the finite periods a sign process can detect. In particular, a balanced sign observation of a totally ergodic system gives arbitrarily long rising chains at every fixed step, almost surely.

[Smooth matrix products at every irrational rotation number](AllAngles.pdf) treats a different way of making a sign word. Follow an irrational rotation, read a smooth table of unitary matrices, and multiply them in order. The new proof removes the earlier restriction on the angle. The observation and regularity assumptions are in Theorem 1.

[Can a word predict the product of two of its rows?](SelfProduct.pdf) asks what happens when one multiplies a word by a cyclic shift of itself. Under a square-root cap, for almost all shifts a predictor made from short lists of arithmetic runs of the same word succeeds at most three quarters of the time, up to a vanishing error. If the limiting spectrum has one common local dimension almost everywhere, the limit is one half.

The remaining case includes singular continuous spectra without the required approximate repeats or growth rules. These papers are research drafts without external peer review. [See what was checked in Lean](Checks.md).
