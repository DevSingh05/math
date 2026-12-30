# What stays hidden when the clock is known?

Dev Pratap Singh · 30 December 2026 · Research drafts for review

[Six papers in one PDF](https://devsingh05.github.io/math/progression-structures/clock/Phase.pdf) · [Sources and checks](https://devsingh05.github.io/math/progression-structures/clock/Phase.zip) · [Verification](Checks.md) · [Try three rows on one clock](https://devsingh05.github.io/math/results/progression-structures/#one-clock)

Imagine a reader who knows where a sequence starts in every periodic cycle it carries. How much can that reader predict about several arithmetic progressions drawn from it?

At step $d$, start anywhere, read every $d$th sign for any finite number of readings, and add them. Write $D_x(d)$ for the supremum of the absolute scores. The square-root question in [Erdős problem 177](https://www.erdosproblems.com/177) asks whether one colouring can satisfy $D_x(d)\le C\sqrt d$ for every $d$ with a single constant $C$. It remains open. The [unrestricted lower multiplier in this series](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-9) is still 1.2580504 in the limit superior.

The [previous examples](../rows/README.md) left a loophole. Two colourings could have the same correlations, yet a reader who knew a sufficiently long period and one more sign could recover almost any fixed row. We now give away that periodic information before testing the scores.

## One start, one length, many steps

[One signing across infinitely many ranges of steps](Ranges.pdf) constructs a single colouring with zero word entropy. Every finite pattern recurs with bounded gaps. Every fixed step has a finite maximum. Its spectral measure has no atoms and is carried by a set of Hausdorff dimension zero.

Fix any $0<\beta<1/2$. In this construction there are arbitrarily large scales $D$ with roughly $D/\log D$ tested steps between $D$ and $4D$. No tested step divides another. Choose **one start and one length** for all of them. A positive fraction of the steps score at least a constant times

$$\sqrt D\,(\log D)^\beta,$$

and a positive fraction score at most the negative of that amount. Each progression is intact. The common length has order $D(\log D)^{2\beta}$. The patterns occur arbitrarily late. Section 7 gives a stronger probability statement even when a reader who sees the clock supplies a list of guesses for the directions.

Where do the steps come from? Start with all primes $p$ between $Q$ and $2Q$ for selected large $Q$. For a growing initial range of multipliers $h$, **all lengths** at each step $ph$ have scores small compared with $\sqrt{ph}$. At a later range of multipliers the same primes give the simultaneous large scores above. For example, the initial range can run through $\exp(\sqrt{\log Q})$ when $\beta=1/5$.

The same colouring has a set $S$ of steps with
$$\sum_{d\in S}1/d=\infty,\qquad D_x(d)/\sqrt d\longrightarrow0\quad(d\in S).$$
For this particular set, imposing even a constant square-root bound already forces zero word entropy in any closed shift-invariant family. This uses the disjoint-divisor criterion in [Moving every step by one](https://devsingh05.github.io/math/progression-structures/overlap/Moving.pdf).

These conclusions concern a constructed colouring. It has large discrepancies elsewhere by design. We do not know how to force the transition in an arbitrary colouring.

## The variance test

[The variance of sums after the clock is known](Spread.pdf) gives a test that can be used without the construction. Read $R$ signs at step $p$ as a column $W$. Average $WW^\top/R$ conditionally on the clock. Its eigenvalues are probabilities. Let $\bar\Delta$ be the average difference between $\log R$ and their entropy, using natural logarithms.

Suppose that along unbounded $p$ at length $R=p^2$ we could prove
$$\bar\Delta=o((\log p)/p).$$
This would force unbounded normalized discrepancy. In fact for most $h\le p^{1/3}$ under weights proportional to $1/h$, one can specify a length in advance so that the conditional mean square is large at a typical origin. The eligible progression uses step $ph$. The proof separates the rational frequencies shared by several rows. It bounds their combined effect without assuming independence.

[All prime steps after revealing the periodic structure](Band.pdf) shows how far compatibility can go. On any one large interval $[Q,2Q]$ there is a colouring obeying the square-root bound at every step in the interval and every length. It also obeys the bound on all the prime multiples specified in the theorem. At length $p^2$ the expected entropy deficit has order $(\log Q)/Q$ on average over the primes, even after the clock is revealed. This matches the order forced by [the finite obstruction](https://devsingh05.github.io/math/progression-structures/rows/Missing.pdf). This first construction can depend on $Q$. The paper on infinitely many ranges keeps one colouring and proves a matching estimate along bands of prime ratios with a common factor.

## What a counterexample would have to hide

- [Moving many entire rows from one origin](MovingRows.pdf) takes steps $D$ through $2D-1$, using $D$ readings at each. All rows start from one origin and are advanced by the same number of readings. With the square-root bound and under the stated rational-eigenvalue assumption, exact prediction with high probability needs almost $D\log_2 D$ extra bits even after revealing the maximal distal factor and the delay. The delay is averaged first. There is no effective bound on how far to advance. A separate result covers systems with irrational eigenvalues under weaker conclusions.
- [Reading a block from two height records](Readout.pdf) records the heights of residue walks at two cuts. Steps in a narrow interval of width $W$ ending at $D$ can recover almost all the intervening signs on a length scale $DW$, with a quantitative allowance for errors in the heights. The result puts a lower bound on the dimension of any linear description given the clock.
- [Predicting scores from other steps](Unrelated.pdf) lets the reader use scores from nearby steps as inputs, with coefficients chosen from the clock. Even unlimited reuse of an input cannot give small errors across the band under the stated budget. A further estimate handles more distant steps when the spectrum is sufficiently spread out.

## The small experiment

The [three-row example](https://devsingh05.github.io/math/results/progression-structures/#one-clock) uses independent blocks of 210 sites and a uniformly chosen initial position. In each block, 35 fair signs decide whether to write $++-$ or $--+$ at each successive triple. The next 105 signs are the negatives of the first 105. Given the position, several readings can be tied to the same unseen sign.

Here the position really is all the periodic information. Advancing by 210 is an independent block shift at each fixed phase, so its only eigenfunctions there are constant. The phase itself is recoverable from the signs. Average the products of readings 105 apart on each residue modulo 210. The limits are $-1$ for the first half and zero for the second, since the latter pairs use independent blocks. The resulting pattern locates the boundary. This simple example has positive word entropy. The zero-entropy construction in the paper uses a hierarchy of longer blocks.

[What was verified](Checks.md) · [Earlier papers on row entropy](../rows/README.md) · [Cinna Davis on the square-root question](https://itsdavis.com/solved-conjectures/results/erdos-177-discrepancy/)
