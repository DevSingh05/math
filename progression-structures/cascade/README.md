# Prescribing the scores at every step

Dev Pratap Singh · 30 December 2026 · Research drafts for review

[Four papers in one PDF](https://devsingh05.github.io/math/progression-structures/cascade/Cascade.pdf) · [Source archive](https://devsingh05.github.io/math/progression-structures/cascade/Cascade.zip) · [Verification](Checks.md) · [Try the construction](https://devsingh05.github.io/math/results/progression-structures/#choose-a-score)

Choose an integer step $d$. Read every $d$th sign of a colouring of the integers, beginning anywhere and stopping after any finite number of readings. Call the largest absolute sum $D_x(d)$, allowing infinity.

How small can one colouring keep all those scores? The square-root question in [Erdős problem 177](https://www.erdosproblems.com/177) asks whether $D_x(d)\le C\sqrt d$ is possible for a single constant $C$ and every $d$. The [general large-step lower bound](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-9) here is still $1.2580504$ times the square root, in the limit superior. The four papers below do not settle the unrestricted question.

## A target for every step

[Discrepancy from low-dimensional rows](Rows.pdf) ends with a construction. Give me any list of positive integers $F(1), F(2),\ldots$, however fast they grow. I can choose one colouring so that

$$4F(d)\ \le\ D_x(d)\ <\ \infty\qquad\text{for every }d.$$

The colouring depends on the list. For any finite collection of steps we can even use one length for all of them, at arbitrarily large lengths. The starts can be different. For each step, slide that window along a single residue. There are at least $F(d)$ marked starts, each scoring exactly two more than the one before. Once we leave a marked score, the lead stays strictly above it through the next mark. These patterns recur with bounded gaps.

The colouring has zero word entropy. Frequencies of finite words exist uniformly over long intervals. At large fixed shifts the signs agree about half the time, yet the coordinate spectral measure is carried by a set of Hausdorff dimension zero. It has no atoms. Thus it is possible to have vanishing correlations and very large finite scores together.

The construction has to do two jobs at every stage. To reach a score, take copies of the current word and turn each copy over in sign if it would hurt the chosen sum. Put a run with the opposite signs just before it. To keep later steps available, reserve pairs of opposite copies. Changing the order within a pair preserves balance. At a large enough new step, one reading reveals which way a pair faces. At smaller steps, many pairs act at the same residue. Counting the bad choices leaves an order that works for all the new steps at once.

The paper also gives a test for **every** colouring satisfying a square-root bound. Take the row of $R$ signs at a random start and divide by $\sqrt R$. The eigenvalues of its second moment matrix sum to one. Their entropy in bits measures how evenly the energy spreads over different directions. If $R\le q\le2R$, the three entropies at steps $q,q+1,q+2$ must add up to at least $(3/2+\kappa)\log_2 R$ for all large $R$, with $\kappa>0$ depending on $C$. The two-step calculation alone would allow all three to sit at half the logarithm. We have no proof that an arbitrary candidate must violate the three-step test.

There is also a count across **all** steps between $R$ and $2R$. If one constant bounds every normalized score, at most $R^{\alpha+o(1)}$ of those steps have entropy at most $\alpha\log_2 R$, for any fixed $0\le\alpha<1$. For instance, only $R^{1/2+o(1)}$ steps can fall to half the maximum or lower. Conversely, if $R^{3/4}$ steps fall that low for unbounded $R$, there are chains of size $d^{5/8-\epsilon}$ at arbitrarily large steps $d$, for every $\epsilon>0$, assuming each step has finite discrepancy. The successful step can differ from the steps supplying the entropy data.

## Which recursive words are ruled out?

[Separating any number of integer growth rates](Layers.pdf) starts with a primitive substitution on a finite alphabet. Each letter is replaced by a word of letters, and after a fixed number of rounds every letter produces every other letter and itself. At the end, give each letter a fixed word of signs.

Suppose that at level $n$ the coded lengths are fixed rational combinations of $a_1^n,\dots,a_r^n$ for positive integers $a_i$. If no two distinct rates share a positive power, then $D_x(d)/\sqrt d$ is unbounded. There is no limit on the number of rates or letters. For example $72,24,12$ work together even though $72\cdot24=12^3$.

If every individual discrepancy is finite, there is a fixed $g$ such that for each $\epsilon>0$ there are $c,\eta>0$ with

$$D_x(gp)\ge\exp(c p^\eta)$$

for all but $O_\epsilon(Q^\epsilon)$ primes between $Q$ and $2Q$. For any fixed $A>1$, the smaller bound $\exp((\log p)^A)$ has only $O_A((\log Q)^B)$ possible exceptions there for some $B$. The estimates give no practical upper bound on how many signs one must read.

The proof follows one negative power through a recurrence. Its size and the number of factors of two in its exponent give two ways of ordering the terms. When those orderings separate one group, an odd integer repeating modulo a power of two exposes the cancellation. The last section shows precisely how the argument can fail for rates 4 and 2. The [common-base theorem](https://devsingh05.github.io/math/progression-structures/digits/Moving.pdf) handles that pair by another method.

## Reading a fixed colouring on a different clock

[A clock that rereads any prescribed sign sequence](Rereading.pdf) lets you prescribe all the input signs before the clock starts. The clock begins with fair independent binary digits and advances by one. Test whether the number of trailing zeros after the advance is odd. Under one rule the test decides whether to repeat the input sign or advance. Under the other it decides whether to move one or two places. For each fixed input, almost every starting clock produces unbounded normalized discrepancy. The exceptional clocks can depend on the input. The last section gives classes of inputs for which every clock works.

## What must the walk heights remember?

[The cost of recording all the walks](Records.pdf) concerns a stationary system that would obey the square-root bound. Keep the parities for one power-of-two step and the heights modulo four for all odd steps through $D$. Even with up to $\lfloor D/1000\rfloor$ entire odd rows wrong, covering a fixed positive share of the origins takes at least a constant times $D^2$ records. If too few records sufficed, two later visits to a label would give away an uninterrupted block of signs. A general upper bound forcing that contradiction is still missing.

[What was checked](Checks.md) · [Earlier results on singular spectra](../singular/README.md) · [Cinna Davis’s work on the endpoint](https://itsdavis.com/solved-conjectures/results/erdos-177-discrepancy/)
