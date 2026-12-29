# Can the prime factors of a position predict its sign?

Dev Pratap Singh · 29 December 2026 · Research drafts for review

[Nine proofs in one PDF](https://devsingh05.github.io/math/progression-structures/rigidity/Rigidity.pdf) · [Source and checks](https://devsingh05.github.io/math/progression-structures/rigidity/Rigidity.zip) · [Verification](Checks.md)

Picture a very long line of plus and minus signs. Read every $d$th sign, starting and stopping anywhere. Let $D(d)$ be the largest absolute lead you can find this way. Could one infinite line keep that lead below $C\sqrt d$ for every $d$, with a single constant $C$?

This part of [Erdős problem 177](https://www.erdosproblems.com/177) is open. The [fifth edition of the large-step bound](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-7) raises the multiplier that every colouring must face, from 1.25661 to 1.256618. Here we ask what else would have to be true of a colouring that kept the ratio bounded. The first eight papers apply even to a single sequence whose number of distinct blocks grows subexponentially.

## Two predictions you could try

**Count the prime factors.** Guess plus when the position has an even number of prime factors, counted with multiplicity. Guess minus when it has an odd number. This is the Liouville function. If the square-root bound holds, the proportion correct tends to one half.

Now allow yourself to see the entire word before choosing a rule. At each prime power you can choose either sign. Multiply those signs over the prime powers in the factorization. Even the best rule of this kind can only achieve $1/2+o(1)$ on long words. You can start over with a new rule for each length.

[All prime dilations of a square-root word](Rational.pdf) gives the argument. The result applies to complex multiplicative functions of modulus at most one. It addresses two conjectures left conditional in [Section 19 of the counting paper](https://devsingh05.github.io/math/results/erdos-177/). The key step compares conditional measures on finite covers of the modular surface. This makes the comparisons available simultaneously for all primes. The proof builds on work of Elon Lindenstrauss and the approach to rational translates in [Cinna Davis’s notes](https://github.com/1337isnot1337/solved-conjectures/blob/b477e801e4749d6a256cd3a1a571ff78faf7f231/research/erdos-177-discrepancy/RATIONAL.md).

[Large steps forced by multiplicative prediction](Spikes.pdf) goes further. Suppose the best multiplicative rule keeps a fixed advantage on arbitrarily long prefixes. If $D(d)$ is bounded by a constant times $d^{1-\epsilon}$ for some fixed $\epsilon>0$, then

$$
\frac{1}{\log X}\sum_{d\le X}\frac1d
                \left(\frac{D(d)}{\sqrt d}\right)^2\longrightarrow\infty .
$$

The proof also handles the case where that average stays bounded along some cutoffs. At every intermediate power scale below those cutoffs, a substantial sum of squares must then come from steps with $D(d)\ge d^{1-\delta}$, for any fixed $0<\delta<1$. The persistent advantage is the hypothesis we do not know how to get for a general colouring.

**Hide just the order of two exponents.** Pair 2 with 3 and 5 with 7. Suppose you know the two exponents in the first pair are 2 and 0, those in the second are 1 and 0, and there are no other prime factors. The position could be 20, 28, 45 or 63. You can see the signs at all four positions. For a uniform choice among them the best guess is the majority.

[How many bits recover a sign after prime swaps?](Swaps.pdf) repeats this experiment with more pairs. For pairs $p_i<q_i$ sharing no primes, the exact threshold is divergence of $\sum_i 1/q_i$. If it diverges and the number of hidden pairs tends to infinity at any speed, the best guesses average just $1/2+o(1)$ correct over the positions of a word obeying the cap. If the sum converges, a positive fraction of the positions remain uniquely identified.

Now let someone who knows the orientations send a few bits to someone who knows the remaining prime factors. For consecutive prime pairs let $\lambda$ be the expected number of unequal exponent pairs in the limiting factorization model. With at most $\lfloor\lambda\rfloor$ bits on every input, the limiting best success is **three quarters**. With $\lambda$ bits on average it tends to **one**. Here the word length tends to infinity first along a sequence with a limiting spectrum, then the number of pairs grows.

## When the order matters

[Prime rows of a single word](PrimeRows.pdf) allows a machine with a fixed number of states to read the prime powers in increasing order. A transition can depend on the actual prime and exponent. Even this machine has vanishing prediction advantage. The proof allows ordered products of fixed-size matrices that need not commute.

[Reading one sign word at many speeds](ManySpeeds.pdf) collects consecutive blocks at speeds $D$ through $2D-1$. To capture one percent of the combined energy takes at least a constant times $D^{3/2}$ linear dimensions, with the precise order of limits in Theorem 1. At prime speeds a related result allows the observer to change residues and prediction spaces on a sublinear number of intervals.

[Local tests using shifted multiplicative functions](Local.pdf) asks about the product of the Liouville signs at two consecutive sites. The argument covers fixed continuous rules using finitely many nearby multiplicative values. Its conclusion concerns typical sites weighted by $1/n$. It allows the interval and a polynomial phase of bounded degree to be chosen after seeing the data. The proof gives no ordinary average at every cutoff for these shifted products.

## Can a short rule reproduce the signs?

Take a window of $n$ consecutive signs and slide it one place at a time. If all these vectors obey one nontrivial linear equation, that equation predicts one sign from the others wherever it applies. How far could the rule keep working?

[How long can a linear rule predict every sign?](Windows.pdf) proves that a block of length $O_C((n\log\log(10n))^{3/2})$ already forces full span. The starting point was [Cinna Davis’s Fourier mass argument](https://github.com/1337isnot1337/solved-conjectures/blob/19f8714f5ed506475194cf7ad2372417f972e8fc/research/erdos-177-discrepancy/arc-mass.md), which used a quadratic length. The new proof compares two shifted integer matrices. Once the possible periods are known, a single averaging operator tests them all without waiting for their least common multiple.

There is also a bound on approximation. On a word of length $N$, any sign guess with a linear recurrence of order $o(N^{2/3}/\log\log N)$ has agreement $1/2+o(1)$, even when chosen after seeing every sign. [Concentration of windows](Concentration.pdf) bounds how often sliding windows can land in a small subspace and studies what changes when the observer picks that space after seeing the sample.

## A construction and its limit

[The price of entropy near its maximum](EntropyPrice.pdf) asks how many sign sequences can obey a looser bound. For positive $g$ with $S=\sum_d g(d)^{-2}<\infty$, one can achieve entropy within $\epsilon$ of $\log 2$ while keeping every lead at most

$$
 C\epsilon^{-1/2}\big(\log(2/\epsilon)\big)^{3/2}\sqrt S\,g(d).
$$

The proof shows why the logarithm appears in this approach. The obstruction applies to the two estimates used before rounding. Whether the logarithm is necessary for signs remains open. Taking $g(d)=\sqrt d$ would make $S$ infinite.

## Review status

These are research drafts without external peer review. [The verification guide](Checks.md) separates the 59 statements checked in Lean from the written arguments. The large-step paper has its [own verification record](https://github.com/DevSingh05/math/tree/main/progression-discrepancy/v5).
