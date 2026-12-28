# Signs on arithmetic progressions

Dev Pratap Singh · Research notes for review · 28 December 2026

[Read the collection](https://devsingh05.github.io/math/progression-structures/Collected.pdf) · [Two-page guide](https://devsingh05.github.io/math/progression-structures/Guide.pdf) · [Check the proofs](Verification.md) · [Try the pairings](https://devsingh05.github.io/math/results/progression-structures/#experiment)

Colour the nonnegative integers red and blue. Start anywhere, move forward $d$ places at a time, and stop whenever you like. Write $D_x(d)$ for the largest absolute lead of either colour, allowing infinity. Can a colouring keep every lead below $C\sqrt d$ for one finite constant $C$?

The square-root case of [Erdős problem 177](https://www.erdosproblems.com/177) remains open. These notes give a test that any solution would have to pass. They also rule out some ways of constructing one.

## How much freedom do the offsets buy?

Put the signs in rows by their remainder modulo $d$. Each row can start pairing at its first or its second sign. Opposite signs cancel. Two equal signs give a sum of $2$ or $-2$.

[Choosing the offsets](Offsets.pdf) lets you choose the starting offset in every row after seeing the signs. Under the square-root hypothesis, for each fixed $\varepsilon>0$ there are arbitrarily large steps at which at least $1/2-\varepsilon$ of the pairs still agree, in the limit inferior along one common sequence of long prefixes. The best choice may change from prefix to prefix. The result gives a lower bound on the fraction.

One step works for every block size and every multiple of the step through any prescribed fixed cutoff. For a block size $m$ the lower bound on the mean squared sum is $(1-\varepsilon)m$. With a common nonnegative weight vector $v$ the corresponding bound is $(1-\varepsilon)\sum_i v_i^2$. To get a contradiction from the unweighted estimate alone we would need to control block sizes much larger than the step. The proof gives no such comparison.

[Knowing the dyadic phase](Fibre.pdf) asks how much of the next block one can predict from the starting position modulo every power of two. In the stationary system of that note, even a list of $o(\sqrt n)$ guesses has vanishing chance of predicting $n$ signs with any fixed advantage over half correct.

## Three letters, at most seven per replacement

Give the letters A, B and C any three nonempty strings of signs. At each round replace each letter by a fixed string of at most seven letters. Suppose that at some common depth each letter produces a word containing all three letters. This is the primitivity condition.

If a signing can be tiled at every level by the resulting three words, then

$$
\limsup_{d\to\infty} \frac{D_x(d)}{\sqrt d}=\infty .
$$

The tilings can differ between levels and each can discard its own finite prefix. The [seven-letter proof](Seven.pdf) works for arbitrary initial lengths. Its last two cases involve 39 count matrices and 43,155 ordered rules. Two implementations eliminate every remaining case. The general case of eight letters per replacement is open here.

- [A two-adic limit](Sharp.pdf) removes the size restriction at growth rate $2+2\sqrt2$.
- [One swap](Swap.pdf) rules out a family with arbitrarily long replacements, including examples of size eight.
- [A sieve for seed lengths](ShortPeriod.pdf) allows any fixed alphabet size $e$. Under the matrix hypothesis of Theorem 1, at most $H^{e-1+o(1)}$ of the $H^e$ possible initial length vectors through $H$ can give finite discrepancy at every step. This leaves room for exceptional choices of lengths.
- [Two growing words](TwoWords.pdf) allows the replacement rule to change between rounds under a uniform bound on the number of pieces. It also gives an edit-distance obstruction.


## The supporting arguments

The [three-letter reduction](Three.pdf) uses a graph of the cuts between consecutive words. [Growth rate four](Boundary.pdf) treats replacements of equal size. [Unequal image lengths](Subdivision.pdf) gives an exhaustive calculation at the same growth rate. The [exceptional lengths](Orbits.pdf) and [polynomial tests](Torsion.pdf) identify the special starting ratios that need testing in the [five-letter argument](Five.pdf). The later seven-letter result uses these earlier reductions.

## What happens when vectors become signs?

The vector construction in [the earlier paper](https://devsingh05.github.io/math/results/erdos-177/) keeps the norm of every progression sum within the square-root bound. Choose a random direction and use the sign of each projection. Can this give a solution?

[The rounding guide](RoundingGuide.pdf) explains why even a very flexible version of this approach fails. On an interval of $N$ sites, consider the maximum expected squared sum divided by its step. For stationary vectors rounded by a continuous sign correlation rule valid in every dimension, the best order for mixtures is $\log(2N)$. The root-mean-square loss is therefore of order $\sqrt{\log(2N)}$.

- [The price of rounding](Price.pdf) proves the matching orders. [One sphere](Power.pdf) lets the rule depend on the dimension.
- [A list of rotations](Rotations.pdf) works for all cutoffs on the number of terms. [How many angles?](Horizon.pdf) optimizes a list for one fixed interval.
- [Gaussian channels](Channels.pdf) and [Thin spectra](Dust.pdf) treat rules that can read an entire Gaussian path, with the spectral assumptions stated in those notes.

## Sources and scope

The [verification note](Verification.md) separates the written arguments, executable tests and Lean proofs. The [source directory](source/) contains each manuscript. These research notes have had no external peer review.

The spectral arguments use the finite-prime theorem in [Section 19 of the earlier paper](https://hexagonmath.org/2612.09297v1), which discusses related work by Cinna Davis. The proof of the vector construction follows an approach proposed by Davis. The rounding argument uses a method of [Guy Kindler and Ryan O'Donnell](https://www.cs.cmu.edu/~odonnell/papers/gaussian-noise-sensitivity.pdf). Individual notes give their further sources.

For bounds applying to every sign sequence, see [the large-step paper](https://devsingh05.github.io/math/results/progression-discrepancy/). Its reported multiplier remains 1.2565. The [earlier working notes](https://devsingh05.github.io/math/progression-structures/Earlier-Notes.zip) preserve the route to those papers, including arguments with additional hypotheses.
