# Two exact heights on an ordinary progression

Dev Pratap Singh · 29 December 2026 · Research drafts for review

[Seven papers in one PDF](https://devsingh05.github.io/math/progression-structures/checkpoints/Checkpoints.pdf) · [Source and checks](https://devsingh05.github.io/math/progression-structures/checkpoints/Checkpoints.zip) · [Verification](Checks.md) · [Change the heights](https://devsingh05.github.io/math/results/progression-structures/#exact-heights)

Colour the integers red and blue. Pick a start, take every $d$th integer and count one point for red and minus one for blue. Write $D(d)$ for the largest absolute score over all starts and finite lengths, allowing infinity.

Must $D(d)/\sqrt d$ be unbounded? We can now answer yes for a family of recursive colourings with three letters. For an arbitrary colouring the [sixth edition of the large-step paper](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-8) gives a lead greater than $1.25805\sqrt d$ at arbitrarily large steps. The general question in [Erdős problem 177](https://www.erdosproblems.com/177) remains open.

## A case where the whole progression works

Take three letters. Replace each by a word of the same length, say 17, and repeat. Suppose that after some fixed number of rounds every letter produces all three letters. This is the primitivity condition. Now let each letter stand for a nonempty string of colours. The three strings may have different lengths.

[The rational frequency test](Mixed.pdf) treats **every common replacement length**. It rules out a uniform square-root bound on ordinary arithmetic progressions for the signings covered by these rules. The definition in Theorem 1 allows a different tiling of a tail at each level. Earlier arguments covered, among other cases, powers of two. The new proof handles two growth rates that have no common power. It chooses a fraction with prime denominator where a product arising from the substitution must grow faster than the assumed bound permits.

## Why large gains can still disappear

Suppose for the rest of this experiment that every ordinary score is bounded by $C\sqrt d$. Mark equally spaced checkpoints on one row. We can force the running score to visit two levels in any prescribed order. The distance $b$ between the levels has size comparable to $\sqrt d$.

For example, ask for low, high, high, low, high. The four consecutive blocks then score

$$
                              b,\quad 0,\quad -b,\quad b.
$$

Every position counts. The total is exactly $b$. [Two exact heights](Clocks.pdf) proves this for words of any finite length. At many steps we may prescribe different words at once, with a single origin parameter shared by the rows. For a given length, a positive lower density of spacings work for every prescription, though the proof gives no useful upper bound on the first spacing.

Now keep three long blocks and put one short gap between each pair. We can make all three blocks score $b$, with both gaps scoring exactly $-b$. The gaps can take up as small a fraction of the row as we wish. Their **score** is what matters.

[Prescribing the signs of many unaltered sums](Intact.pdf) and [Shortening the gaps](ShortGaps.pdf) give finite estimates when we need a bound on the total span. At arbitrarily large scales $D$, for a positive fraction of the steps in $[D,2D)$ we can have order $\log D$ blocks with each lead at least a constant times $\sqrt D$. The gaps occupy a fraction tending to zero. Every gap between two positive blocks has a substantial negative score. Here the lengths may vary.

## Three checks on the argument

**Pairs can look independent.** [How often can a long sign block have a near copy?](Returns.pdf) shows that under the assumed bound, at almost every step near $D$, any two distinct readings among $D^{1+\delta}$ readings look like fair independent signs to a prescribed accuracy when we average over starts. The positive exponent $\delta$ depends on the accuracy and the cap. Many correlations too small to detect individually can still affect the total. The proof uses an inverse theorem for convolution by [Pablo Shmerkin](https://arxiv.org/abs/1907.07121).

**One-site moves change the answer.** [A logarithmic number of unit moves](Lacunary.pdf) lets us fix an arbitrary colouring first. Choose as widely separated pairs of neighbouring reading indices as desired. In each pair toss an independent fair coin and move just the chosen reading one site to the right. With probability one the modified scores are unbounded at every fixed step $d\ge2$. The probability-one assertion is for the chosen colouring. The gaps between readings can now vary by one.

**The comparison has a ceiling.** [Simultaneous variance on all divisors](TreePrice.pdf) tests the method used for the new multiplier. Even enforcing all the residue splits together allows a model with normalized variance $2/3$ at every step. With the same lower estimate, improving those local variance comparisons alone cannot take the multiplier past 1.44279. The model does not give a colouring satisfying the full bound.

These seven papers are research drafts without external peer review. The [verification guide](Checks.md) distinguishes the 66 selected statements checked in Lean from the written arguments.
