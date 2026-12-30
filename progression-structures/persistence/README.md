# How long can a lead last?

Dev Pratap Singh · 30 December 2026 · Research drafts for review

[Three papers in one PDF](https://devsingh05.github.io/math/progression-structures/persistence/Persistence.pdf) · [Source archive](https://devsingh05.github.io/math/progression-structures/persistence/Persistence.zip) · [Verification](Checks.md)

Start with a row of red and blue signs at step $d$. Slide a window of fixed length forward by one reading. A blue leaves and a red enters, giving red two points. How long can we keep the score above its original level?

Suppose every arithmetic progression in the colouring has an absolute score at most $C\sqrt d$, where $C$ stays fixed across steps. [Theorem 10 in the seventh edition](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-10) produces a gain that lasts at least $c d/\log^2 d$ consecutive advances at many large steps. Along the way we can pick out at least $c\sqrt d$ starts with strictly increasing scores. All readings stay on one row.

The general lower bound in that edition is **1.2580504**. Whether the ratio of the largest absolute score to $\sqrt d$ must be unbounded for every colouring remains open.

## Why two logarithms appear

The proof estimates fluctuations over blocks of length one, two, four and so on. It uses a bound on the average squared score at each length. Could a cleverer way of combining those estimates guarantee that the gain lasts for a fixed fraction of $d$?

[How long can the large score persist?](Spans.pdf) gives an example showing why these estimates alone cannot. A periodic row has many large scores and its average squared score for $t$ readings is at most a constant times $t$. Yet within every stretch of order $d/\log^2 d$ advances the score falls back to at most one in either chosen direction. At the period itself, the colouring has unbounded discrepancy. The example models one row and leaves open what we could learn from many different steps together.

## Moving one site to the right

Changing the starting site by one is different from advancing a full reading along the row. The two ordinary progressions have the same length and the same step, but lie on adjacent residues.

[Two consecutive run lengths and one choice per cycle](Hinge.pdf) shows that under the assumed uniform cap the scores of two such progressions often differ by at least a constant times $\sqrt d$. By allowing a switch between steps $d$ and $d+1$, we can accumulate the differences with just one binary choice per four runs. For $k$ cycles at steps near $D$ the total span is at most $4kD^2$. A path with switches still differs from the single progression in the original problem.

## Multiplying two sign words

Take two sign words, shift one cyclically and multiply corresponding entries. Could another word under the same cap agree with their product on substantially more than half the sites?

[The information in a product of two signings](Pairs.pdf) says that for almost every shift this would require a growing amount of information shared by the third word with each input. Information is measured by comparing the frequencies of pairs of short blocks to the frequencies we would expect if the two blocks were sampled independently. The paper also gives a test on three fixed-stride samples of one colouring. It builds on [three independent offsets](https://devsingh05.github.io/math/progression-structures/advances/Triple.pdf) and [Pablo Shmerkin’s inverse theorem](https://arxiv.org/abs/1907.07121).

These are research drafts without external peer review. The [verification guide](Checks.md) lists the finite checks and what remains in the written proofs.
