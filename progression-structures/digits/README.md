# What can the digits tell us about the signs?

Dev Pratap Singh · 29 December 2026 · Research drafts for review

[Nine papers in one PDF](https://devsingh05.github.io/math/progression-structures/digits/DigitsAndClocks.pdf) · [Source and checks](https://devsingh05.github.io/math/progression-structures/digits/DigitsAndClocks.zip) · [Verification](Checks.md) · [Try 32 signs](https://devsingh05.github.io/math/results/progression-structures/#digit-vote)

## The question in a minute

Colour the integers red and blue. Start anywhere, take every $d$th number, and stop whenever you like. Count the lead of the winning colour.

At step 100, a proposed bound with multiplier 3 would allow a lead of 30, whether you read ten signs or ten million. At step 10,000 it would allow a lead of 300. Is there **one colouring and one finite multiplier** that work at every step?

That is the square-root case of [Erdős problem 177](https://www.erdosproblems.com/177). It remains open. The current [large-step result](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-7) guarantees ratios above 1.256618 at arbitrarily large steps. To rule out a colouring we need to beat every proposed multiplier.

Here we assume a colouring keeps the lead below $C\sqrt d$ and ask what that forces its signs to look like. The surprise is how differently the answer looks depending on which positions we read.

## Every pair of digits gets a vote

Number the positions from zero. Write each position in binary. Give each bit a rule for voting, and give every pair of bits another rule. Each vote is plus or minus. Multiply the votes to predict the sign.

You can inspect the entire word before choosing all the rules. The two bits in a pair can be as far apart as you like. If the word keeps the square-root bound, the best fraction correct tends to **one half** as the length grows.

[Can every pair of digits vote on the sign?](Pairs.pdf) proves this for arbitrary tables of complex phases. The proof records exactly what changes when adding one causes a carry. It then uses an earlier [result on Fourier coordinates](https://devsingh05.github.io/math/progression-structures/joint/Labels.pdf).

There is a consequence about eight positions. Pick four independent uniform binary strings of the same length, a starting point and three directions. From the starting point, toggle any subset of the directions by bitwise addition without carries. Read the eight signs. In the limit, **every pattern has probability $1/256$**.

The result goes as far as fifteen positions. Take a four-dimensional binary cube, which has sixteen vertices. Map it into the digit strings by choosing a uniform starting point and four independent uniform directions. At any fifteen vertices the signs become independent and fair in the limit. On all sixteen vertices the one remaining question is the bias of their product. The argument uses the [inverse theorem of Terence Tao and Tamar Ziegler](https://arxiv.org/abs/1101.1469). It concerns addition without carries. Turning it into a long progression in ordinary arithmetic is still a gap.

### Two words that tie

For 32 signs the smallest possible worst ratio is $4/\sqrt3$. There are 950 minimizers. Among them, 26 fit a quadratic binary rule exactly and 76 require six corrections to fit even the best rule. Six is as far as any 32-sign word can be from these rules. [Change a sign and see the best guess](https://devsingh05.github.io/math/results/progression-structures/#digit-vote).

[Changing a group of digits](Digits.pdf) gives another test. Pair positions by flipping just one binary digit. For arbitrarily long runs of consecutive digit positions, both agreements and disagreements must occur at every position in the run, even if you change the alignment. For each fixed run length at least half the possible starting scales work in lower density. With several digits the same test becomes a statement about the dimension of a space of vectors.

## A contradiction for words made of shorter words

Imagine keeping a small dictionary of sign strings. Compose each longer string from copies of the shorter ones. Change the rule at every round if you like. At level $j$, suppose the lengths are built from a fixed list of scales, say $2^j$, $4^j$ and $8^j$, with bounded integer coefficients and a positive coefficient on the largest scale.

[The proof for several growth rates](Bands.pdf) rules this out. It allows any fixed number of scales with a common base. The general formula and the exact tiling requirement are in the paper. The earlier [two-rate result](https://devsingh05.github.io/math/progression-structures/individual/Normal.pdf) needed an extra assumption in some cases. The new proof removes it.

Here is where the contradiction happens. The progression bound forces the Fourier spectrum to separate from certain small rational shifts. The dictionary lets us group the contributions to a position by the handful of levels affected by a shift. After averaging, a matrix would have to reproduce a vector supported on just its first row. Cycling the rows would then let it reproduce every coordinate vector. The matrix has too few columns for that.

[Moving the boundaries](Moving.pdf) allows bounded errors in those lengths. For any chosen multiplier and minimum step, every sufficiently long interval of a late tiling must contain a violating progression. The proof gives no practical size for the interval.

## When a clock controls the changes

Think of a clock that knows your position modulo 2, 4, 8 and so on. Another clock could know your position modulo every positive integer. Let the clock say whether to keep or flip the previous sign. Allow a closed countable set of exceptional readings, with a continuous rule elsewhere. For a typical reading, continuity means that consulting a sufficiently large finite dial settles the answer.

[What can change at a cut?](Splices.pdf) studies the ways two valid sequences can agree on the entire left and become opposites on the right. [Which clocks work?](ClockCuts.pdf) answers a weaker question completely. If each step may have its own arbitrary finite bound, a keep-or-flip rule of this kind is possible exactly when the clock has every finite cyclic quotient. On the full clock a single exceptional reading suffices.

[When the tile lengths and the clock disagree](Collision.pdf) combines the two restrictions. Under the hypotheses of that paper there is a fixed integer $p$ such that for almost every positive integer $d$ the lead at step $pd$ is unbounded even with that step held fixed. For the Thue–Morse signs, the steps with finite leads are exactly the powers of two.

## Could we round a vector solution?

The [earlier vector construction](https://devsingh05.github.io/math/results/erdos-177/) follows an idea of Cinna Davis. A random point moves around a circle at a carefully chosen random speed. Its two coordinates together have mean squared progression sum at most a constant times $d$.

[Signs from sampled angles](Angles.pdf) lets a rule see all the speeds, phases and paths from countably many independent copies of this experiment. Even with extra clock information the rule cannot output signs with that same mean-square guarantee. There is also a quantitative answer. If the expected squared distance from the nearer sign is at most $\epsilon$, the optimal multiplier for the **mean square** grows like $\log(1/\epsilon)$. A countable set of directions suffices for the upper bound. This result addresses the specified random-angle model.

## Recovering the signs from scattered observations

[Reconstructing signs without three-term progressions](SparseRead.pdf) studies stationary processes with the square-root bound in mean square. You can recover the entire process in mean square from noisy future observations at a set of positions whose gaps tend to infinity and which contains no three distinct terms in arithmetic progression. A single set works for any specified countable family of such processes. The finite-word version is a randomized design with an expected error guarantee.

[What was checked](Checks.md) lists the proof files and the two computations of the finite experiment. These papers are research drafts without external peer review.
