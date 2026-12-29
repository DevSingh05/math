# What was hiding in the sixteenth sign?

Dev Pratap Singh · 29 December 2026 · Research drafts for review

[Ten papers in one PDF](https://devsingh05.github.io/math/progression-structures/cubes/Corners.pdf) · [Source and checks](https://devsingh05.github.io/math/progression-structures/cubes/Corners.zip) · [What was verified](Checks.md) · [Try the parity experiment](https://devsingh05.github.io/math/results/progression-structures/#last-corner)

## The problem in a minute

Colour the integers red and blue. Start anywhere, jump ahead by $d$ each time and stop whenever you want. A lead of 40 means you saw 40 more reds than blues, or vice versa.

Could one colouring keep the lead at most $C\sqrt d$ on **every** such progression for a single finite $C$? That is the square-root case of [Erdős problem 177](https://www.erdosproblems.com/177). The question is open. The [large-step multiplier](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-7) remains 1.256618.

Here we assume such a bound and ask how much one can predict about the colours. We use a plus sign for red and a minus sign for blue.

## Fifteen fair signs can still give away the last one

Toss fifteen fair coins. Set the sixteenth sign to the product of those fifteen signs. Every group of fifteen looks like independent fair coin flips. Yet the product of all sixteen is always plus.

Our [earlier proof](https://devsingh05.github.io/math/results/progression-structures/note/xor/) left exactly this kind of dependence unresolved in a test on the binary digits of the positions.

Take a word of length $2^k$. Pick five independent uniform strings of $k$ bits, one starting point and four directions. For each subset of the directions, flip the bits they specify, combining flips by addition without carries. This gives sixteen positions, the corners of a binary cube. Read the signs.

**Every one of the 65,536 patterns now has limiting probability $1/65,536$.** Here the randomness is in choosing the positions. The colouring can be completely deterministic. The result holds as $k$ grows under any fixed square-root bound. The proof covers every fixed number of directions.

[All fixed Gowers norms on the digits of a square-root word](Towers.pdf) gives the proof. Recording how the prediction changes during a carry turns the digit rule into a sequence of simpler updates. At each layer a possible correlation would force two distinct frequencies to differ by a forbidden amount. The proof uses the [finite-field inverse theorem of Terence Tao and Tamar Ziegler](https://arxiv.org/abs/1101.1469) and the finite-prime result in [Section 19 of the counting paper](https://devsingh05.github.io/math/results/erdos-177/), which builds on work of Cinna Davis.

[Try hiding the last sign](https://devsingh05.github.io/math/results/progression-structures/#last-corner). The example compares two explicit families of words. In one, all fifteen-sign tests approach fair coin statistics while the full parity is fixed. Neither family satisfies the progression bound.

## Back to ordinary arithmetic

There is a separate result for addition with carries. Choose a fixed pattern length, say six. Take a long interval of starting positions and a long interval of possible steps. The intervals can begin arbitrarily far out. For almost every step, in the sense that the fraction of exceptions tends to zero, **all 64 six-sign patterns occur with frequencies approaching one in 64** over the starts.

The result still works in the presence of labels calculated by a finite machine reading rules on the digits. Provided the interval of starts is much longer than the steps, one can even split each residue row into disjoint blocks and choose the alignment separately on each row after seeing the signs.

[Ordinary progressions seen through a digit rule](Ordinary.pdf) uses the work of [Bernard Host and Bryna Kra](https://annals.math.princeton.edu/2005/161-1/p08) and [Ethan Ackelsberg, Florian Richter and Or Shalom](https://arxiv.org/abs/2307.07213). [The best agreement at a fixed prediction rate](Rate.pdf) gives a sharp tradeoff between the number of strategies available to a row and the fraction a predictor can get right.

### Why this still leaves a gap

An all-red pattern of length six gives a lead of six. To beat a proposed multiplier $C$ at step $d$ by this route, we would need an all-red pattern longer than $C\sqrt d$. Our theorem lets the pattern length be as large as we please **before** passing to the limit. It gives no bound showing that the required steps are small enough.

## How much can an observer learn?

[What a tower of compact groups can learn](Distal.pdf) studies an observer built in stages. Each stage carries a state that is moved by the preceding stages. This includes clocks and permutations of finite sets. For the class specified in the paper, with only roots of unity as eigenvalues, access to the observer’s entire record leaves the probability of a plus sign at one half.

[Predicting agreements](Matches.pdf) then reveals one actual sign. To predict a second sign the useful part of this observer reduces to its periodic information. A finite-word version compares the best prediction with templates that are periodic on long pieces.

[Fixed digit directions](Axes.pdf) and [How much parity must remain unpredictable?](Branch.pdf) study flipping prescribed digits instead of choosing random directions. There must be an infinite collection of digit positions on which every finite nonempty group retains some uncertainty about parity. The second paper proves that the prediction errors across possible next digits have divergent sum at every surviving stage.

## Trying to break the argument

[What digit uniformity and sparse prediction allow](Countermodel.pdf) constructs a process with zero entropy and finite discrepancy at every individual step. It passes all fixed digit-cube tests. The signs can even be recovered from noisy observations at very widely spaced positions. Yet at most steps it has enormous leads. The construction shows that these properties alone cannot force the square-root bound or contradict one another.

[Reusing unknown signs](Labels.pdf) locates a weakness in this construction. It uses independent hidden signs repeatedly, with known changes of sign. A genuine square-root process faces a stronger test. [Removing identical readings](Copies.pdf) groups together all positions that the observer knows to agree or to be exact opposites. Delete every copy of the target and keep at most one reading from each other group. Even then there is a sparse set of future readings permitting recovery in mean square. The set can avoid every three-term arithmetic progression.

These are written proofs for review. [The verification guide](Checks.md) identifies the parts checked in Lean and explains the exact finite calculation. There has been no external peer review of these drafts.
