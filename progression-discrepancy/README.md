# A five-quarters lower bound for arithmetic progression discrepancy

Dev Pratap Singh · 28 December 2026 · Preprint v1

[Paper (PDF)](Chords.pdf) · [LaTeX](Chords.tex) · [Web edition](https://devsingh05.github.io/math/results/progression-discrepancy/read/) · [Checks](REPRODUCE.md) · [File hashes](SHA256SUMS)

## How far ahead can one colour get?

Colour the nonnegative integers red and blue. Choose a starting point and read every fifth integer. At each stop, subtract the number of blue terms you have read from the number of red ones. You can try another starting point or another step.

Could you choose the colours so carefully that, for every step $q$, the lead in either direction never exceeds $C\sqrt q$ for a single finite constant $C$? This is the square-root case of [Erdős problem 177](https://www.erdosproblems.com/177). It remains open.

The question here is what must happen at **arbitrarily large steps**. Write $D(q)$ for the supremum of the absolute lead over all starts and lengths at step $q$. Every infinite colouring satisfies

$$
\limsup_{q\to\infty}\frac{D(q)}{\sqrt q}\ge\frac54 .
$$

There are witnesses at many different steps. For sufficiently large $X$, every word of length at least $LX^2$ has more than $X^{1/4+10^{-14}}$ steps $q\le X$ at which a progression of length between $q$ and $Kq$ has absolute sum greater than $(5/4)\sqrt q$. The constants $K,L$ are absolute. Theorem 1 gives a density statement under an additional uniform bound.

Klaus Roth established the square-root scale. [Ivaj1's finite result](https://github.com/Ivaj1/erdos-177-discrepancy/blob/main/docs/finite.md) forces a ratio of at least three somewhere among the first eleven steps. Our bound concerns steps that go to infinity, so it answers a different question.

## Why two neighbouring blocks matter

Imagine a running sum at heights $x,y,z$ at three successive cuts. The two block sums are $y-x$ and $z-y$. Their product is positive when the blocks help the same colour. If the running sum stays in an interval, then the closer $y$ is to an endpoint, the less room there is for a second gain in the same direction.

Section 1 combines sixteen choices of block lengths. The same partial sums participate in all sixteen comparisons, so they have to satisfy the inequalities together. The final section gives a sharp limit on what this particular family of quadratic arguments can achieve.

## Where an extension stops

In the [interactive example](https://devsingh05.github.io/math/results/progression-discrepancy/#experiment) a progression of step two has sum six. The next two signs are positive. So are the two signs just before it. Including one on each side gives eight, then including the next two gives ten. No interval of step two anywhere in that word beats ten.

The example repeats every 36,000 sites. At that step a single sign repeats forever. Its purpose is to isolate what the comparisons can force. [Where the next unit can fail](Sharp.pdf) gives the construction and [Witness.lean](lean/Witness.lean) defines the same word.

The general [extension argument](Beyond.pdf) assumes the uniform bound. For any fixed positive integer $k$ it finds a rise $R>1.24\sqrt q$ that can be extended by $k$ positive signs at each end. The argument chooses the step after $k$. It supplies no lower bound tending to infinity for $k/\sqrt q$.

## Reading the proofs

* The main proof uses [Counts](background/Counts.pdf) for finite reductions, [Six](background/Six.pdf) for continued fractions, [Fork](background/Fork.pdf) for the interleaved progressions and [Clock](background/Clock.pdf) for the equal-length comparison.
* [The conditional bound](Conditional.pdf) concerns two heights that occur over the same factor point. [The endpoint argument](Exact.pdf) keeps both heights fixed while prescribing nearby signs. Together they give the extension result.
* [Short returns](Strips.pdf) counts crossings of a high level. [Area at an extreme height](Extreme.pdf) tracks sums of heights when a progression returns to its maximum.
* The [earlier counting paper](https://devsingh05.github.io/math/results/erdos-177/) studies how many finite words could satisfy all the constraints. Its vector construction is a separate result.

## Verification and limits

Two integer calculations check the continued-fraction comparison using different grids and different rounding procedures. They cover [15,228,960](reports/GraphChecked.log) and [16,231,248](reports/BackwardChecked.log) directed edges. The [Lean audit](reports/Audit.log) covers 177 theorem and lemma declarations, including the weights, numerical margins, and the step-two example. The spectral estimates, limiting arguments and the reduction to the finite computations rely on written proofs. No journal peer review or claim of priority is implied.

The [reproduction guide](REPRODUCE.md) lists the dependencies and commands. To build the main PDF, run pdfLaTeX on Chords.tex three times in a fresh directory.
