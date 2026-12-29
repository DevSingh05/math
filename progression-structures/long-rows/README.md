# How long must the pattern be?

Dev Pratap Singh · 29 December 2026 · Research drafts for review

[Nine papers in one PDF](https://devsingh05.github.io/math/progression-structures/long-rows/LongRows.pdf) · [Source and checks](https://devsingh05.github.io/math/progression-structures/long-rows/LongRows.zip) · [Verification](Checks.md) · [Move a few readings](https://devsingh05.github.io/math/results/progression-structures/#unit-moves)

Colour the integers red and blue. Pick a starting point, take every $d$th number and stop whenever you want. Let $D_x(d)$ be the largest absolute lead you can find, with infinity allowed.

Can one colouring satisfy $D_x(d)\le C\sqrt d$ at every step for a single finite $C$? This part of [Erdős problem 177](https://www.erdosproblems.com/177) remains open. The [general large-step multiplier](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-7) is still 1.256618.

The [earlier pattern proof](https://devsingh05.github.io/math/results/progression-structures/note/xor/whole/) works for every fixed length. A run of a hundred reds is decisive at small steps. At step one million it cannot even build a lead of one tenth of the square root of the step. We need the length to grow with $d$.

## Where the length is now sufficient

Suppose a colouring has exponentially many distinct blocks of length $n$ as $n$ grows. This is called positive entropy. We can now force a large lead on **exactly $d$ terms of a progression of step $d$**. For all steps outside a set of logarithmic density zero, some start gives a lead at least

$$
                    c_x\sqrt{d\log\log d}.
$$

The multiplier grows without bound. The constant depends on the colouring. Logarithmic density weights step $d$ by $1/d$. A set of logarithmic density zero has total weight $o(\log X)$ through $X$.

The length threshold is sharp in the following sense. Pick a nondecreasing function $F(d)\ge1$. Allow one constant for the entire family of colourings. Require the square-root bound only on progressions of length at most $d/F(d)$. A family closed under shifts and limits can have positive entropy exactly when $F(d)$ is at least a constant times $\log\log d$ eventually. Testing just prime steps changes the threshold to $\log\log\log d$ in the denominator.

[The length threshold](Horizon.pdf) and [The entropy cost of short tests](Price.pdf) establish these results. They build on the earlier work of [Cinna Davis](https://itsdavis.com/solved-conjectures/results/erdos-177-discrepancy/entropy/) and [Samuel Korsky](https://hexagonmath.org/pdf/2612.00414v1). The argument compares the signs with independent coin flips. Positive entropy gives a nonzero correlation in this comparison. With zero entropy that correlation can be zero. This is the main restriction on the result.

## What we can force without positive entropy

Assume for the moment that the square-root bound holds. These findings apply even to a single colouring. Here $D$ is a large scale and we consider steps between $D$ and $2D$.

**How much does the history tell us?** Fit a linear rule for the next sign from the previous $m$ signs on the same progression. Give the rule the actual step, allow a separate intercept on each residue row, and fit it after seeing the word. Measure squared error over starts. Predicting zero always scores one. For any fixed $\alpha<2/3$ with $\alpha>0$, the best score is still $1-o(1)$ through $m=D^\alpha$ for all but $o(D)$ steps, in a word of length at least $D^{8/3}$. The coefficients can be arbitrarily large.

[Long linear forecasts](Forecast.pdf) proves a determinant estimate by transporting points around a circle. [Shorter words](Shorter.pdf) reduces the required word length and pushes the history close to $D$ when the coefficients have a size bound. A nonlinear prediction can behave differently.

**Which signs look independent?** Among $D$ consecutive readings, choose just under $\log_2 D$ positions at random, independently of the starting point. For a typical step and selection, the pattern seen by varying the start is close to the uniform law. Just below half that many positions, every pattern has small relative error. [Growing patterns](Masks.pdf) gives the precise bounds. The selected positions can be far apart. The paper also gives a terminating search for a growing length with all consecutive readings included. It gives no useful lower rate for that length.

**What must happen at length comparable to the step?** For a positive fraction of steps in an appropriate range, the signs must have strong dependencies across many distinct positions. [Connected correlations](Connected.pdf) measures the part of a joint moment left after subtracting contributions from smaller groups. The forced correlations come in opposite signs at nearby orders. The orders tested reach a constant times $(\log D)^2$. To obtain a contradiction one still needs a competing upper estimate.

## How much difference can moving one site make?

For this experiment we change the question. We fix an infinite list of zeroes and ones in advance. A zero says to read the prescribed site. A one says to move that reading one place to the right. The gaps between ones in the list tend to infinity.

[One sequence of unit moves for every colouring](Schedule.pdf) gives a computable list that works for **every** colouring. At every sufficiently large step $d$, some start and some length between $d$ and $d^{2+\epsilon}$ give an absolute lead at least

$$
                   c_{x,\epsilon}\sqrt d\,(\log d)^{1/4}.
$$

Here $\epsilon>0$ can be fixed in advance when choosing the list. A second version uses exactly $d$ terms, with a choice of where to begin reading the list. The allowed gaps are $d-1$, $d$ and $d+1$. The original problem allows only $d$.

[Try the finite version](https://devsingh05.github.io/math/results/progression-structures/#unit-moves). At each of 32 positions the neighbour has the opposite sign. The experiment tests a short list of choices on the same row. It illustrates the subtraction of two schedules used in the proof.

## What gets cancelled

[Omitting a few blocks](Omissions.pdf) and [Counting opposite leads](Repayment.pdf) give another test. Under the square-root bound, take $D$ consecutive readings and omit each independently with probability $p$. Use the same list of omissions at every start and step. If $p\to0$ and $p\log D\to\infty$, then with high probability, at almost every tested step many starts give opposite leads of order at least $\sqrt{pD\log D}$ on the retained and omitted signs. Both leads can be much larger than $\sqrt D$.

It would be tempting to use one of these leads as the answer. The second paper constructs a single colouring where this cancellation really does occur on infinitely many wide bands of steps. Every intact sum on those bands stays within a fixed multiple of the square root. The same colouring has no monochromatic progression of step $d$ longer than $O(\log(2d))$. The construction gives a weaker bound outside the bands.

The missing step is to force a large net lead with **no omissions and no moves**, including for colourings with zero entropy.

## Review status

The [verification guide](Checks.md) lists 86 selected statements checked in Lean and the exact finite experiment. The complete proofs are research drafts without external peer review.
