# What pairwise comparisons miss

Dev Pratap Singh · 28 December 2026 · Research notes for review

[Four proofs in one PDF](https://devsingh05.github.io/math/progression-structures/methods/Methods.pdf) · [Source and checks](https://devsingh05.github.io/math/progression-structures/methods/Methods.zip) · [Try four signs](https://devsingh05.github.io/math/results/progression-structures/#four-signs)

What would it take to move from a slightly larger constant to an unbounded one? Here are two ways in which a calculation can give a misleading impression of progress. One loses information about a single sign. The other lets the signing change when a new group of steps is tested.

## Where the last decimals came from

The [fourth edition, Section 12](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-6) proves a large-step multiplier of 1.25661. Both the third and fourth editions use the same graph with 57,625,176 edges. The test asks whether a particular comparison has a strictly positive margin. If $g$ is the graph coefficient, $p$ is an upper bound for $\pi^2$, and $u$ is the retained fraction of mass, the test needs

$$
 B < \sqrt{\frac{2(1-10^{-5})g u}{0.878828p}}.
$$

The right side is a threshold for this calculation. It is not an upper bound for the actual discrepancy of a colouring.

| Inputs to the same final comparison | Threshold, approximately |
| --- | ---: |
| Third edition | 1.25654181 |
| Use the sharper upper bound for $\pi^2$ | 1.25656699 |
| Also verify the charge 6.84825 in place of 6.848 | 1.25658993 |
| Also use the smaller mass loss from the variance argument | 1.25661046 |

The comparison rounds down to a rational number with a verified margin. The new variance argument compares the walk to a lowest point. Only the short interval near that point needs the larger error allowance. Even retaining all the mass would leave the threshold below 1.256611 if the remaining inputs were fixed.

## Four signs

Choose three fair signs independently. Make the last sign the negative of their product. Any three positions still look like independent fair signs. Yet the sum of all four is always $2$ or $-2$, and seeing the first three tells you the fourth exactly. Four independent signs can also sum to $4$ or $-4$.

[A nonlinear prediction](Predict.pdf) gives a related necessary condition for any hypothetical square-root colouring. The step is sampled and hidden. The best linear forecast of the next sign uses all the earlier signs on the sampled row. For a positive fraction of the history lengths, it can be improved in mean squared error by a threshold on a single weighted sum of the past. This concerns a pooled law, with constants depending on the proposed cap. The proof gives no practical prediction rate.

The note also tests this idea on the complementary Rudin–Shapiro words. They have the same effect in a one-row experiment. A contradiction would require information beyond the pair estimates and the bound on a single row.


## Different words for different lists

[Comparisons of real paths](Barrier.pdf) gives one covariance matrix that survives simultaneous tests at $q,2q,\ldots,Tq$ for $T^4\le q$. The realizing real sequence can vary between groups. Comparisons that pass only that matrix from group to group cannot force an unbounded constant in the specified relaxation.

[Matching groups of steps](Groups.pdf) allows actual signs within each list. Take up to $X^{1/10}$ arbitrary steps in $[X,X^2]$. One signing for the list respects a common square-root bound at every start and length for those steps. All lists can share a single random table of target sums. For each prescribed list, the expected maximum error over its normalized sums is $O(X^{-1/40})$. Even the raw signs at a fixed number of prescribed sites can be made to agree between lists with high probability.

The maximum is inside the expectation for a fixed list. The statement does not give small error simultaneously over every list, and it allows different words. In particular an error that vanishes after normalization can still hide a change of a whole sign. This is where exact agreement could be useful.

## Do longer blocks help?

[Long blocks by trace moments](Trace.pdf) compares sliding sums with sums on consecutive disjoint blocks. In a sufficiently long row the comparison now goes beyond every fixed polynomial length cutoff, on average over the lengths. The price is a much longer original word than in the [previous comparison](https://devsingh05.github.io/math/progression-structures/further/Near.pdf). The proof forces long rises with a large fall in their interiors. A triangular walk shows why this need not create a larger total range.

[Neighbouring steps](Steps.md) gives a separate common-origin test. It forces scores of opposite signs for many choices of the base step and start, even after fixing the orientations in advance. It does not prescribe every sign pattern.

## What remains open

The test we would most like to settle is whether the nonlinear effect in the prediction argument can occur at every large scale in one common signing. For a fixed proposed multiplier, an upper estimate of smaller order than the forced correlation, outside a vanishing fraction of history lengths, would rule it out. The group construction explains why approximate agreement on the scale of normalized sums alone is insufficient. None of these notes increases the general multiplier or settles [Erdős problem 177](https://www.erdosproblems.com/177).

## Verification

The four papers are written proofs for review. They have not undergone external peer review. [Secant](lean/Secant.lean) checks the supporting-line inequality, the pathwise sum, the removal estimate and the forecasting gain. [Realize](lean/Realize.lean) checks the count of constraints, the probability and coupling bounds and the telescoping estimate. [Barrier](lean/Barrier.lean) checks two wave estimates. Lean does not certify the complete theorems.

The [finite examples](checks/Examples.py) check the four-sign distributions, complementary pairs through period 64 and the secant identities on 252 shifted rows. The [trace checks](checks/CheckTrace.py) cover 51,975 frequency cases and 2,795 examples of four cuts. The [logs](logs/) record the results.

From a built Mathlib project using Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, run the following with Python 3.10 or later and assertions enabled.

~~~sh
lake env sh /absolute/path/to/methods/checks/recheck.sh
~~~

Compile the individual LaTeX files three times with pdfLaTeX and keep the PDFs together. The [reading-copy script](checks/collect.py) needs PyMuPDF and a fresh destination path.
