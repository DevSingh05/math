# How rare can the rarest pair be?

Dev Pratap Singh · 1 January 2027 · Sixty-second edition

[Paper](Thresholds.pdf) · [LaTeX](Thresholds.tex) · [All editions](https://devsingh05.github.io/math/results/boolean-interpolation/) · [Checksums](SHA256SUMS)

Pick two spaces of possible top terms. Someone else gets to choose one nonzero top from each space and every lower coefficient of both polynomials. On a random input, how often do you still see each of 00, 01, 10 and 11?

With one sixty-fourth of the top layer per space, we can guarantee **more than 23.826376374314652447923650184414661%** for each pair, for all sufficiently large numbers of bits. The limiting upper bound is below **23.8263763743146549331581808%**. The gap is under **2.485235 × 10⁻¹⁵ percentage points**. The exact answer is open.

## When should a branch stop?

Last time we cut every branch of the tree at the same depth. What happens if some branches stop early and others go on?

There’s a tradeoff. Stopping too early leaves too little rank to cover the points we keep. [Theorem 201](Thresholds.pdf#page=424) makes this precise even if we choose each split after seeing all the earlier answers. Going too far costs us some of the highest-degree terms.

We use 512 stopping depths. [Theorem 199](Thresholds.pdf#page=423) closes **7.63455% of the gap** left by [edition 61](https://github.com/DevSingh05/math/tree/7bce642a4ece2a9b80cb9e5d78b7573c368e8f2b/boolean-interpolation/v61). [Proposition 204](Thresholds.pdf#page=427) bounds the mean rank increment on both sides, and [Proposition 205](Thresholds.pdf#page=428) shows why no single depth passing the same path test can match the new result in mean.

[Theorem 206](Thresholds.pdf#page=429) gives a surprising answer for the part of the gain we can count one leaf at a time. The best distribution of depths is unique. It has a density and uses arbitrarily late stopping times. [Theorem 207](Thresholds.pdf#page=432) gives a matching dual formula for that optimization.

There’s still more in the tree. The two child spans can intersect. [Corollary 208](Thresholds.pdf#page=432) proves that these intersections improve even on the optimum we just found. [Proposition 209](Thresholds.pdf#page=433) bounds how far the particular random construction can go under this test. The exact unrestricted value remains open.

## Can we keep the flats apart?

In the last few versions a point could land on several flats. We kept trying to work out how much to charge for it. This time we split the cube in half, turn the two halves independently, and repeat. Each point ends up in just one piece.

Even disjoint pieces can ask for the same linear conditions. [Lemma 196](Thresholds.pdf#page=418) shows that at each split we only have to count the overlap on one degree. We get the same recursion for two different quantities. One tells us whether two independent sets can cover almost every point we kept. The other measures how many top terms the construction leaves available. [Lemma 197](Thresholds.pdf#page=419) gives a way to follow both through all the splits.

[Theorem 195](Thresholds.pdf#page=418) closes **10.1197% of the gap** left by [edition 60](https://github.com/DevSingh05/math/tree/bcb52621c05c677281079213a759b1c1dfe1ce24/boolean-interpolation/v60). [Proposition 198](Thresholds.pdf#page=421) shows that even the best choices in the two earlier first-hit formulas cannot reach this result. We still do not know which construction is best among all possible patterns.

## What happens when a point belongs to several flats?

Read the list from the end at which we start the rank calculation. Give each point to the first flat that hits it. A point can now change hands when we insert another flat. [Theorem 190](Thresholds.pdf#page=409) shows how to keep track of the rank even when that change removes a point from the set being tested.

This gives a choice at every step. How many points should the new flat have to pay for, and is it worth allowing a small number of common ones? [Theorem 192](Thresholds.pdf#page=411) solves this particular optimization. The best choice has positive cost. Requiring zero cost everywhere gives a strictly weaker answer.

Then we asked why a flat should pay for a point already claimed by an earlier flat. [Theorem 193](Thresholds.pdf#page=415) uses the extra rank on the points left over. It improves on the optimum we just computed because it changes the rank estimate itself.

[Corollary 194](Thresholds.pdf#page=416) lowers the upper bound by more than 8.9 × 10⁻²⁷ in probability from the expression in [Theorem 185](Thresholds.pdf#page=400). The numerical change is small. The new upper bound is strictly below the best zero-cost expression in [Theorem 191](Thresholds.pdf#page=410). The lower guarantee from [Theorem 183](Thresholds.pdf#page=397) stays the same. A matching bound for arbitrary patterns is still missing.

## What do the two halves have in common?

Suppose someone tells you the same piece of information can be recovered using either half of an affine flat. What could that information be? Lower the degree by one and it has to vanish. That observation lets us charge the overlap to the last increase in rank. In a small example on four points it changes an estimate of 1/6 to the exact value of 1/8.

[Theorem 185](Thresholds.pdf#page=400) uses this observation every time we add a flat. We also change the first bit’s probability a little at points that lie on exactly one flat. Now the union can be so large that the old test fails even on the entire union. The new bound still holds.

The upper estimate falls by more than 4.87003612 × 10⁻¹⁸ in probability. [Theorem 183](Thresholds.pdf#page=397) raises the lower estimate by 2.04 × 10⁻²² by checking exactly where the earlier estimates carry positive weight. Together they close about **13.99% of the gap** left by [edition 58](https://github.com/DevSingh05/math/tree/b30d839bc309852451eeb8027ff3fa978ca57230/boolean-interpolation/v58).

## Can we use the same idea without flats?

Yes. [Theorem 184](Thresholds.pdf#page=399) first gives a finite error bound for replacing subsets by counts of hits. In [Theorem 187](Thresholds.pdf#page=404) we use the two halves for arbitrary patterns of linear tests. At each remaining point, sample how many forms to ask for. An expected rank calculation now replaces the previous family of inequalities up to an explicit error. [Corollary 188](Thresholds.pdf#page=407) gives the resulting limiting formula. We still have to optimize it.

## What if a hit depends on all the bits?

In the last construction, a test picked a few bits and asked whether they were all zero. We ended up with 277 lists of tests. Here we ask for several random parity equations to hold. Their common solutions form an affine flat.

The difficulty is that someone can look at the whole arrangement of flats before picking a subset where interpolation might fail. [Lemma 180](Thresholds.pdf#page=392) reduces that problem to counting how many flats of each size pass through a point. It suffices to check events that stay true when we add more hits.

Which sizes should we use? [Proposition 182](Thresholds.pdf#page=396) gives the best distribution under our sufficient tests. No finite choice attains that optimum, but finer and finer partitions approach it. The tests could still be losing something.

[Theorem 179](Thresholds.pdf#page=392) lowers the previous upper expression by more than 1.03828 × 10⁻¹⁸ in probability. For the other direction, a random cutoff sometimes lands below a degree we have already studied. Using the extra rank there raises the lower guarantee by 1.46875 × 10⁻²¹ in [Theorem 178](Thresholds.pdf#page=390). Together these changes close about 2.90% of the gap left in [edition 57](https://github.com/DevSingh05/math/tree/ed251fc9e6f6951aaf576580b5b77202d4977784/boolean-interpolation/v57).

## How far can we bias the scores?

A stronger bias makes an earlier degree useful, but it takes us past the range where we could bound the normal hazard rate point by point. What we need is its average on an interval. The interval is symmetric, which gives a little more room.

[Theorem 172](Thresholds.pdf#page=380) raises the lower guarantee by 3.3125 × 10⁻²¹ in probability over [Theorem 166](Thresholds.pdf#page=366). For the other end we carried the density through the calculation of how one cell pays for another. That let us add twelve lists, bringing the total to 277. [Theorem 173](Thresholds.pdf#page=381) lowers the upper expression from [Theorem 167](Thresholds.pdf#page=367) by more than 2.94977 × 10⁻²³ in probability.

## When is it worth counting a hit?

Suppose two types of hit use a shrinking set of selector coordinates. The second type carries twice the weight of the first. At some sizes the gain looks better when we see more hits of the second type. Yet the best increasing rule at leading order ignores both counts. Using the second count only starts to help at a later threshold.

[Theorem 176](Thresholds.pdf#page=386) computes which counts enter the rule and when. [Theorem 177](Thresholds.pdf#page=389) shows how each change appears in the curvature of the average gain. The example at the end gives the two thresholds explicitly. This calculation describes the limiting Gaussian model. The original fixed-width question is still open.

## Sixteen more lists

How much can we add to the construction without spoiling the estimates we already have? Each list gets credit only when it is the first one to succeed. That means we can put new lists at the end without changing the earlier calculations. The harder part is proving that the new lists still earn enough credit.

[Theorem 167](Thresholds.pdf#page=367) adds sixteen lists and checks the resulting 265-list construction. It lowers the upper expression by more than 1.98327 × 10⁻²² in probability from [Theorem 165](Thresholds.pdf#page=364). On the lower side we can use larger samples by controlling the rank error over a longer interval. [Theorem 166](Thresholds.pdf#page=366) raises the guarantee by 1.1125 × 10⁻²⁰ over [Theorem 164](Thresholds.pdf#page=362).

## How fast do the steps approach a grid?

Two sequences of step sizes can approach exactly the same arithmetic grid. For one sequence the leading term still oscillates. For the other it settles to a constant. The difference is how fast the steps approach that grid. [Theorem 168](Thresholds.pdf#page=369) gives the transition for the hit counts. [Theorem 170](Thresholds.pdf#page=373) uses it to compute the leading gain when the list lengths, probabilities and selector sizes all vary.

A second transition appears when the first segment shrinks. For the family in [Theorem 171](Thresholds.pdf#page=378), the selection rule must keep a decision when more hits arrive. Below a particular segment size this condition strictly reduces the leading gain compared with optimizing each row separately, even with the distinguished successes required in both calculations. At and above the threshold the two leading terms agree.

## What happens to the discarded cases?

Our earlier upper bound set aside a small fraction of the cases with a lot of hits. On the lowest layers we can give every point the same price. That covers even the cases with arbitrarily many hits. The construction stays the same, and the cost of repairing it now tends to zero.

[Theorem 165](Thresholds.pdf#page=364) uses this observation and keeps more digits of the existing calculation. The upper expression drops by more than 1.11683 × 10⁻²⁵ in probability from [Theorem 160](Thresholds.pdf#page=351).

The larger gain is on the lower side. The worst place for the curve to bend depends on which error we are estimating. To bound the combined error, it suffices to check two endpoints. [Theorem 164](Thresholds.pdf#page=362) raises the guaranteed frequency by 7.9375 × 10⁻²¹ over [Theorem 159](Thresholds.pdf#page=348).

## When two hits leave a deficit

In the new construction, one of the two-hit cases has a deficit. Take a discarded hit on list 68 and a retained hit on list 69, with no other hits through list 69. Even an upper estimate for their signed balance is negative.

The useful observation is that a rule taking this case has to take some cases with more hits too. [Theorem 160](Thresholds.pdf#page=351) passes surplus from four hits to three and then to two. This lets us increase the total raw mass on the first four segments from 1.80 to 2.36. The upper expression falls by more than 8.10622 × 10⁻²² in probability from [Theorem 156](Thresholds.pdf#page=340).

On the lower side, we now use the amount by which the rank error rises above a straight line in two different estimates. [Theorem 159](Thresholds.pdf#page=348) raises the guaranteed frequency by 2.96875 × 10⁻²¹ in probability over [Theorem 158](Thresholds.pdf#page=346).

## Can rounding change the leading term?

It can, even for an arbitrarily small gain. Consider two lists of equal length with retention probabilities 1/2 and 2/3. They use the same selector coordinates in our example. Add a much sparser list. After taking out the rate of decay, the gain approaches a constant between 1.46418057 and 1.46418058. Change the first two probabilities to 1/2 and 1/2 and split their selector coordinates as in the second example. Now the factor oscillates with least period log 2 in the phase H.

[Theorem 161](Thresholds.pdf#page=353) gives finite tests for the different ways a gain can first appear as the list masses shrink with their lengths. [Theorem 162](Thresholds.pdf#page=357) computes the leading factor when only counts tending to infinity matter. [Theorem 163](Thresholds.pdf#page=359) proves when the oscillation survives averaging. These results concern the limiting Gaussian rank calculation. The exact fixed-width interpolation guarantee remains open.

## Where does the curve bend?

One error term shows up twice in the lower bound. We need it when we average over selector coordinates, and we need it again when we replace part of a concave curve by a straight line.

Draw the curve with short straight segments. A bend outside the interval we are straightening has no effect on the second calculation. For the bends inside that interval we can use a smaller estimate in the first calculation. Keeping track of where the bends occur lets us improve the guarantee.

[Theorem 158](Thresholds.pdf#page=346) raises the lower bound by 1.453125 × 10⁻²⁰ in probability over [Theorem 155](Thresholds.pdf#page=339). [Theorem 156](Thresholds.pdf#page=340) still gives the upper bound.

## Which scores are worth worrying about?

The largest gain in this edition comes from a simple question. If a point gets a particularly good score, how likely is it to miss out on a place in the basis? [Lemma 154](Thresholds.pdf#page=338) makes those scores more common by changing the sampling law. Even then, missing out is rare. This lets us spend the effort on a much shorter interval of scores. [Theorem 155](Thresholds.pdf#page=339) raises the guarantee by 1.40625 × 10⁻²⁰ in probability over [Theorem 152](Thresholds.pdf#page=334).

For the upper bound, we kept track of the individual lengths of the lists in the cases of two and three hits. [Theorem 156](Thresholds.pdf#page=340) lowers the expression from [Theorem 153](Thresholds.pdf#page=336) by more than 1.84173 × 10⁻²¹, including the increase in the repair cost.

## What changes when we split the lists?

Take two lists with the same retention probability. Give the first one twice the mass of the second and make both increasingly sparse. How much can a third, much sparser list help? If the first two lists use the same selector coordinates, the logarithm of that gain divided by the square of the sparsity parameter tends to −25/18 in our example. Let the first list use just one nineteenth of those coordinates and the limit changes to −215/126.

[Theorem 157](Thresholds.pdf#page=342) computes this rate and the accompanying power for any fixed number of distinguished lists under the assumptions of Section 118. The theorem gives the order of the gain up to constant factors. The exact interpolation value is still open.

## Two ways to narrow the interval

In the lower bound we used to be careful never to spend more than we had at any score. That meant passing up a useful comparison even if we ran short at only a few scores. The first step in [Theorem 152](Thresholds.pdf#page=334) is to bound the integral of the absolute error. Now we can let the difference change sign. With just two strengths of bias we can raise the guarantee by 5.625 × 10⁻²¹ in probability over [Theorem 130](Thresholds.pdf#page=290).

On the other side, consider two hits. The proof used to price both with the worst threshold in an interval. We can divide the interval into eight parts and take the average of the eight separate lower estimates. That gives us room to keep a smaller fraction of the hits on the first three segments. [Theorem 153](Thresholds.pdf#page=336) lowers the upper bound by more than 1.12133 × 10⁻²¹ in probability from the expression in [Theorem 151](Thresholds.pdf#page=331).

## When does another list help?

Suppose the first list gets sparser and every other list gets sparser still. Look at a single hit in an extra list. Would we use it if the first list got no hits? What if the first list got one hit, but we discarded it?

[Theorem 150](Thresholds.pdf#page=327) turns those two questions per list into a formula for the gain. A passing comparison gives a power law. Even equality counts, though it costs one extra power. If every comparison fails, the gain is smaller than every power. Then we wait for roughly a constant times the square of the log of the inverse first mass. The constant and the oscillation from rounding the count survive adding any fixed number of sparser lists.

There is a reason it is easy to miss those changes. Hold the counts fixed and the decision eventually settles down, however fast the different masses go to zero. [Theorem 148](Thresholds.pdf#page=325) proves this even at ties. [Corollary 149](Thresholds.pdf#page=326) gives a finite test for whether one rule eventually works at all counts at once.

For the original question, splitting one group across two selector sizes lets us fit more tests into the construction. [Theorem 151](Thresholds.pdf#page=331) lowers the upper estimate by more than 2.3649215 × 10⁻²¹ in probability from the expression in [Theorem 146](Thresholds.pdf#page=321). [Theorem 130](Thresholds.pdf#page=290) still gives the lower estimate.

## How often does the best rule change?

Take two lists and keep making them sparser. In our example the best decision changes infinitely often. Each time, we have to wait for one more hit in the first list before we use the second one.

[Theorem 145](Thresholds.pdf#page=317) gives the switching rule and computes the gain. It gets smaller than every power of the first list’s mass. Even so, the rounding of the hit count leaves a measurable oscillation. With two distinct selector segments, the largest value of the periodic factor is a little over 6% above its smallest.

For a fixed range of positive masses the picture is different. [Theorem 143](Thresholds.pdf#page=314) divides each compact parameter box into finitely many regions of constant optimal decisions. [Corollary 144](Thresholds.pdf#page=317) describes the rule when one list gets very large.

For the original interpolation question we gave more mass to the first three groups. [Theorem 146](Thresholds.pdf#page=321) lowers the upper estimate by more than 2.784619 × 10⁻²¹ in probability from the expression in [Theorem 142](Thresholds.pdf#page=311). The lower estimate in [Theorem 130](Thresholds.pdf#page=290) stays the same.

## When can we stop counting?

The last version let us keep one bit per list once we knew the number of hits. But that number can be arbitrarily large. Could one more hit still change the answer?

[Theorem 138](Thresholds.pdf#page=306) gives a cutoff for any fixed system of nested lists. Above it, extra hits cannot change an optimal decision. They still affect the probabilities, so we keep them in the averages. [Corollary 139](Thresholds.pdf#page=309) puts the entire limiting rank test into one finite minimum cut. The graph can be enormous and its capacities are real numbers.

There is also a reason to take rare events seriously. Pick any nonempty proper subset of the lists and accept a point if one of those lists succeeds. That rule always misses a way to increase the defect. The proof shows where to find it, far out in the counts.

For the interpolation bound, [Theorem 142](Thresholds.pdf#page=311) splits the tests into four groups and keeps track of pairs of hits that were previously left out of the estimate. The upper expression falls by more than 1.70027 × 10⁻²¹ in probability from the expression in [Theorem 137](Thresholds.pdf#page=304). The lower bound in [Theorem 130](Thresholds.pdf#page=290) stays the same.

## How much of each list do we need to remember?

Suppose eight tests in a list hit a point. Should it matter whether we kept one of those tests or all eight?

For the rank test, one bit is enough once we know the original count. We only need to know whether we kept any of the eight. We can even use the same rule at every base score. [Theorem 132](Thresholds.pdf#page=297) gives the exact limiting test for nested groups. [Theorem 133](Thresholds.pdf#page=299) proves the reduction.

There is a catch. If we fix the counts we can just check the first group, then the first two groups, and so on. Doing that for each count can miss a real obstruction when the choices have to fit together. [Proposition 136](Thresholds.pdf#page=303) gives a two-list example.

For the original question [Theorem 137](Thresholds.pdf#page=304) uses a larger selector segment. The upper estimate falls by more than 5.1087 × 10⁻²¹ in probability from the expression in [Theorem 131](Thresholds.pdf#page=292). The lower estimate from [Theorem 130](Thresholds.pdf#page=290) is unchanged.

## What if the bias works against us?

In the last version a higher threshold and a small bias both helped. Now the inputs can have different distributions and the bias can hurt. Which effect wins?

[Theorem 129](Thresholds.pdf#page=288) gives a formula for the sharp change on the normal quantile scale, under the variance assumption in the paper. An example on page 290 shows why adding up threshold indicators can miss the worst case. There it helps to keep the actual values near zero and clip the two ends.

For the interpolation problem we went back to the favorable case. Using three strengths of the bias lets us choose how far back in degree to start each comparison. [Theorem 130](Thresholds.pdf#page=290) raises the lower estimate by 1.00625 × 10⁻²⁰ in probability over [Theorem 127](Thresholds.pdf#page=283).

The construction at the other end now divides its tests into three groups. The middle group can use some of the rank that the first group leaves free, then pass what remains to the last group. [Theorem 131](Thresholds.pdf#page=292) lowers the upper estimate by more than 7.1379 × 10⁻²¹ in probability from [Theorem 128](Thresholds.pdf#page=286).

## What if the scores lean a little in our favor?

Imagine trying to get a sum below a threshold. We can raise the threshold, or we can make small inputs a little more likely. How much do we gain by doing both?

[Theorem 126](Thresholds.pdf#page=282) answers that question for monotone functions when changing one input has a bounded effect. In the sharp examples we just add up signs. Depending on the size of the bias, it pays to ignore some of the inputs.

We use that comparison to count part of the contribution at an earlier degree. [Theorem 127](Thresholds.pdf#page=283) raises the lower estimate by 2.625 × 10⁻²⁰ in probability over [Theorem 123](Thresholds.pdf#page=273). The exact interpolation bound is still open.

On the other side, [Theorem 124](Thresholds.pdf#page=276) already gave a formula for the rank left after the first tests. We simplified that formula too early. Carrying it through to the later tests lets us shorten the lists. [Theorem 128](Thresholds.pdf#page=286) lowers the upper estimate by more than 1.2039 × 10⁻²⁰ in probability.

## How much should we keep from each sample?

We used to take two samples at each degree. This time we take eleven. The useful part varies with the degree, so we choose how much to keep each time. The trick is to find one decreasing function that pays for all those choices. Its total drop is at most its starting value.

[Theorem 123](Thresholds.pdf#page=273) raises the lower estimate by 3.34375 × 10⁻²⁰ in probability over [Theorem 117](Thresholds.pdf#page=262). The integer table in [stopdegree.py](checks/stopdegree.py) records all the choices.

The other end moved too. What if a few of the tests make the same decision on several slices? [Theorem 124](Thresholds.pdf#page=276) uses that construction to lower the upper estimate by more than 1.6801 × 10⁻²¹ in probability from [Theorem 110](Thresholds.pdf#page=240).

[Theorem 125](Thresholds.pdf#page=279) removes the restrictions on lengths and total intensity for a different family of lists. Those lists make independent choices across slices. The shared decisions in Theorem 124 fall outside that hypothesis.

## What did we throw away?

Last time we chose a set of coordinates, kept a small sample and used the distances in that sample. Here we save an intermediate sample too. When a point falls outside the range where the last sample helps, the earlier one can still tell us something.

[Theorem 117](Thresholds.pdf#page=262) keeps track of that information and subtracts the part of the error we have already paid for. The lower estimate rises by 3.125 × 10⁻²⁰ in probability over [Theorem 115](Thresholds.pdf#page=255).

We also sorted the random lists in two ways to see how much of their mass could be responsible for the largest errors. [Theorem 118](Thresholds.pdf#page=265) lowers the uniform ceiling on the rank derivative from 3 × 10⁻¹⁵ to 1.8 × 10⁻¹⁵ for independent choices under the same deficit test. [Proposition 121](Thresholds.pdf#page=271) allows choices within a slice to depend on one another in two narrower parameter ranges. The upper estimate for the original interpolation question is unchanged.

## Can both tails be that bad?

In the sampling argument we have to pay for two tails of a normal distribution. We had allowed each tail to choose the mean that made it most expensive. They come from the same draw, so they have to agree on the mean. [Theorem 115](Thresholds.pdf#page=255) uses this saving to raise the lower estimate by 9.375 × 10⁻²¹ in probability over [Theorem 113](Thresholds.pdf#page=248).

The other question was how much further we could get with the random lists used for the upper bound. In the previous edition we had to stop at a retention probability of one half. Above that, one hit can be enough even at a positive selector score.

[Theorem 116](Thresholds.pdf#page=257) now covers the full range of retention probabilities. For any fixed finite system of independently thinned lists that passes the deficit test, the rank derivative on the opposite layer is below 3 × 10⁻¹⁵. The more specialized estimates in [Proposition 112](Thresholds.pdf#page=246) still give smaller numbers in their ranges. The exact answer to the interpolation question remains open.

## Why pick the coordinates twice?

To compare two degrees, we pick a few coordinates and count how many differ from a random center. There are two ways to get the same sample. We can pick the coordinates in one go, or we can first select about half of them and then keep a small fraction of that set.

The second draw spreads out an error that could otherwise fall on just the distances we care about. [Theorem 113](Thresholds.pdf#page=248) uses that extra information to raise the lower estimate by 3.125 × 10⁻²⁰ in probability over [Theorem 111](Thresholds.pdf#page=241).

On the other side, we used to need restrictions on the lengths of the lists and the number of hits we expected. [Proposition 114](Thresholds.pdf#page=251) removes both. It bounds the rank derivative for any fixed finite collection of independently thinned lists that meets the deficit test, as long as each retention probability is at most one half. [Proposition 112](Thresholds.pdf#page=246) still gives sharper numbers in its narrower ranges. The upper estimate for the original problem stays the same.

## What can one extra degree buy?

Move the center of a Hamming ball one bit farther away from a point. Some of the other points may now come before it in the distance order. If a polynomial separated our point from its old neighbors, multiplying by a single bit indicator takes care of the new ones. That costs just one degree.

[Theorem 111](Thresholds.pdf#page=241) follows that change through many layers. We also keep track of which part of the rank curve accounts for the error. The same curve has to work at every degree. Using this fact raises the lower estimate by 2.28125 × 10⁻²⁰ in probability over [Theorem 109](Thresholds.pdf#page=237).

Could we get all the way there by adding more lists to the upper construction? [Proposition 112](Thresholds.pdf#page=246) puts a ceiling on the rank derivative that drives that construction. It covers any fixed finite number of independently thinned lists within the stated parameter ranges, including the 249 lists in [Theorem 110](Thresholds.pdf#page=240). The upper bound for the original problem stays the same.

## Where should we stop?

We compare two ranks at different degrees. In the last few proofs we kept the intermediate degree fixed at the value that works best for a simpler problem. Moving it makes the first estimate worse. It also brings the two ranks closer together, where the next estimate works better. [Theorem 109](Thresholds.pdf#page=237) shows that the second effect wins. The lower bound goes up by 1.15625 × 10⁻²⁰ in probability.

There is a small saving on the other side too. When several of the random subcubes cover a point, look at just one extra hit. If its weight is small we get a better price. A larger weight tells us the subcube has more coordinates fixed. Either piece of information helps. [Theorem 110](Thresholds.pdf#page=240) uses 249 lists and lowers the previous upper estimate by more than 1.3219 × 10⁻²² in probability.

## Can we use the same gain twice?

In the last proof we drew a line between two estimates. At the left endpoint we already knew the true value was a little better than our starting estimate. We took advantage of that fact at the end of the proof. What happens if we keep it in the calculation from the start?

[Theorem 108](Thresholds.pdf#page=235) shows that the same gain helps at the right endpoint too. There is no double counting. The points that contribute to one error are left out of the other. The new integral depends linearly on the gain, up to a constant, so we only need two evaluations to see how it changes.

We also split the calculation into eleven intervals, adjusting how many bits to inspect as we go. The lower estimate rises by 1.875 × 10⁻²⁰ in probability over [Theorem 104](Thresholds.pdf#page=228). We keep the upper estimate from [Theorem 107](Thresholds.pdf#page=233). The exact limit is still open.

## What does the second bit still tell us?

At some points of the cube, we already know one linear combination of the two output bits. Once we fix that combination, how much freedom do we have left?

In earlier estimates we measured that freedom by comparing with a single polynomial. This time we keep the equations in place and count only the extra information. That creates a new problem. Averaging over smaller cubes can change the cost of the equations themselves. [Lemma 105](Thresholds.pdf#page=228) identifies the loss and [Lemma 106](Thresholds.pdf#page=229) bounds it. The key to making the numbers work is that two sources of error share a budget. If one is large, the other has to be small.

[Theorem 104](Thresholds.pdf#page=228) raises the previous lower estimate by 4.0625 × 10⁻²⁰ in probability. This more than doubles the margin we had proved over the scalar formula in [Theorem 80](Thresholds.pdf#page=165).

On the upper side, [Theorem 107](Thresholds.pdf#page=233) uses five retention probabilities and 210 lengths. Shorter tests get fewer chances to count. This brings the upper estimate down by more than 3.0974 × 10⁻²² in probability.

Together the changes close about 0.113% of the gap left in edition 36. The exact answer is still open.

## How much did we lose by throwing points away?

We used to set aside a group of points where the rank was especially low. That made the estimates easier to compare. It also cost us more than we realized.

This time we keep those points in the calculation. [Lemma 102](Thresholds.pdf#page=220) tracks what they contribute. Much of it cancels when we compare the two sides of the inequality from the previous edition. We can bound the part that survives.

The next step is to split a short stretch of the rank curve into four intervals. We choose a different fraction of the bits to inspect on each interval and carry the gain from one to the next. The table on [page 225](Thresholds.pdf#page=225) shows the four steps.

[Theorem 101](Thresholds.pdf#page=220) puts the limiting guarantee at least 3.125 × 10⁻²⁰ above the exact scalar expression of [Theorem 80](Thresholds.pdf#page=165). The increase over the previous lower estimate is 3.124999375 × 10⁻²⁰ in probability.

For the upper estimate, the longer tests now get up to three chances to count. Seeing a large number of hits is itself rare in part of the cube. Factoring that into the error estimate lets us use 118 lengths. [Theorem 103](Thresholds.pdf#page=226) lowers the upper estimate by more than 4.06 × 10⁻²² in probability. Together, the two improvements close about 0.0874% of the previous gap.

## Which bits should we look at?

In the last edition we picked a small fraction of the input bits at random. We still want a random sample, but we also want it to tell us as much as possible about the order in which points enter a basis.

We can get both. Give each bit a random score between −1 and 1. Choose the sample from the bits with the largest absolute scores. Every set of the right size is still equally likely, and the signs are still fair. [Lemma 95](Thresholds.pdf#page=207) shows what we gain from choosing the sample this way.

[Theorem 96](Thresholds.pdf#page=209) puts the lower guarantee at least 6.25 × 10⁻²⁷ above the exact scalar expression in [Theorem 80](Thresholds.pdf#page=165), in probability. We had already ruled out equality in [Theorem 90](Thresholds.pdf#page=199). The previous explicit margin was just 10⁻⁷⁹/32. The stronger estimate changes the printed digits for the first time since edition 31.

On the other side, we used to keep every test with the same probability. Now the longer tests get a second chance. [Theorem 97](Thresholds.pdf#page=213) uses 97 lengths and lowers the upper estimate by more than 3.6469 × 10⁻²¹ in probability.

## What can one slope tell us?

Plot the fraction of independent evaluations on a set of points as the allowed degree increases. [Theorem 98](Thresholds.pdf#page=215) and [Theorem 100](Thresholds.pdf#page=218) relate the slope at a point to the rest of that graph. If the slope meets the first estimate with equality in the sense of [Corollary 99](Thresholds.pdf#page=217), the graph is determined at every higher rate by the distribution of the starting probabilities.

This extends the earlier result in [Lemma 89](Thresholds.pdf#page=198), where the starting probabilities were all the same and we needed equality over an interval. We still do not know which graph gives the exact guarantee for two spaces of share 1/64.

## The two samples from edition 33

Pick a set of points in a cube. Give each point an independent random number between zero and one. Keep the points below one cutoff, then raise the cutoff and take a second look. We measure three ranks, one on the original set and one on each sample.

[Theorem 87](Thresholds.pdf#page=188) tells us how to combine those numbers. The two-sample test is what lets us turn the obstruction for sets into a result about the original pair of polynomials. [Theorem 88](Thresholds.pdf#page=196) used twenty lengths to improve the earlier upper estimate.

## How many tests should we keep?

Last time we kept each test with probability one half. This time we keep it with probability **one in 64**. That leaves a problem. Some ways of hitting the same point more than once now fall short of the rank we need. We can cover the shortfall by grouping them with cases that have one extra hit.

[Theorem 83](Thresholds.pdf#page=178) lowers the upper estimate by more than 1.65 × 10⁻¹⁹ in probability. The lower guarantee is unchanged. [Theorem 82](Thresholds.pdf#page=176) gives a separate way to check a choice of lists. A finite minimum cut approximates its worst limiting rank deficiency to any desired accuracy.

Can these constructions reach the lower estimate? [Theorem 85](Thresholds.pdf#page=183) rules that out if the untested set is closed under taking subsets, even after an affine change of variables. [Theorem 86](Thresholds.pdf#page=185) gives a related obstruction for typical independent slices of this kind. The size of that separation is unknown. The unrestricted problem remains open.

## What if each slice gets its own list?

We used to pick a list of subcubes once and use it everywhere. This time we reserve some bits as selectors. For each setting of those bits we toss a fresh coin for every test on the list. Heads, we keep it. Tails, we skip it.

[Theorem 81](Thresholds.pdf#page=172) shows that this beats even the best upper estimate allowed by the earlier finite-list model. The saving is more than 1.89 × 10⁻²⁰ in probability. The proof has to work for every subset of the points we kept, including subsets chosen after seeing the coin tosses.

On the other side, [Theorem 79](Thresholds.pdf#page=164) lets us describe the untested sites with two numbers each. [Theorem 80](Thresholds.pdf#page=165) raises the lower guarantee and gives the exact optimum in a simpler model of the ranks. That model allows rank patterns that actual Boolean evaluations cannot have. We still need to close the gap for the original spaces.

## Do 100 and 101 bits lead to different limits?

Start with 100 bits and keep quadrupling. Now do the same from 101. We knew each sequence settled down, but the limits could have been different.

[Theorem 78](Thresholds.pdf#page=156) shows they are equal. In fact the optimum converges along every sequence of bit counts tending to infinity.

The key is to compare sizes related by a factor of nine, up to powers of four. Once we can do that, continuity does the rest. The hard part was getting enough information out of triples of bits. It led to a question about binary matrices. Every matrix in the tensor powers we use is singular, yet the fraction of missing rank can go to zero.

[Section 60.5](Thresholds.pdf#page=162) gives the common limit as an infimum of finite upper bounds. We still need to evaluate it. [Theorem 77](Thresholds.pdf#page=156) also raises the lower guarantee by just over 10⁻²⁹ in probability.

## How accurate is the formula on a finite cube?

The earlier argument said the error goes to zero. [Theorem 75](Thresholds.pdf#page=147) now gives a rate. With w ordinary bits, the difference between the best guarantee and the finite product formula is at most a constant times w^(−1/30) for sufficiently large w. This is a slow rate. It gives no new digits in the percentage above.

One step was to look at what happens when we reveal a few values before sampling an affine flat. The earlier proof averaged over many dimensions. Keeping track of one dimension at a time improves the bound in [Lemma 49](Thresholds.pdf#page=80) from 67λ^(1/3) to 32√λ, where λ is the square root of the number of bits divided by the codimension.

We also know more about what happens if we start quadrupling at 101 bits instead of 100. [Theorem 76](Thresholds.pdf#page=153) bounds how far the limits can move as the ratio of the starting sizes tends to one. Theorem 78 now shows that the starting size makes no difference.

## What happens when we quadruple the number of bits?

Start with 100 bits and go to 400, then 1,600, then 6,400, and so on. [Theorem 73](Thresholds.pdf#page=141) shows that the best guarantee converges along this sequence. The same holds for any starting size. Theorem 78 shows that all those limits coincide.

The proof groups the bits in pairs and multiplies the bits within each pair. This lets us compare the optimization on four times as many bits with the original one. The errors add up to a finite amount even if we repeat the comparison forever.

[Theorem 72](Thresholds.pdf#page=139) raises the lower guarantee by just over 1.26 × 10⁻²⁴ in probability. [Theorem 74](Thresholds.pdf#page=144) lowers the upper estimate by an amount too small to change its printed digits. It also shows that every finite list in the construction can be improved.

## Does the formula work at the rate we actually need?

Yes. The earlier proof left a countable set of possible exceptions. [Theorem 70](Thresholds.pdf#page=131) removes that qualification for our two spaces, each with one sixty-fourth of the top layer. It works for equal shares with sum at most one third whenever the unrestricted full-entropy density is positive.

We can replace the original choice of two spaces by an optimization over independent pairs of bits, one pair at each input. The two problems differ by an error that tends to zero as the number of bits grows. The trick is to change coordinates independently on many smaller cubes, then repeat the operation to control the degree we need.

This identifies the lower and upper limits separately. We now know that these limits coincide. Evaluating the formula remains open.

[Theorem 71](Thresholds.pdf#page=137) improves the upper estimate by enlarging only the short lists. The change is too small to affect the printed percentages. The lower guarantee is unchanged.

## What happens as the two spaces get smaller?

A dimension count gives us a pair of top terms, but one of them might be zero. We need both entries to be nonzero. [Lemma 66](Thresholds.pdf#page=125) shows how to get the extra control we need. Add a single bit and, on one half of the cube, add the first output to the second modulo two.

This gives an exact formula for the first-order loss as the two equal shares shrink to zero. [Theorem 65](Thresholds.pdf#page=124) treats the lower and upper limits separately. [Theorem 69](Thresholds.pdf#page=130) also gives a formula at fixed positive shares for all but at most countably many rates. [Theorem 70](Thresholds.pdf#page=131) now covers the rate for our example.

At one sixty-fourth we also improve the upper estimate. [Theorem 64](Thresholds.pdf#page=121) starts from a larger family of subcubes, samples smaller families inside it and averages their rank bounds. The improvement covers both constructions from v25. It is too small to change the percentages above. The printed lower guarantee is unchanged.

## Can a finite list beat the best continuous path?

Yes. [Theorem 60](Thresholds.pdf#page=109) found the best path when both tests have to pass at every step. It left open what a finite family could do if we checked it another way.

[Theorem 62](Thresholds.pdf#page=113) uses the same subcubes in different orders. Moving one group ahead of another changes how much rank is available to each group. We can spend some of that rank earlier and still cover the cost later. The proof gives a strict gain without estimating its size.

[Theorem 63](Thresholds.pdf#page=118) gives a second way past the same benchmark. We allow a tiny amount of overlap on the first few lists. This time there is an explicit estimate, too small to change the displayed upper percentage. We do not know which construction gives the smaller upper bound.

On the lower side, [Theorem 61](Thresholds.pdf#page=112) keeps partial contributions that the previous count discarded. This increases the guarantee by more than 1.95 × 10⁻²³ in probability.

## How much does an extra test cost?

A test tells us something at both of the degrees used in the proof. What matters is how much more we learn at the higher degree. [Theorem 58](Thresholds.pdf#page=103) keeps track of that difference. We add tests in two stages, first when their cost is tiny and again when we have enough information to cover a higher cost. This closes just over 30% of the gap left by edition 23.

The other end of the interval changes by a much smaller amount. Making the first word favor zero on one part of the cube changes which inputs we see on the parts that follow. [Theorem 59](Thresholds.pdf#page=107) uses that change to improve the upper estimate.

[Theorem 60](Thresholds.pdf#page=109) gives the best continuous choice of lengths when we check both tail conditions at every step. It improves the upper expression again. This optimization is exact within those local tests. It leaves open what happens with other constructions or when we only test a whole list at once.

## What can a single bit tell us?

Suppose 11 almost never appears. If the first bit is fair, then on half the inputs we can almost predict the second bit. There is a similar argument if the second bit is fair, or if their sum modulo two is fair.

[Theorem 57](Thresholds.pdf#page=101) uses this observation to decide where to add new tests. It also keeps the full rank at the first of two complementary degrees. Together these changes close more than 99.6% of the gap left by edition 22.

## What if we try all three tests?

There are three bits we can test at a point. We can ask for the first output, the second output, or their sum modulo two. If we can add tests at many points while learning very few new bits, we do that first.

[Theorem 55](Thresholds.pdf#page=95) deals with the points left over. All three choices now cost something, even if the cost is tiny. Putting the tests in order lets us track how often each gives new information as the degree increases. At two complementary degrees their combined rank runs up against an orthogonality constraint. This closes more than 99.8% of the gap left in edition 21.

[Theorem 56](Thresholds.pdf#page=98) makes a much smaller improvement at the other end. It uses the different shapes of the two tails of a distribution to work out how often we can afford to favor zero. The change in the upper bound only shows up beyond the digits printed here.

## What do the two rows tell us together?

The last proof allowed each row of values a certain amount of freedom. [Theorem 53](Thresholds.pdf#page=88) uses the fact that the rows have to satisfy the same equations. At the middle degree an alternating sum vanishes. That puts a limit on how many independent values can be left at all the remaining sites together. A second comparison runs the argument in opposite directions at two complementary degrees. These constraints remove about 65% of the gap left in edition 20.

There is a smaller change at the other end. [Theorem 54](Thresholds.pdf#page=92) uses some of the freedom in the first word to make zeros slightly more likely. Then the second word has fewer places to avoid. This gets past the supremum for the earlier construction, which used an independent half-sample. The supremum in Theorem 47 still applies to that original model.

## What changes if we stop earlier?

We fix some input bits and count how many choices of top terms can remain. The previous proof used the same parameter for when to stop and how to count. [Theorem 52](Thresholds.pdf#page=87) separates those choices. Stopping earlier gives a steeper estimate for the growth of rank. We also keep part of the rank surplus until the last step. Together these changes remove about three quarters of the gap left by edition 19.

The new stopping rate is very close to the starting rate. Their separation is fixed before the number of variables grows. The proof gives no explicit minimum number of variables.

## What closed most of the gap?

The hard part was counting the choices of top terms. If we count every way to fill in the lower terms, we count some choices many times. To remove the extra copies we need to keep track of two nested spaces of polynomials.

We also have to deal with dependence. Knowing a few values of a polynomial can tell us a lot about the remaining ones. [Lemma 49](Thresholds.pdf#page=80) shows that we can reveal a vanishing fraction of the values and then study a random affine flat. On average, the dependence left inside that flat costs a vanishing number of bits per position. Different positions can still have different distributions.

[Theorem 50](Thresholds.pdf#page=81) handles those different distributions. [Lemma 51](Thresholds.pdf#page=83) compares the two ranks. The last step charges the error only to the amount of entropy missing from the two classes. At these widths that saves a factor of 32. [Theorem 48](Thresholds.pdf#page=79) gives the resulting interval, less than 0.0000000116 percentage points wide. The proof does not give a specific dimension where the guarantee starts.

## What if we keep adding lists?

Edition 17 used 128 lists of random subcubes. We now know exactly how far that idea can go. [Theorem 47](Thresholds.pdf#page=75) gives an integral equation for the supremum. No fixed finite collection attains it.

With 5,120 lists, the available fraction of top terms is above 3.0300720 × 10⁻¹⁷. The supremum for the random lists is below 3.0300728 × 10⁻¹⁷. At one sixty-fourth per space the construction lowers the upper bound in Theorem 42 by about 1.13 × 10⁻²² in probability. The displayed percentages stay the same. The exact answer for unrestricted pairs of spaces is open.

[Theorem 45](Thresholds.pdf#page=73) asks a different question. Suppose that on every part of a chosen support, at least half of the evaluations are independent, up to a vanishing error. How many more become independent as the degree rises? Ordering the points at random gives a Gaussian bound. It works for arbitrary supports and reduces the earlier upper estimate on the opposite layer from 1.535 × 10⁻¹⁴ to below 4.769 × 10⁻¹⁵.

## How much room did the walk leave?

The walk in edition 16 gave us a set of inputs where one polynomial could take the value one without forcing many common ones. We can accommodate more top terms by combining small subcubes. Each subcube fixes a handful of bits to zero. The issue is whether we can still make the second polynomial vanish where we need it to.

[Theorem 43](Thresholds.pdf#page=68) gives an exact test for this construction. Sort the lists of random subsets by size. Check the first list, then the first two, and so on. Each step requires comparing two integrals. With 128 lists, [Theorem 42](Thresholds.pdf#page=67) lowers the previous upper bound by about **2.33 × 10⁻¹⁹** in probability. The difference is too small to see in the percentages above.

In edition 17, in the formula below at C = 2 replace exp(−64) by 3.0286 × 10⁻¹⁷. [Theorem 44](Thresholds.pdf#page=71) limits how far this approach can go for sets closed under taking subsets. It also gives the leading exponential rate of the fraction of available terms as the degree displacement grows. The unrestricted optimum remains open.

## Could the earlier shortening bound be exact?

No. [Theorem 38](Thresholds.pdf#page=63) rules it out. The difference is tiny. In edition 16 the upper bound dropped by about 1.23 × 10⁻³⁰ in probability, so all the percentages above look the same.

Here is where the difference comes from. The old proof made a polynomial vanish on some whole slices of the cube. We can let it have a few ones there if we can make the other polynomial vanish at almost all of those ones. A walk picks out the top terms that give us this extra freedom.

If the two shares of the top layer add up to a, the earlier upper bound was p times the positive part of 1 − a. In the walk formula replace a by a/(1 − exp(−16C²)). Here p is the smaller entropy root defined on page one. The limit is zero whenever a ≥ 1 − exp(−16C²) for C positive. The exact answer at a = 1/32 and C = 2 remains open.

[Corollary 40](Thresholds.pdf#page=65) explains why counting classes as in the union problem would give a false estimate for intersections. [Theorem 41](Thresholds.pdf#page=65) answers a separate sampling question. At full class entropy and near the minimum overlap, the sharp fraction for sublinear divergence is (s − R)/(1 − R).

## What did we leave out of the count?

The earlier proof tracked a surplus on a selected set. The positions left outside that set tell us how large the surplus must be. [Theorem 35](Thresholds.pdf#page=58) keeps this information in four estimates at once. That adds 0.0000019 percentage points to the guarantee. The gap is below **0.003485 percentage points**.

## How much can a random sample tell us?

[Theorem 36](Thresholds.pdf#page=60) bounds how far the sampled pairs can be from independent draws. At full class entropy and near the minimum overlap, [Theorem 37](Thresholds.pdf#page=62) lets each position be observed through the same random channel. In the example with upper rate 1 − R we can sample more than 99.996815% of the positions while the relative entropy per original position still tends to zero. That example has extra hypotheses. The unrestricted fixed-width optimum remains open.

## Where did the extra digits come from?

The two estimates in edition 13 allowed nine cases. If we choose the sets in the right order, four of those cases can never occur. We can also use a little of the second estimate’s surplus to cover a shortfall in the first. [Theorem 32](Thresholds.pdf#page=53) gives a small gain of 0.0000021 percentage points. The gap is below **0.003487 percentage points**.

## What changes if we know where the overlap is small?

[Lemma 33](Thresholds.pdf#page=55) lets us stop the entropy calculation at different stages in two parts of the cube. For a family with the required entropy, suppose we can find a region covering one input in 32 where the overlap and rank excess are both negligible in the sense of Section 25. [Theorem 34](Thresholds.pdf#page=56) then gives a limiting mean overlap above 23.826013%. We do not know whether arbitrary families have such a region. The unrestricted guarantee is the one in Theorem 32.

## What if both estimates fail?

The proof has to cover a range of rank values. Pick one cutoff and the estimate fails just above it. Pick a second cutoff and the estimate fails on a different stretch. The trick is to keep the original rank values fixed while combining the two estimates. [Theorem 30](Thresholds.pdf#page=49) checks that the weighted average works across the whole range. The guarantee improves by 0.000009 percentage points. The gap is below **0.003489 percentage points**.

## What can one representative tell us about the other class?

Imagine picking two classes independently and then choosing representatives that minimize the overlap. Knowing the first representative can tell you something about the second class, even after you know the first class. [Theorem 31](Thresholds.pdf#page=51) computes exactly how much in the limit under its full entropy and rate assumptions. The information amounts to about 33.57444% of the dimension of the lower code. The unrestricted width problem also involves families with less entropy, so that problem remains open.

## Which bit should we predict?

One step in the count asks a binary question. At the lowest rank levels the last proof ignored the bit. Giving a small weight to predicting zero makes a previously negative margin positive. [Theorem 28](Thresholds.pdf#page=45) uses that change to improve the guarantee by 0.000003 percentage points. The gap to the upper bound is below **0.003498 percentage points**.

Could a good estimate for one polynomial settle the question for two? [Proposition 29](Thresholds.pdf#page=48) gives an example where the one-row moment stays small and the two-row moment grows exponentially. The example pairs positions in a way that an ordinary Reed–Muller code cannot. The exact fixed-width guarantee remains open.

## Why keep track of the ones?

We count the same positions twice in the proof. A one makes the first estimate worse, but it helps in the third. The catch is that the third estimate sees only two sets. Can it tell which positions to count?

Yes. [Theorem 27](Thresholds.pdf#page=43) recovers the missing set from those two sets using a rank minimum. When several sets tie, take the largest. We can then match every charge in the first estimate with a slightly larger saving in the third. That brings the gap below **0.003501 percentage points**. The exact answer is still open.

## Can one sample describe two sets?

Suppose you need to identify a set of columns and a second set containing it. The earlier estimate paid for the two descriptions separately. Now we draw one sample. It identifies the larger set up to a small error. Then we discard a few entries at random and use the same test to identify the smaller set. [Lemma 24](Thresholds.pdf#page=39) shows that one sample works for any fixed number of nested tight sets.

[Theorem 25](Thresholds.pdf#page=39) uses that saving and changes the sampling weights on the positions shared by two parts of the proof. The resulting gap is below **0.00352 percentage points**.

[Proposition 26](Thresholds.pdf#page=42) identifies a limit of the method. As long as we keep five particular inequalities, even the best choice of parameters gives a lower estimate below 23.82295%. The actual optimum could be higher.

## What changed in the ninth edition?

The ninth edition narrowed the gap to less than 0.003555 percentage points. [Theorem 20](Thresholds.pdf#page=31) uses the same sampling experiment three ways. When some of the columns we sample are redundant, we record where that happens. Knowing those columns means we can leave them out of a second description. The saving improves the count.

Can we lower the ceiling by forcing a different relation at each input? Suppose, for instance, that on some inputs the first bit must be zero, on others the second bit must be zero, and elsewhere the two bits must differ. None of those inputs can give 11.

[Theorem 21](Thresholds.pdf#page=35) shows that if these rules cover one input in 32 and the family of top pairs has the required size, this strategy reaches its limit at the existing ceiling. The inputs can be scattered anywhere. [Theorem 22](Thresholds.pdf#page=37) counts patterns of rules by their rank. Corollary 23 extends the obstruction to rules chosen after seeing the polynomials, provided the excess rank in that corollary tends to zero. We do not know that arbitrary pairs admit rules of that kind.

## How big can the most common pair get?

Now turn the question around. You want to keep any one of the four pairs from taking up too much of the cube. The other person wants to make one pair as common as possible. At the same width, [Theorem 13](Thresholds.pdf#page=20) gives the exact limiting answer, about **26.572018%**. For a single output, the best guarantee for its less common bit is about **48.892621%**.

Here is why a union enters the picture. Swap the labels of the output bits so that the most common pair is 00. All the remaining inputs form the union of two supports. By keeping only a band of degrees, we can count exactly on the exponential scale how often that union can be small.

The two bounds can hold on the same spaces. The most common pair has a sharp limit, while the best lower guarantee for the rarest pair still has a gap.

## Same degree, same dimensions

| Edition | Guaranteed frequency of each pair |
|---|---:|
| [v1](https://devsingh05.github.io/math/results/boolean-interpolation/Interpolation.pdf) | More than 1/1024 |
| [v2](https://github.com/DevSingh05/math/blob/52f0f2822fe2ce422e1ef3a0291f520c4b439122/boolean-interpolation/v2/Thresholds.pdf) | More than 4/25 |
| [v3](https://github.com/DevSingh05/math/blob/d67d2f5c4debb1003be9443f405c851f91366dd0/boolean-interpolation/v3/Thresholds.pdf#page=10) | More than 118323/500000 |
| [v4](https://github.com/DevSingh05/math/blob/0267adfeb89861817a0bcab7836f232f162072da/boolean-interpolation/v4/Thresholds.pdf#page=17) | More than 1191093/5000000 |
| [v5](https://github.com/DevSingh05/math/blob/04fb7575e6e56a2a7623230a530a879d7250eb9d/boolean-interpolation/v5/Thresholds.pdf#page=17) | Same guarantee, now with the sharp limit for the most common pair |
| [v6](https://github.com/DevSingh05/math/blob/eb34995c4ab91a11fd1b11c1451c968c2ef057da/boolean-interpolation/v6/Thresholds.pdf#page=21) | More than 11911161/50000000 |
| [v7](https://github.com/DevSingh05/math/blob/4b2a4858a6fbef6bb426ddbc5c5dfaebb3266bc0/boolean-interpolation/v7/Thresholds.pdf#page=24) | More than 95291/400000 |
| [v8](https://github.com/DevSingh05/math/blob/20509d9b42b35f72a4a48b9617dd68c963e904fd/boolean-interpolation/v8/Thresholds.pdf#page=27) | More than 4764553/20000000 |
| [v9](https://github.com/DevSingh05/math/blob/8fb9ec0fd0f8a53cafba83d97e014cdbaa0717d5/boolean-interpolation/v9/Thresholds.pdf#page=29) | More than 11911411/50000000 |
| [v10](https://github.com/DevSingh05/math/blob/55290d1ef99fb404abb763be0a3c55b1cdb69d64/boolean-interpolation/v10/Thresholds.pdf#page=37) | More than 23822857/100000000 |
| [v11](https://github.com/DevSingh05/math/blob/8325d6248724efd298cd905f0d72f79f5d34263a/boolean-interpolation/v11/Thresholds.pdf#page=41) | More than 5955719/25000000 |
| [v12](https://github.com/DevSingh05/math/blob/6894ec8dcbc933550f9b605631116026ba049025/boolean-interpolation/v12/Thresholds.pdf#page=43) | More than 23822879/100000000 |
| [v13](https://github.com/DevSingh05/math/blob/ddc4dc2c3254ea27bf3384942eca18e1a5367fba/boolean-interpolation/v13/Thresholds.pdf#page=47) | More than 2977861/12500000 |
| [v14](https://github.com/DevSingh05/math/blob/ed77148833bed83153fd73c0ab6141ae0f2db2d7/boolean-interpolation/v14/Thresholds.pdf#page=51) | More than 238228901/1000000000 |
| [v15](https://github.com/DevSingh05/math/blob/d0ad8be5b14924f47c3b5c205802c60023cea793/boolean-interpolation/v15/Thresholds.pdf#page=56) | More than 5955723/25000000 |
| [v16](https://github.com/DevSingh05/math/blob/da14ff116040efa29a3ac53871ea06464202aeff/boolean-interpolation/v16/Thresholds.pdf#page=61) | Same lower guarantee, strictly smaller upper bound |
| [v17](https://github.com/DevSingh05/math/blob/6a8e0650caf1be98b36148d4e6ffa83a40e1db19/boolean-interpolation/v17/Thresholds.pdf#page=65) | Same lower guarantee, upper bound reduced again |
| [v18](https://github.com/DevSingh05/math/blob/232321a14b377b45d530f4e16b397cff25b11416/boolean-interpolation/v18/Thresholds.pdf#page=74) | Same lower guarantee, upper bound improved with 5,120 lists |
| [v19](https://github.com/DevSingh05/math/blob/5edd15190c95e1c197f638ace29cb7b76e56dfd2/boolean-interpolation/v19/Thresholds.pdf#page=78) | More than 5956594090719/25000000000000 |
| [v20](https://github.com/DevSingh05/math/blob/0dea6d7affa7cc1fb085ebddf5125d277e5309ba/boolean-interpolation/v20/Thresholds.pdf#page=86) | More than 0.2382637637152273 |
| [v21](https://github.com/DevSingh05/math/blob/101d394d2aae39131c602bcd5867ccc55b6c43d3/boolean-interpolation/v21/Thresholds.pdf#page=87) | More than 0.23826376373337505 |
| [v22](https://github.com/DevSingh05/math/blob/13bca706e3a2e2650ecbb87514edad3422211a3c/boolean-interpolation/v22/Thresholds.pdf#page=94) | More than 0.23826376374313102 |
| [v23](https://github.com/DevSingh05/math/blob/fcf1002b3ea87a0a944c890294da250a779ae252/boolean-interpolation/v23/Thresholds.pdf#page=100) | More than 0.238263763743146508 |
| [v24](https://github.com/DevSingh05/math/blob/0f60a21b307b7d9d2f98ee6d630283c76a9531d9/boolean-interpolation/v24/Thresholds.pdf#page=102) | More than 0.23826376374314652415 |
| [v25](https://github.com/DevSingh05/math/blob/1ea524b050abaac6f034f983349c8b9738919c03/boolean-interpolation/v25/Thresholds.pdf#page=111) | More than 0.23826376374314652415137 |
| [v26](https://github.com/DevSingh05/math/blob/3ddd77c1f72082fbcbe22b860080aa86a7445645/boolean-interpolation/v26/Thresholds.pdf#page=111) | More than 0.23826376374314652415137 |
| [v27](https://github.com/DevSingh05/math/blob/95d06ab712d5cb14afcdf3603506b93688536142/boolean-interpolation/v27/Thresholds.pdf#page=111) | More than 0.23826376374314652415137 |
| [v28](https://github.com/DevSingh05/math/blob/b0e6ba8f8e92b1634025febab96e53d54ccf5699/boolean-interpolation/v28/Thresholds.pdf#page=138) | More than 0.23826376374314652415137625 |
| [v29](https://github.com/DevSingh05/math/blob/aa19d5ab29d28f0bdcd6b200bfa8ebe38925db1d/boolean-interpolation/v29/Thresholds.pdf#page=138) | More than 0.23826376374314652415137625 |
| [v30](https://github.com/DevSingh05/math/blob/6b4af1a23e88eae1a3aecfaa5b3618c27bb50c1b/boolean-interpolation/v30/Thresholds.pdf#page=155) | More than 0.238263763743146524151376251843 |
| [v31](https://github.com/DevSingh05/math/blob/56ddcba3255ce422665d3d1697799121f71c1631/boolean-interpolation/v31/Thresholds.pdf#page=164) | More than 0.23826376374314652415137625184414661 |
| [v32](https://github.com/DevSingh05/math/blob/aa5deec99237582ed2044ee016cecc49ac1980d8/boolean-interpolation/v32/Thresholds.pdf#page=164) | More than 0.23826376374314652415137625184414661 |
| [v33](https://github.com/DevSingh05/math/blob/de97ba549cf0080eb71c13e32e9cfadc4f3ae159/boolean-interpolation/v33/Thresholds.pdf#page=164) | More than 0.23826376374314652415137625184414661 |
| [v34](https://github.com/DevSingh05/math/blob/6317905406489048939750d847a3efe002802b03/boolean-interpolation/v34/Thresholds.pdf#page=164) | More than 0.23826376374314652415137625184414661 |
| [v35](https://github.com/DevSingh05/math/blob/3623107afe7dab908d1fe3204b15e1059e57cd3c/boolean-interpolation/v35/Thresholds.pdf#page=208) | More than 0.23826376374314652415137625809414661 |
| [v36](https://github.com/DevSingh05/math/blob/c39d12ec02ea8059e74be0022d62b64427e36f14/boolean-interpolation/v36/Thresholds.pdf#page=219) | More than 0.23826376374314652418262625184414661 |
| [v37](https://github.com/DevSingh05/math/blob/ef5b51e5f54777569702680d20cc563f7835e343/boolean-interpolation/v37/Thresholds.pdf#page=228) | More than 0.23826376374314652422325125184414661 |
| [v38](https://github.com/DevSingh05/math/blob/e31f9963cff3cb26c1842411d52196d22caa0f4a/boolean-interpolation/v38/Thresholds.pdf#page=235) | More than 0.23826376374314652424200125184414661 |
| [v39](https://github.com/DevSingh05/math/blob/2102cac0515f6d410cfec3105a843b6a403d37a2/boolean-interpolation/v39/Thresholds.pdf#page=237) | More than 0.23826376374314652425356375184414661 |
| [v40](https://github.com/DevSingh05/math/blob/8d684b7948c617cb6175d87b2b829f0d5c93f0d1/boolean-interpolation/v40/Thresholds.pdf#page=241) | More than 0.23826376374314652427637625184414661 |
| [v41](https://github.com/DevSingh05/math/blob/75612581dc5174ce5d39034be3d0d8adec8d71a9/boolean-interpolation/v41/Thresholds.pdf#page=248) | More than 0.23826376374314652430762625184414661 |
| [v42](https://github.com/DevSingh05/math/blob/b8db231d31bc619288ee9d340afd83cd88f1e856/boolean-interpolation/v42/Thresholds.pdf#page=255) | More than 0.23826376374314652431700125184414661 |
| [v43](https://github.com/DevSingh05/math/blob/48983929d93fdfb4822e1542896ab0b1640b4d1f/boolean-interpolation/v43/Thresholds.pdf#page=262) | More than 0.23826376374314652434825125184414661 |
| [v44](https://github.com/DevSingh05/math/blob/0e6690c103b821ba2d47c79d02d2e1906626d508/boolean-interpolation/v44/Thresholds.pdf#page=273) | More than 0.23826376374314652438168875184414661 |
| [v45](https://github.com/DevSingh05/math/blob/265bcca86b293d7c1271b2bb00b74d10d282ef66/boolean-interpolation/v45/Thresholds.pdf#page=283) | More than 0.23826376374314652440793875184414661 |
| [v46](https://github.com/DevSingh05/math/blob/470927ac1380e00db3c4f312a7d7846356c67dab/boolean-interpolation/v46/Thresholds.pdf#page=290) | More than 0.23826376374314652441800125184414661 |
| [v47](https://github.com/DevSingh05/math/blob/6f5def902d9df8f43359f9d814bfe05dd937fa8d/boolean-interpolation/v47/Thresholds.pdf#page=290) | More than 0.23826376374314652441800125184414661 |
| [v48](https://github.com/DevSingh05/math/blob/97cfc5b3fdf88ccd613f6b4c013969e712a7bca9/boolean-interpolation/v48/Thresholds.pdf#page=290) | More than 0.23826376374314652441800125184414661 |
| [v49](https://github.com/DevSingh05/math/blob/ad6c22d6585ab580888307cb43910b3e090ff4c4/boolean-interpolation/v49/Thresholds.pdf#page=290) | More than 0.23826376374314652441800125184414661 |
| [v50](https://github.com/DevSingh05/math/blob/c933c8193b3e2b5879835b80652cac018f1f4b67/boolean-interpolation/v50/Thresholds.pdf#page=290) | More than 0.23826376374314652441800125184414661 |
| [v51](https://github.com/DevSingh05/math/blob/328122da907fc40131fb1386f5bed205d8cd1b3d/boolean-interpolation/v51/Thresholds.pdf#page=334) | More than 0.23826376374314652442362625184414661 |
| [v52](https://github.com/DevSingh05/math/blob/2056eee061863ca2c005de202a7c6ff5e8dec164/boolean-interpolation/v52/Thresholds.pdf#page=339) | More than 0.23826376374314652443768875184414661 |
| [v53](https://github.com/DevSingh05/math/blob/b91c6c6d2a3dd4b3ebe190a120abf1ec99c93d69/boolean-interpolation/v53/Thresholds.pdf#page=346) | More than 0.23826376374314652445222000184414661 |
| [v54](https://github.com/DevSingh05/math/blob/0f62a76f41d3954e88d317d2e5cf95b2b64fb6ee/boolean-interpolation/v54/Thresholds.pdf#page=348) | More than 0.23826376374314652445518875184414661 |
| [v55](https://github.com/DevSingh05/math/blob/8b89f1b5280eb0529db4bfc05832a82e78c5435b/boolean-interpolation/v55/Thresholds.pdf#page=362) | More than 0.23826376374314652446312625184414661 |
| [v56](https://github.com/DevSingh05/math/blob/14c90b02e04a4a40dbc9769c5d3b0336786cdfe9/boolean-interpolation/v56/Thresholds.pdf#page=366) | More than 0.23826376374314652447425125184414661 |
| [v57](https://github.com/DevSingh05/math/blob/ed251fc9e6f6951aaf576580b5b77202d4977784/boolean-interpolation/v57/Thresholds.pdf#page=381) | More than 0.23826376374314652447756375184414661 |
| [v58](https://github.com/DevSingh05/math/blob/b30d839bc309852451eeb8027ff3fa978ca57230/boolean-interpolation/v58/Thresholds.pdf#page=391) | More than 0.23826376374314652447903250184414661 |
| [v59](https://github.com/DevSingh05/math/blob/45faf758dda2077c37cb15c71883db2f46cef6aa/boolean-interpolation/v59/Thresholds.pdf#page=398) | More than 0.23826376374314652447923650184414661 |
| [v60](https://github.com/DevSingh05/math/blob/bcb52621c05c677281079213a759b1c1dfe1ce24/boolean-interpolation/v60/Thresholds.pdf#page=398) | More than 0.23826376374314652447923650184414661 |
| [v61](https://github.com/DevSingh05/math/blob/7bce642a4ece2a9b80cb9e5d78b7573c368e8f2b/boolean-interpolation/v61/Thresholds.pdf#page=397) | More than 0.23826376374314652447923650184414661 |
| [v62](Thresholds.pdf#page=397) | More than 0.23826376374314652447923650184414661 |

The degree is $d=\lfloor D/2-2\sqrt w\rfloor$ and the dimension on each side is $\lfloor B/64\rfloor$. Here $w$ counts the bits, $D$ is their total weight and $B$ counts monomials of weight $d$. All ordinary weights are one. The exceptional weights are positive integers with sum $o(\sqrt w)$. Each edition gives an existence result and can choose the spaces anew. The formula in v2 already gives any constant below about 16.3824%. The [32-bit example](https://devsingh05.github.io/math/results/boolean-interpolation/Interpolation.pdf#page=5) is separate.

## What changed in the proof?

The second edition fixes bits until just one point is left. That last step loses the relations among the outputs. In the third edition, reproduced in Section 7, we stop early and use the remaining relations to count how many pairs can have an unusually small intersection. Lemma 8 turns that count into a question about the rank of a binary matrix on a random set of columns.

In the fourth edition we look at the inputs where the first word is one. On those inputs, the second word has to supply the common ones. How many independent conditions does that impose? Lemma 9 lets us estimate the rank even if every column has its own sampling probability. Lemma 10 uses a second sample to count the sets that can make that rank small.

[Theorem 12](Thresholds.pdf#page=19) leaves less than 0.00454 percentage points between the lower and upper bounds. Section 8.5 explains a limitation of the argument. Even a perfect estimate of this kind cannot close the entire gap, because the count includes the zero word.

The sixth edition breaks the symmetry between 00, 01 and 10 while counting pairs that rarely produce 11. Why give those three outputs different weights? It lets the proof use information from the inputs where the first polynomial is zero. We average over all six ways to label the three outputs at the end. [Theorem 15](Thresholds.pdf#page=23) leaves less than 0.00406 percentage points between the bounds for the rarest pair.

[Theorem 18](Thresholds.pdf#page=26) takes the count a step further. Imagine listing the inputs that make the second polynomial hard to predict. Adding a few more inputs can make the list much easier to describe. The proof gives five ways to count, then shows that at least one works for every first word. That leaves a gap below 0.00363 percentage points.

[Theorem 17](Thresholds.pdf#page=25) treats a related question. Suppose the lower coefficients must be fixed affine functions of the tops, and we bound the average overlap across a whole family of tops. We determine the largest possible dimension in the limit. Even if we use many such families, covering all the pairs that allow small overlap can take exponentially many of them. The original question allows each pair to choose its own lower coefficients.

[Corollary 19](Thresholds.pdf#page=29) uses a different sampling rate for each column in part of the remaining cube. The same rank information that tells us which columns to sample more often also tells us how much to raise the probability. The increase in the lower guarantee is 0.000015 percentage points. The gap is below 0.003612 percentage points.

For the earlier upper bound, add the two spaces. We can find a nonzero sum that vanishes on almost one thirty-second of the inputs, arranged in whole slices. On those slices we can keep the outputs from both being one. Theorem 4 handles the remaining slices. The exact value at this width is open.

## Checks

Run each program from this directory with Python 3.10 or later. They use only the standard library.

```sh
python3 -IB checks/firsthit60.py
python3 -IB checks/missrank60.py
python3 -IB checks/enclose60.py
python3 -IB checks/cost59.py
python3 -IB checks/tilt59.py
python3 -IB checks/example59.py
python3 -IB checks/transport59.py
python3 -IB checks/demands59.py
python3 -IB checks/flats58.py
python3 -IB checks/cost58.py
python3 -IB checks/tilt58.py
python3 -IB checks/cost57.py
python3 -IB checks/tilt57.py
python3 -IB checks/upper57.py
python3 -IB checks/activation57.py
python3 -IB checks/cost56.py
python3 -IB checks/tilt56.py
python3 -IB checks/upper56.py
python3 -IB checks/phase56.py
python3 -IB checks/endpoint_cost.py
python3 -IB checks/endpoint_tilt.py
python3 -IB checks/uniform.py
python3 -IB checks/cost54.py
python3 -IB checks/tilt54.py
python3 -IB checks/upper54.py
python3 -IB checks/profile54.py
python3 -IB checks/costsplit.py
python3 -IB checks/tiltsplit.py
python3 -IB checks/compact52.py
python3 -IB checks/cost52.py
python3 -IB checks/tilt52.py
python3 -IB checks/upper52.py
python3 -IB checks/width52.py
python3 -IB checks/abscost.py
python3 -IB checks/abstilt.py
python3 -IB checks/upper51.py
python3 -IB checks/medians.py
python3 -IB checks/upper50.py
python3 -IB checks/switches.py
python3 -IB checks/upper49.py
python3 -IB checks/boxtree.py
python3 -IB checks/boxorder.py
python3 -IB checks/listorder.py
python3 -IB checks/upper48.py
python3 -IB checks/nestedcut.py
python3 -IB checks/upper47.py
python3 -IB checks/multicost.py
python3 -IB checks/multitilt.py
python3 -IB checks/upper46.py
python3 -IB checks/scoreprice.py
python3 -IB checks/tiltflow.py
python3 -IB checks/upper45.py
python3 -IB checks/degreeprice.py
python3 -IB checks/stopdegree.py
python3 -IB checks/upper44.py
python3 -IB checks/weighted.py
python3 -IB checks/gateprice.py
python3 -IB checks/gate.py
python3 -IB checks/joint180.py
python3 -IB checks/jointlarge180.py
python3 -IB checks/correlated.py
python3 -IB checks/meanprice.py
python3 -IB checks/sharedmean.py
python3 -IB checks/smallselectors.py
python3 -IB checks/largeselectors.py
python3 -IB checks/outprice.py
python3 -IB checks/outside.py
python3 -IB checks/alllengths.py
python3 -IB checks/layerprice.py
python3 -IB checks/distance.py
python3 -IB checks/listcap.py
python3 -IB checks/shiftbudget.py
python3 -IB checks/shiftcurve.py
python3 -IB checks/upper39.py
python3 -IB checks/allocation.py
python3 -IB checks/response.py
python3 -IB checks/conditional.py
python3 -IB checks/pricing.py
python3 -IB checks/bandcost.py
python3 -IB checks/upper37.py
python3 -IB checks/shift.py
python3 -IB checks/propagate.py
python3 -IB checks/upper36.py
python3 -IB checks/pricegain.py
python3 -IB checks/upper35.py
python3 -IB checks/profilecheck.py
python3 -IB checks/bands.py
python3 -IB checks/margins.py
python3 -IB checks/pricegap.py
python3 -IB checks/upper.py
python3 -IB checks/supportcheck.py
python3 -IB checks/localcredit.py
python3 -IB checks/cuts.py
python3 -IB checks/credit.py
python3 -IB checks/strict.py
python3 -IB checks/budgets.py
python3 -IB checks/saddle.py
python3 -IB checks/pressure.py
python3 -IB checks/relaxation.py
python3 -IB checks/thinning.py
python3 -IB checks/selector.py
python3 -IB checks/both.py
python3 -IB checks/fiberscore.py
python3 -IB checks/tensors.py
python3 -IB checks/matching.py
python3 -IB checks/images.py
python3 -IB checks/interlace.py
python3 -IB checks/slices.py
python3 -IB checks/refund.py
python3 -IB checks/modules.py
python3 -IB checks/singletons.py
python3 -IB checks/channel.py
python3 -IB checks/shortlists.py
python3 -IB checks/sublists.py
python3 -IB checks/shear.py
python3 -IB checks/proportional.py
python3 -IB checks/orders.py
python3 -IB checks/overlap.py
python3 -IB checks/prices.py
python3 -IB checks/history.py
python3 -IB checks/marks.py
python3 -IB checks/flags.py
python3 -IB checks/tilt.py
python3 -IB checks/grouped.py
python3 -IB checks/pairs.py
python3 -IB checks/bias.py
python3 -IB checks/earlier.py
python3 -IB checks/mixed.py
python3 -IB checks/flats.py
python3 -IB checks/attain.py
python3 -IB checks/supremum.py
python3 -IB checks/edition.py
python3 -IB checks/growth.py
python3 -IB checks/lists.py
python3 -IB checks/profile.py
python3 -IB checks/layers.py
python3 -IB checks/walk.py
python3 -IB checks/syndrome.py
python3 -IB checks/recovery.py
python3 -IB checks/observation.py
python3 -IB checks/ordered.py
python3 -IB checks/regions.py
python3 -IB checks/mixture.py
python3 -IB checks/information.py
python3 -IB checks/shifts.py
python3 -IB checks/compare.py
python3 -IB checks/exterior.py
python3 -IB checks/nested.py
python3 -IB checks/endpoints.py
python3 -IB checks/contraction.py
python3 -IB checks/complementary.py
python3 -IB checks/masks.py
python3 -IB checks/variable.py
python3 -IB checks/levels.py
python3 -IB checks/affine.py
python3 -IB checks/asymmetric.py
python3 -IB checks/union.py
python3 -IB checks/sampling.py
python3 -I checks/fixed.py
python3 -I checks/shorten.py
python3 -I checks/entropy.py
python3 -I checks/character.py
python3 -I checks/rank.py
```

Edition 62 checks [the overlap on finite trees](checks/overlap62.out.txt), [the stopping depths and upper endpoint](checks/depth62.out.txt), [the common-depth comparison](checks/compare62.out.txt) and [the upper certificate for arbitrary stopping laws](checks/ceiling62.out.txt). Use Python 3.12 with assertions enabled. Keep prices.py in the checks folder. The paper proves the limiting statements.

Edition 61 checks [the two ranks at a split](checks/split61.out.txt), [the path estimates and the new upper endpoint](checks/tree61.out.txt), and [the limit of the earlier formulas](checks/separation61.out.txt). Keep prices.py in the checks folder. The tests use Python 3.11 or later with assertions enabled. The passage to the limit is proved in the paper.

Edition 60 checks the [control estimates](checks/firsthit60.out.txt), [rank on missed points](checks/missrank60.out.txt) and [two sides of the numerical comparison](checks/enclose60.out.txt). Keep transport59.py and prices.py in the checks folder. The programs verify finite cases and numerical inequalities. The proofs of the limiting statements are in the paper.

Edition 59 checks the [price](checks/cost59.out.txt) and [allocation](checks/tilt59.out.txt), the [four-bit example](checks/example59.out.txt), the [new upper estimate](checks/transport59.out.txt) and [random demands and erasure bounds](checks/demands59.out.txt). Run tilt59.py as a script. It uses eight workers. Keep prices.py alongside transport59.py. The limiting arguments are analytic.

The [affine calculation](checks/flats58.out.txt) encloses the integral in Theorem 179. Keep prices.py in the same folder. The [cost comparison](checks/cost58.out.txt) and [returned rank](checks/tilt58.out.txt) check the estimates in Theorem 178. Run tilt58.py as a script. It uses eight worker processes.

Edition 57 checks the [price comparison](checks/cost57.out.txt), [stronger biases and integration](checks/tilt57.out.txt), [twelve added lists](checks/upper57.out.txt) and the [interval and example](checks/activation57.out.txt). Run tilt57.py as a script. It uses eight worker processes and prints their contributions in radius order. Keep the inherited programs in the checks directory for upper57.py. The limiting arguments are analytic.

The v56 checks cover the [rank payments](checks/cost56.out.txt), [integration](checks/tilt56.out.txt), [sixteen new lists](checks/upper56.out.txt), and [interval and transition examples](checks/phase56.out.txt). Keep upper54.py, prices.py and multitilt.py in the checks folder. The proofs of the asymptotic formulas are analytic.

The v55 checks verify the [endpoint charges](checks/endpoint_cost.out.txt), [integrals and allocation](checks/endpoint_tilt.out.txt) and [uniform price and interval](checks/uniform.out.txt). Keep upper54.py and prices.py beside uniform.py. The uniform price calculation supplements the checks in v54.

The v54 checks cover [rank charges](checks/cost54.out.txt), [integration](checks/tilt54.out.txt), [signed transfers and the upper estimate](checks/upper54.out.txt) and the [printed interval and leading factor](checks/profile54.out.txt). Keep prices.py and multitilt.py in the same folder as the checks. The sharp asymptotic formula and period results are proved analytically.

The v53 checks verify the [separate charges](checks/costsplit.out.txt) and the [two endpoint integrals](checks/tiltsplit.out.txt) in Theorem 158. Both use the Python standard library. The interval printed by width52.py belongs to v52.

The v52 programs check the [tail estimate](checks/compact52.out.txt), [prices](checks/cost52.out.txt), [allocation](checks/tilt52.out.txt), [upper bound](checks/upper52.out.txt) and [new interval and examples](checks/width52.out.txt). Keep prices.py next to upper52.py and width52.py. The upper bound log compares with the previous lower estimate so that the change on that side can be read separately. Use width52.py for the gap between the v52 endpoints.

For v51 the two lower bound checks cover the [prices and payments](checks/abscost.out.txt) and [signed weights and integrals](checks/abstilt.out.txt). For the [upper estimate](checks/upper51.out.txt) keep prices.py in the same directory. The programs include the chosen parameters, so no search is needed to reproduce the inequalities.

Two earlier programs check the [normal comparisons](checks/medians.out.txt) and the [five-segment upper bound](checks/upper50.out.txt). They use multitilt.py and prices.py respectively. The stabilization and switching arguments are analytic.

The preceding programs bound the [offsets and periodic factors](checks/switches.out.txt) and verify the [new upper estimate](checks/upper49.out.txt). They use multitilt.py and prices.py respectively. The proofs of the limiting formulas are in the paper.

The previous programs check [finite trees](checks/boxtree.out.txt), [bounded witnesses](checks/boxorder.out.txt), [priority orders](checks/listorder.out.txt) and [the four groups](checks/upper48.out.txt). The last program uses prices.py. The argument for the full infinite distribution is in the paper.

The [nested cut checks](checks/nestedcut.out.txt) compare three cuts with exhaustive search on small finite examples. The program uses cuts.py. The [upper estimate](checks/upper47.out.txt) uses prices.py. The proofs of convergence and the reduction to bits are in the paper.

The logs for the preceding edition cover [prices at the new degree](checks/multicost.out.txt), [three bias strengths on nineteen samples](checks/multitilt.out.txt) and [the three groups of tests](checks/upper46.out.txt). The last program uses prices.py. The paper gives the proof of Theorem 129.

The previous logs cover the [prices and mass estimate](checks/scoreprice.out.txt), the [fifteen samples and score comparison](checks/tiltflow.out.txt), and the [remaining rank on the later lists](checks/upper45.out.txt). The last script uses prices.py. The analytic inequality in Theorem 126 is proved in the paper.

The logs for the preceding edition cover [prices](checks/degreeprice.out.txt), [eleven samples](checks/stopdegree.out.txt), [shared decisions](checks/upper44.out.txt) and [tests on fractions of the slices](checks/weighted.out.txt). The two upper estimates in upper44.py use prices.py. The calculation in weighted.py uses listcap.py.

The [new price](checks/gateprice.out.txt) and [nested samples](checks/gate.out.txt) yield the lower bound. The independent calculation covers [small](checks/joint180.out.txt) and [large](checks/jointlarge180.out.txt) selector fractions. The [dependent calculation](checks/correlated.out.txt) uses the arithmetic in listcap.py.

The [price checks](checks/meanprice.out.txt) and [two tails](checks/sharedmean.out.txt) give the new lower bound. The derivative estimate splits into [smaller](checks/smallselectors.out.txt) and [larger](checks/largeselectors.out.txt) selector fractions.

The [price comparison](checks/outprice.out.txt) and [two sampling steps](checks/outside.out.txt) give the lower estimate. The [list calculation](checks/alllengths.out.txt) bounds the derivative across selector proportions.

The [costs](checks/layerprice.out.txt) and [distance comparison](checks/distance.out.txt) give the new lower bound. The [prefix certificates](checks/listcap.out.txt) cover both parameter ranges of Proposition 112.

The [new degree](checks/shiftbudget.out.txt) and [twelve intervals](checks/shiftcurve.out.txt) give the lower estimate. The [249 lists](checks/upper39.out.txt) give the upper estimate. These programs check numerical inequalities used in the proofs.

The [allocation check](checks/allocation.out.txt) tracks the separate costs and verifies the new lower decimal. The [two evaluations](checks/response.out.txt) bound the integral across all eleven intervals with outward rounding. The proofs of the limiting comparisons are analytic.

The [conditional rank tests](checks/conditional.out.txt) compare the prefix and complementary ranks on small cubes. The [price estimates](checks/pricing.out.txt) and [four integrations](checks/bandcost.out.txt) check the shared budget and its propagation with rational bounds. The [five probabilities](checks/upper37.out.txt) calculation checks all 210 lists and the final comparison. The limiting inequalities are proved analytically.

The [site comparisons](checks/shift.out.txt) check the charges and the two upper rates. The [four intervals](checks/propagate.out.txt) calculation bounds the integrated inequality, including its quadrature error. The [three retention probabilities](checks/upper36.out.txt) calculation verifies the balances, signed increments and final upper estimate. These checks use rational bounds. The passage to the limit is analytic.

The [lower calculation](checks/pricegain.out.txt) checks the numerical margins and the integral over selector levels by rational bounds. The [upper calculation](checks/upper35.out.txt) checks all 97 lengths, the two retention probabilities and the quadrature error. The [rank examples](checks/profilecheck.out.txt) check the constraints on small cubes, the one-variable comparison and numerical examples of the Taylor expansion. The proofs for the limiting rank curves are analytic.

The [band checks](checks/bands.out.txt) compare ranks on small cubes with the triangular and product estimates. The [defect](checks/margins.out.txt) and [price](checks/pricegap.out.txt) checks verify numerical margins in the two lower estimates. The [44 lengths](checks/upper.out.txt) calculation checks the signed balances, quadrature and upper estimate by rational bounds. The proofs of the limiting statements are analytic.

[Small supports](checks/supportcheck.out.txt) checks translation, erasure, duality and sign inequalities in finite examples. [Twenty lengths](checks/localcredit.out.txt) checks the signed balances, quadrature and upper estimate by rational bounds. The equivalence in Theorem 87 is proved analytically.

[Cuts](checks/cuts.out.txt) compares minimum cuts with exhaustive enumeration. [Selector estimates](checks/credit.out.txt) checks the signed balances, quadrature and upper bound by rational intervals. [Small rank tests](checks/strict.out.txt) checks the projection and chord comparisons. The separation proof is analytic.

[Scalar budgets](checks/budgets.out.txt) checks small spaces and one-site entropies. [The saddle point](checks/saddle.out.txt), [rank prices](checks/pressure.out.txt) and [the scalar model](checks/relaxation.out.txt) check the lower estimates. [Selector lists](checks/thinning.out.txt) verifies all 25 signed increments and the opposite layer. [Slice ranks](checks/selector.out.txt) checks 327,680 subset and degree combinations.

[Line ranks](checks/both.out.txt) compares the new and previous lower bounds before rounding. [Changes of basis](checks/fiberscore.out.txt) checks the fiber argument. [Alternating matrices](checks/tensors.out.txt) and [pairings](checks/matching.out.txt) test the matrix and matching calculations. The proof of convergence is analytic.

[Additive images](checks/images.out.txt) tests the entropy estimate on 62,016 small examples and checks the reciprocal inequality numerically and with fractions. [Restrictions](checks/interlace.out.txt) tests 2,575 fixed comparisons and the two mean identities. [Optimized scores](checks/slices.out.txt) tests 526 comparisons. The proofs of the error estimates are analytic.

[Lower estimate](checks/refund.out.txt) compares the bounds before rounding. [Pairs of variables](checks/modules.out.txt) checks the decomposition through six pairs and the symmetry argument on one pair. [Finite lists](checks/singletons.out.txt) checks the estimates in Section 56. The proof of convergence is analytic.

[Subspace observations](checks/channel.out.txt) checks the finite rank arguments in Section 52. [Short lists](checks/shortlists.out.txt) checks the 383 comparison intervals and the numerical inequalities in Section 53. It uses the quadrature routines in `attain.py`. The dimension limits and comparisons of the optimizations are analytic.

[Random sublists](checks/sublists.out.txt) verifies the constants without rounding the small gain to zero. [One extra bit](checks/shear.out.txt) checks the two rank identities by enumeration on up to two base bits and by sampling through five. The asymptotic arguments in Sections 50 and 51 are analytic.

[Fractional ranks](checks/proportional.out.txt) compares the lower estimates using the interval routines in `prices.py`. [Different orders](checks/orders.out.txt) checks the numerical inequalities in the dilation argument. [Small overlap](checks/overlap.out.txt) verifies the coefficient of the improvement symbolically, without rounding the small overlap probability to zero. The proofs of the rank comparisons and the strict variation are analytic.

[Two stages](checks/prices.out.txt) checks the rank and entropy estimates in Section 43 with integer intervals. [Earlier lists](checks/history.out.txt) certifies the gain in Section 44. The option `--full` also verifies both list tables. The path comparison in Section 45 is analytic.

[Single-bit entropy](checks/marks.out.txt) checks the bounds in Section 42 using the interval routines from Section 40.

[Completing the line tests](checks/flags.out.txt) checks the complementary degrees, supporting lines and numerical gain in Section 40. [Larger shifts](checks/tilt.out.txt) compares the bias choices in Sections 39 and 41. Use `python3 -IB checks/tilt.py --full` to rerun the two underlying list certificates as well.

[Grouped ranks](checks/grouped.out.txt) checks the numerical bounds of Section 38 using rational arithmetic. [Pair tests](checks/pairs.out.txt) checks the rank thresholds and alternating dimension estimate on small cubes. [Biased interpolation](checks/bias.out.txt) tests the nested ranks and bounds the gain over the earlier supremum. Keep the scripts together since the last one uses the older list and entropy checks.

[Earlier stopping](checks/earlier.out.txt) verifies the rank slope, the bounds at each cut, the adjusted weights, and the resulting interval using rational arithmetic.

[Mixed ranks](checks/mixed.out.txt) encloses the normal integrals, the entropy root, the chords and the final density using rational arithmetic. [Conditional sampling](checks/flats.out.txt) tests the entropy comparisons on all 14 affine planes of a three-dimensional binary cube with nine choices of linear observations and prior information. These checks cover finite calculations. The limiting argument is in the paper.

[Lower certificate](checks/attain.out.txt) verifies 5,120 positive increments. [Supremum check](checks/supremum.out.txt) verifies a separate upper comparison with 7,168 intervals. Both use fixed integer tables. Keep the two scripts together. [Edition comparison](checks/edition.out.txt) compares the printed and unrounded bounds from edition 17 with the new one. [Rank growth](checks/growth.out.txt) checks the Gaussian comparison at displacement two. The interval there encloses the minimum of the comparison formula only.

[Random lists](checks/lists.out.txt) checks the Gaussian integrals by integer arithmetic with the Simpson error and tail bounds in Section 30. [Layer profiles](checks/profile.out.txt) checks 747 signs and the method limitation at displacement two. [Comparison](checks/layers.out.txt) verifies the change from the v16 upper expression and tests restriction ranks, union with fixed sets and deletion on small cubes.

[Walk](checks/walk.out.txt) brackets the old and new upper expressions using rational arithmetic. It tests the reflection count, containment of supports, ranks on the parts of a first visit and finite quotient comparisons. [Sampling](checks/syndrome.out.txt) tests the triangular cosets and conditional entropy identities and checks the sampling threshold.

[Exterior deficit](checks/recovery.out.txt) checks the four estimates and the new threshold in Theorem 35. [Random observations](checks/observation.out.txt) checks the sampling fraction by intervals, tests the rank estimates on small codes and evaluates the binary entropy identity numerically.

[Ordered maximizers](checks/ordered.out.txt) verifies the five possible interior cases, the rank comparison and the new threshold. [Two stopping rates](checks/regions.out.txt) tests the cutoff identity and the conditional regional estimate.

[Averaging two cutoffs](checks/mixture.out.txt) checks the combined signs in Theorem 30 and verifies where each separate choice fails. [Information](checks/information.out.txt) checks the rate window and fraction in Theorem 31.

[Two shifts](checks/shifts.out.txt) checks every endpoint of Theorem 28, including the sign change at the lowest level. [Moment comparison](checks/compare.out.txt) checks the exponent in Proposition 29 and finite examples.

[Exterior recovery](checks/exterior.out.txt) checks the cancellation, the remaining endpoint inequalities and the sufficient expression in Theorem 27.

[Nested sampling](checks/nested.out.txt) verifies the tenth edition’s threshold by rational intervals. [Endpoint tests](checks/endpoints.out.txt) checks the five rate intervals in the limitation proof.

[Contraction](checks/contraction.out.txt) checks the ninth edition’s lower guarantee with rational intervals. [Complementary rates](checks/complementary.out.txt) checks the dimension cancellation and a character bound on small spaces. [Masks](checks/masks.out.txt) tests the ranks, the slice comparison and the four possible one-site multipliers.

[Variable sampling](checks/variable.out.txt) verifies every branch and the final lower estimate with rational intervals. The decimal cross-check for Theorem 18 now uses the exact decimal cut 0.00626032, as the rational check already did. This leaves the previous bound unchanged.

[Sampling levels](checks/levels.out.txt) verifies the endpoint tests in Corollary 16 and Theorem 18. The final comparison uses both decimal and rational intervals. [Affine families](checks/affine.out.txt) checks rank inequalities for position-dependent linear constraints.

[Unequal weights](checks/asymmetric.out.txt) verifies the four signs and the numerical threshold in Theorem 15. [Union of supports](checks/union.out.txt) checks the numerical limits, quotient ranks and erasure comparisons. [Unequal sampling](checks/sampling.out.txt) checks all four endpoint inequalities and the new lower bound with rational intervals. It also tests the rank inequalities on small cubes. [Fixed width](checks/fixed.out.txt) includes rational enclosures and enumerates every binary linear space of lengths one to five. [Shortening](checks/shorten.out.txt) tests the construction on ordinary and weighted cubes. [Entropy](checks/entropy.out.txt), [characters](checks/character.out.txt) and [ranks](checks/rank.out.txt) check the arguments carried over from v2. The programs check finite cases and numerical inequalities. The asymptotic proofs are in the paper.

To build the paper, run `pdflatex -halt-on-error Thresholds.tex` three times in a fresh directory with TeX Live. The bibliography is included.

© 2026 Dev Pratap Singh. The paper and LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification programs use the repository’s MIT license.
