# The five-vertex minimum is attained

How much can you enlarge a polyhedron and still slide it through a straight tunnel in the original? Its Nieuwland number $\nu(K)$ is the supremum of the positive scales that work with positive clearance. The two copies may be oriented independently. Once the motion starts, the enlarged copy slides without turning.

**Some solid with exactly five extreme vertices attains the minimum.** Its identity remains open. The [uniform bound](Lean/UniformBound.lean) is unchanged. Writing $m$ for the minimum gives

$$
 1+10^{-43}<m\le 2\sqrt3-\sqrt6.
$$

[Illustrated summary (PDF)](https://devsingh05.github.io/math/five-vertex-nieuwland/v8/Global-five.pdf) · [Proof and checks (ZIP)](https://devsingh05.github.io/math/five-vertex-nieuwland/v8/Proof.zip) · [Current Lean results](Lean/GlobalAttempt.lean)

**What changed in the eighth edition.** We tried to cover the full eight-dimensional search region at denominator $10^{12}$. Lean now covers neighborhoods of all 6,114 earlier stress inputs. A separate search found 49 examples where a restricted choice of projection fails for every in-plane rotation. Other projections worked on all 49. **A global covering is still missing.**

## The target and the gap

[Bence Hervay](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) proposed a triangular bipyramid $B$ with an equilateral equator. The [contact scale](Lean/Family5.lean) is $s\approx1.00722382534237$. The global goal here includes a proposed equality case.

1. Every full-dimensional convex hull $K$ of five points satisfies $\nu(K)\ge s$.
2. If $\nu(K)=s$, then $K$ is similar to $B$.

The lower bound holds at $B$. With Hervay’s [separate upper certificate](https://github.com/bence-hervay/nopert-nieuwland-lean/blob/6e5b9fbf5f24845b10e50ae981332e99f04acc06/Polyhedra/Other/LowestNuTriangularBipyramid/Result.lean), these claims would identify the minimum and its unique shape. The present build studies the [two claims](Lean/GridCriterion.lean) without importing that upper certificate.

The seventh edition proved that the pair of claims is [equivalent to a finite rational certificate](Lean/RationalCover.lean) at some denominator $n\ge8\,700\,000$. Equivalently, one fixed set of rational data works on every sufficiently fine grid. Checking supplied data is finite. The equivalence gives no successful denominator or estimate of the time needed to find a certificate.

For this attempt we chose $n=10^{12}$ and $r=1.00722384$. The [exact comparison](Lean/Domain8Q.lean) gives

$$
 s+\frac{13000}{n}<r.
$$

The extra margin pays for [rounding](Lean/LevelForward.lean) when a projection works at a nearby grid point. The scale $r$ applies to those projection tests. A neighborhood of $B$ needs a separate proof at $s$, including the equality case.

## Reducing the search region

A [normalization](Lean/ZoneNormal.lean) for any full-dimensional input with $\nu(K)<1.0073$ puts a diameter on the unit interval. The five points become

$$
 (0,0,0),\ (1,0,0),\ (a,h,0),\ (p,b,u),\ (t,c,v).
$$

Choose a third point farthest from the diameter line. Swapping the endpoints lets us take $0\le a\le1/2$. Order the last two points and reflect to make $u\ge |v|$. The [reduced domain](Lean/ZoneFrame.lean) has $0\le p,t\le1$, $1/260\le h\le0.867$, $u\ge1/530$ and

$$
 b^2+u^2\le h^2,\qquad c^2+v^2\le h^2.
$$

The normalized hull contains a closed ball of radius $1/7000$ around the average of the five points. [Rounding](Lean/MeshRound.lean) moves each vertex by less than $0.87/n$. The integer tests allow slack for that displacement, including when two transverse radii tie.

The [partial covering theorem](Lean/AtlasTree.lean) keeps track of unresolved boxes. A split divides an integer interval into adjacent parts. If a test fails, the box stays on the list. If either global claim fails, a remaining box contains a grid point close to a normalized counterexample. An empty list would prove both claims.

### How much of the grid remains

The [initial integer box](Lean/Domain8Q.lean) is the coordinate range above, rounded outwards. It has about $1.95\cdot10^{96}$ tuples. It contains many impossible combinations of coordinates. The percentages below refer to **raw lattice tuples before geometric filtering**. They do not measure the fraction of admissible solids or the work left in the proof.

Lean checks a [specific 2,048-cut partition](Lean/SearchRun.lean) by [combining smaller proofs](Lean/Piece.lean). At most **1.71%** of the original tuples remain in that partition. The [counting argument](Lean/HoleMass.lean) bounds the size of a union by the sum of the block sizes. If the proposed lower bound or rigidity fails, [a retained cell](Lean/Partition.lean) must contain the rounding of a counterexample in the reduced domain.

Passage then ran two larger searches. The [pruning rules](Lean/CoverRun.lean) have proofs in Lean. The figures for the large trees come from separate integer replay.

| Stage | Unresolved boxes | Share of initial tuples retained |
| --- | ---: | ---: |
| Initial partition with 1,100,000 cuts | 334,312 | 1.00782039% |
| Two further passes with rotated views | 4,843,672 | 0.56691173% |

The first partition rejects 64.5543% by ordering and transverse-radius conditions and 34.2799% by the geometric screen. An [end-on projection](Lean/Prune8.lean) settles a further 0.1580%. The second stage cuts the open boxes into smaller pieces. The [rotated test](Lean/Spin8.lean) certifies 5,737,273 of the resulting boxes. The checker maximizes three linear expressions over the moving vertices. Testing the four endpoint combinations for the host apex suffices because the inequality is affine in the host coordinates for each fixed choice of moving points.

More boxes can remain after subdivision even though fewer tuples remain. These searches leave about $1.10\cdot10^{94}$ tuples in boxes requiring further checks. Some overlap regions treated by other arguments. The [remaining implication](Lean/GlobalAttempt.lean) has an explicit hypothesis. **There is no proof yet that the entire retained set is covered.**

## Regions covered by geometry alone

Look along the diameter to project the moving solid onto the $YZ$ plane. A triangle in the $XY$ shadow of the stationary solid provides the opening. Write $D,F$ for the two widths of the first shadow after any in-plane rotation. For a shape in the reduced domain with $\nu(K)\le s$, the [width estimate](Lean/Sector8.lean) requires

$$
 0.99282798\,h<hD+F
$$

for every rotation. A thin shadow in even one direction can therefore rule out a shape.

The [highest-point argument](Lean/Broad8.lean) takes the triangle formed by the diameter endpoints and a vertex with greatest second coordinate. The choice may vary across the region. If this coordinate is $H$, the smallest second coordinate is at least $L$ and the third-coordinate span is at most $F$, an enlargement $\lambda$ fits with possible contact when

$$
 \lambda\bigl(H(H-L)+F\bigr)\le H.
$$

The difference between the two sides is convex in $H$. Checking the two endpoints of a height interval suffices. For full-dimensional hulls with $a,p,t\in[0,1]$, this gives two examples.

- For $0.3\le h\le0.69$, $b,c\in[0,0.69]$ and $|u|,|v|\le0.095$, the passage number is at least $6900/6661$.
- For $0.3\le h\le0.61$, $b,c\in[-0.12,0.61]$ and $|u|,|v|\le0.069$, the passage number is at least $6100/5833$.

Both bounds exceed $s$. Containment with contact suffices for a lower bound on the supremum.

## A wider neighborhood of the candidate

Label three points as the equator and the other two as poles. In the candidate’s original coordinates the squared lengths are $18$ for equator edges and $6+3\theta^2$ for edges from pole to equator, where $\theta\approx1.58054146790664$. The [nine-distance theorem](Lean/NineMetric.lean) leaves the pole-to-pole distance free. The [new estimate](Lean/RadialBoxMetric.lean) allows an error up to $0.00200077$ in each of those nine squared lengths. It proves $\nu\ge s$, strictly unless the shape is similar to $B$.

The key is to choose a common scale separately for each input. Let $d_i>0$ be its measured squared lengths and $t_i$ the targets. For $0\le w<\min_i t_i$, some multiplier makes every error at most $w$ exactly when

$$
 \max_{i,j}\frac{|t_i d_j-t_j d_i|}{d_i+d_j}\le w.
$$

This follows by [intersecting intervals](Lean/RadialBoxOptimum.lean) for the multiplier. The [rational block test](Lean/RadialBox.lean) includes rounding error and allows the multiplier to vary through a box. The criterion is exact for independent distance intervals. Some combinations of endpoints may be geometrically impossible.

For a particularly simple family, keep the pole distance at one and multiply the equatorial radius by $1+\delta$. The multiplier on squared lengths, relative to the usual normalization, is

$$
 \frac{24+3\theta^2}{24(1+\delta)^2+3\theta^2}.
$$

This balances the two classes of error. For $|\delta|\le0.0002$, [the resulting theorem](Lean/RadialTube.lean) allows each vertex to move independently by $2.9\cdot10^{-6}$ in Euclidean distance. It also covers $|\delta|\le0.00022$ at displacement $10^{-6}$.

### All earlier stress inputs

Passage previously selected 6,114 perturbations near the boundary of three local tests. Lean checks the [encoded list](Lean/RadialBoxSamples.lean) and a [scale witness](Lean/RadialBoxBench.lean) for every entry. The same lower bound and rigidity conclusion hold whenever each vertex moves by at most $5.4\cdot10^{-9}$. The [continuous regions](Lean/RadialBoxUnion.lean) include eight-coordinate cubes of half-width $3.1\cdot10^{-9}$ around every entry.

The two [weakest distinct inputs](Lean/Retained.lean) from the earlier search have larger certified coordinate half-widths of $0.000018482703$ and $0.000015019023$. An extra grid step defeats each [particular interval test](Lean/RadialBoxExamples.lean). Other proofs can still apply. Matching the encoded list to the earlier files and counting its 6,023 distinct ordered tuples are separate Python checks.

## Checking whole boxes of projections

**Eight host shadows.** For fixed projection axes take the low or high endpoint of each spatial coordinate, using the same three choices for all five host vertices. This gives eight host shadows. In any separating direction, the signs of three coefficients select one pattern that minimizes the projected value at every host vertex simultaneously. The [corner theorem](Lean/CornerHull.lean) therefore certifies a whole box by checking every corner of every moving vertex against those eight host shadows.

**A translation that varies with the shape.** For a positively oriented host triangle $A,B,C$ and projected moving vertices $Y_i$, put

$$
 m_{BC}=\min_i\det(C-B,Y_i-B).
$$

Define the other two numbers cyclically. The [translation theorem](Lean/TriangleSupport.lean) says that some translation puts all five vertices in the triangle exactly when $m_{BC}+m_{CA}+m_{AB}\ge0$. Translation preserves the sum of the three minima. A shift can make two of them zero, leaving the full sum on the third side. The [interval test](Lean/TriangleQ.lean) bounds these minima across a box. Looking along a diameter gives a [rational test](Lean/EndQ.lean) in which the longitudinal positions of the last two points drop out.

### A real eight-dimensional cube

Allow each coordinate to move independently by at most $0.07$ from

$$
 (a,h,p,b,u,t,c,v)=(0.48,0.61,0.25,0.18,0.35,0.60,0.10,-0.21).
$$

A [fourteen-piece subdivision](Lean/VerifiedBoxes70.lean) uses rational projections on each piece and covers the shared faces. The [formal result](Lean/VerifiedBoxes.lean) gives full dimensionality and strict passage at $s+13000/10^{12}$ for every real tuple in the closed cube. It also gives containment at $1.00722384$, where contact is allowed. No sampling assumption enters this argument.

### Trying to break the projection method

At $r=1.00722384$, Passage tested 16,000 random normalized tuples, 30 rounded equatorial examples and 38 square pyramids. The first search viewed the moving copy along a line through two vertices. It projected the host onto a plane parallel to a triangle formed by three of its vertices and used that triangle as the opening. It tried rotations and reflections, then converted the proposed frames to rational ones.

- Integer replay confirmed triangular fits for **16,019 of 16,068** tuples. The same frames work on coordinate boxes of half-width $0.000132321555$, allowing the translation to change.
- The other **49** include all 30 equatorial examples. For fixed viewing directions the needed triangle size is a positive sinusoid between changes of the supporting vertices, so its minimum occurs at a change. Integer bounds at those angles exclude every rotation in this restricted family for all 49 cases. Other projections succeeded on all 49.
- Lean separately checked the [49 alternate witnesses](Lean/EdgeCases.lean) and three triangular blocks. The full sample counts and angular exclusions come from integer replay. The boxes can overlap and the sampling frequencies give no estimate of the fraction of shape space covered.

A separate archive contains **7,599 projection records** across twelve files. Integer replay checks those files, including the subdivisions and geometric exclusions. Lean proves some of the same regions separately, including the two highest-point examples and the perturbed equatorial family. The replay count describes the archive. It does not count disjoint regions or give a complete certificate.

## The bound that holds for every shape

Every full-dimensional five-point hull admits a strict passage at $1+10^{-43}$. The [explicit theorem](Lean/UniformBound.lean) also gives a strictly larger passage number, even with a redundant point. The [end-on projection](Lean/Transverse.lean) and [interior balls](Lean/DeepBall.lean) control thin configurations. Depending on an affine dependence among the five points, the proof uses a segment crossing a triangle or an [exact flattening](Lean/Padding5.lean) followed by transfer back to the original hull.

The [attainment theorem](Lean/GlobalFive.lean) gives a minimizer with five extreme vertices. A minimizing sequence can be kept away from collapse to a segment or a plane. If the limit has only four extreme vertices, the [tetrahedron theorem](https://devsingh05.github.io/math/results/tetrahedron-nieuwland/) gives the regular value as a lower bound. A [small cap](Lean/CapFamily.lean) realizes that same value with a genuine fifth vertex. Every [square-base pyramid](Lean/SlantAll.lean) has passage number at least $1.00723$.

## Earlier grid checks

The [denominator-five proof](Lean/MeshCover.lean) gives strict passage at $1.2$ on a reduced grid contained in 840 nodes. The [perturbation estimate](Lean/MeshRadius.lean) gives strict passage at $1.0073$ within coordinate half-width $1/900$ of each node. An [earlier obstruction](Lean/Resolution.lean) concerned the extra margin in a sufficient test. The [adaptive criterion](Lean/Adaptive.lean) reduced that margin [locally](Lean/LocalMargin.lean). Both [trial examples](Lean/OldTrials.lean) pass the seventh edition’s local test.

The [original rational grid checker](Lean/RatGrid.lean) pairs a [scale comparison](Lean/ScaleCheck.lean) with a [geometric filter](Lean/RatScreen.lean). Each surviving tuple requires a [local comparison](Lean/RatLocal.lean) or a [rational projection](Lean/RatCheck.lean). The [block checker](Lean/BlockTree.lean) can group tuples together. The present search adds further ways of proving the required geometric conclusion on selected regions.

## Reproducing the checks

Download the [proof bundle](https://devsingh05.github.io/math/five-vertex-nieuwland/v8/Proof.zip) and follow the instructions in `Lean/README.md`. The [build entry point](Lean/GlobalAttempt.lean) brings together 803 project modules. The [verification record](Verification.txt), [axiom audit](Audit/Lean.txt) and [kernel replay](Audit/Replay.txt) document the formal checks. The Audit folder also contains the supplementary search data and integer replay scripts. No journal peer review is recorded.

The proof uses Bence Hervay’s definitions and exact contact data, and the qualitative passage theorem of [Tom Murphy VII and the Noperts contributors](https://github.com/tom7/noperts/blob/df575cc1ba80616d9adc09bfce7f7c2aaedfc0c6/proof/Minimality/FewVertices.lean). The archive gives the full source credits and license texts. [Related work](Prior-work.md) · [Checksums](SHA256SUMS)
