# The five-vertex minimum is attained

How much can you enlarge a polyhedron and still slide it through a straight tunnel in the original? Its Nieuwland number $\nu(K)$ is the supremum of the positive scales that work with positive clearance. The two copies may be oriented independently. Once the motion starts, the enlarged copy slides without turning.

**Some solid with exactly five extreme vertices has the smallest possible Nieuwland number among all such solids.** The exact minimum remains open. [Illustrated summary (PDF)](https://devsingh05.github.io/math/five-vertex-nieuwland/v7/Global-five.pdf) · [Proof and checks (ZIP)](https://devsingh05.github.io/math/five-vertex-nieuwland/v7/Proof.zip) · [Explicit theorem](Lean/UniformBound.lean)

**What changed in the seventh edition.** Lean proves that the proposed lower bound with equality only up to similarity is equivalent to the existence of a [finite rational certificate](Lean/RationalCover.lean). A [new local theorem](Lean/NineMetric.lean) leaves one of the ten distances completely free. The uniform bound remains $1+10^{-43}$. **No complete certificate has been found.**

## What one certificate would establish

Write $B$ for Hervay’s triangular bipyramid and $s$ for its proposed algebraic contact scale, approximately $1.00722382534237$. Consider the following [two claims together](Lean/GridCriterion.lean).

1. Every full-dimensional hull $K$ of five points satisfies $\nu(K)\ge s$.
2. If $\nu(K)=s$, then $K$ is similar to $B$.

The second claim adds rigidity to the proposed lower bound. Hervay’s separate upper certificate for $B$ would identify $s$ with $\nu(B)$, since the lower bound at $B$ is already proved. With that premise the two claims say exactly that $B$ minimizes the passage number and every minimizer is similar to it.

There are two equivalent ways to certify the pair of claims. The [single-grid theorem](Lean/RationalCover.lean) says that they hold if and only if the checker accepts a certificate at **one integer denominator** $n\ge8\,700\,000$. The uniform version says that they hold if and only if **one fixed set of rational data** works at every sufficiently large denominator. The evidence for the scale comparison and the list of projections can all stay fixed as the grid changes.

These equivalences give no successful denominator, no list of projections and no estimate of the work needed to find one. Even the smallest eligible denominator gives $(2n+1)^8$ integer tuples before filtering. This is about $8.40\cdot10^{57}$ tuples. Checking supplied data is a finite computation. The equivalence does not decide whether suitable data exist or give a feasible search time.

## Why nine distances suffice locally

Label three points as the equator and call the other two the poles. Write $\theta$ for the candidate’s height parameter, approximately $1.58054146790664$. In the scale of the original candidate coordinates, suppose the squared distances meet two conditions.

- Each of the three equatorial edges has squared length within $0.002$ of $18$.
- Each of the six edges joining a pole to the equator has squared length within $0.002$ of $6+3\theta^2$.

The [nine-distance theorem](Lean/NineMetric.lean) gives $\nu\ge s$, strictly unless the shape is similar to $B$. **There is no condition on the distance between the poles.** In particular the argument must allow both poles on the same side of the equator.

After aligning the equatorial triangle, the proof subtracts the mean of the three squared-distance errors at each pole to control its displacement parallel to the triangle. For poles near opposite ideal apices, estimating the [two sets of errors together](Lean/LargerMid.lean) keeps the configuration inside the earlier eight-coordinate neighborhood. If the poles are close to the same ideal apex, the shape is close to a [tetrahedron with one apex listed twice](Lean/Twin5.lean). The tetrahedron bound leaves enough room for $\nu>1.0073$ even after perturbation.

## How the checker works

Use the eight coordinates

$$
 (0,0,0),\ (1,0,0),\ (x_0,x_1,0),\ (x_2,x_3,x_4),\ (x_5,x_6,x_7).
$$

For a chosen denominator $n$ put $x_i=k_i/n$ with integers $|k_i|\le n$. A certificate supplies rational numbers $z,r$, rational intervals for the scale comparison and a finite list of projection data. The [scale check](Lean/ScaleCheck.lean) brackets a polynomial root and $\sqrt{6}$ to certify $s<z$. The checker also requires

$$
 z+\frac{13000}{n}\le r.
$$

The [grid checker](Lean/RatGrid.lean) considers every integer tuple in the box. A [geometric filter](Lean/RatScreen.lean) keeps those with height $x_1\ge1/260-0.87/n$, a vertex with absolute third coordinate at least $1/530-0.87/n$, and diameter at most $1+1.74/n$. Every tuple that survives must pass one of two tests.

**Local comparison.** After some relabeling, nine squared distances have to lie close to their target values. The candidate’s original pole distance is $\sqrt{12}\,\theta$. Restoring that scale after normalizing the pole distance to one multiplies squared lengths by $12\theta^2$. The [rational test](Lean/RatLocal.lean) uses $\tau=1.580541467906$ in place of $\theta$, both in the multiplier and in the six mixed-edge targets. Its errors must be strictly below $0.00197$.

**Projection check.** One list entry supplies two orthonormal pairs of rational vectors and a rational translation in the plane. The [rational arithmetic](Lean/RatCheck.lean) checks orthonormality and signed areas for each projected vertex of the copy enlarged by $r$. From that point, each ray toward a different host point must have another host point to its left. The [planar lemma](Lean/PlaneSigns.lean) proves containment in the host shadow. A strict margin in the scale comparison leaves room to shrink the inner shadow.

### Why the tolerances differ

The proof of necessity uses a smaller, open neighborhood given by **ten** squared distances, with errors strictly below $0.00196$. This contains all [diameter-one copies of the candidate](Lean/ModelEdges.lean). Removing it leaves a compact set in the bounded, closed search domain.

The executable test drops the polar edge and allows errors below $0.00197$. Passing it implies errors below $0.00198$ for the nine exact comparisons. A [rounding step](Lean/MeshRound.lean) moves each vertex by less than $0.87/n$, which is at most $10^{-7}$. The [transfer estimate](Lean/LocalBox.lean) then reaches the nine-distance theorem with tolerance $0.002$.

### Why both implications hold

If a certificate succeeds, consider any shape with passage number at most $s$. The [normalization](Lean/BoxNormal.lean) leads to a [bounded region](Lean/BoxCore.lean) and supplies a ball of radius $1/7000$. Rounding this shape gives a tuple that survives the geometric filter. The local comparison gives the lower bound and the equality case directly. A successful projection instead gives a strict improvement after [paying for rounding](Lean/LevelForward.lean), which contradicts the assumed upper limit $s$.

Conversely, suppose the lower bound and rigidity both hold. Outside the smaller ten-distance neighborhood every limiting shape admits a strict passage above $s$. By [compactness](Lean/ZeroMesh.lean) this leaves a [common positive margin](Lean/Library.lean) for all sufficiently fine levels. Strict clearance permits [rational orthonormal frames and translations](Lean/FrameFit.lean) close to the original choices. Each such choice works on an open set. A [finite subcover](Lean/Reuse.lean) therefore supplies a single list that can be reused as the grid is refined.

### Checking blocks of grid points

The [block checker](Lean/BlockTree.lean) splits a rectangular block of integer tuples along a coordinate. Its children are adjacent and include every input of the parent. A leaf can reject a block by the geometric filter, verify the nine-edge condition under one labeling, verify a common projection, or check all points of that leaf directly. [Rational intervals](Lean/PackRange.lean) bound every coordinate. The [screen](Lean/PackScreen.lean) and [projection bounds](Lean/PackFit.lean) account for the whole block, including its boundary.

Lean proves that an accepted tree implies acceptance by the pointwise checker. Conversely a single leaf can check the whole grid point by point. This gives the same equivalence without promising a small tree.

At $n=8\,700\,000$, a [single local comparison](Lean/BlockExamples.lean) covers a block of $161^8$ tuples around the rounded candidate. Increasing the integer half-width from 80 to 800 fails that particular test.

### Testing the boundary with Passage

Passage searched 6,114 perturbations at denominator $10^{12}$, including 6,005 distinct sorted-distance fingerprints. The search targeted the edges of three regions defined by **ten** comparisons under different scaling rules. An integer replay checked the 6,546 retained projection witnesses. The weakest best fit found for any of these inputs was $1.007223889356$. This measures a specific successful passage and gives no upper bound on what that shape can do.

Lean checked [the weakest cases in the three searches](Lean/Retained.lean). Two searches yielded the same case. The two distinct centers admit [continuous neighborhoods](Lean/StressRegions.lean) in which the passage number exceeds $s$. Each of the five vertices may move independently by up to $6.4\cdot10^{-9}$ in Euclidean distance.

At scale $1.00722384$, the [two projection tests](Lean/StressBlocks.lean) also certify containment on disjoint grid blocks with respective integer half-widths 5,229 and 8,867 in each coordinate. Together the blocks contain

$$
  10459^8+17735^8\approx9.93\cdot10^{33}
$$

grid tuples. The boxes are physically small, with coordinate half-widths below $9\cdot10^{-9}$. Adding one step to either half-width fails that interval certificate. A failed certificate does not rule out another fit. The projection tests and the local box leave the rest of the grid unresolved.

## The uniform scale

For every full-dimensional convex hull of five points, a copy enlarged by the factor

$$
 1+10^{-43}
$$

can pass straight through the original with positive clearance. In fact, every such solid has a Nieuwland number strictly above this scale. The result also covers five-point descriptions with a redundant point. See the [matrix statement](Lean/UniformBound.lean) and [exact scale](Lean/OrientStrong.lean).

The first edition proved that some uniform gain exists. The next three gave $10^{-5000}$, $10^{-105}$ and $10^{-56}$ above one. The fifth edition multiplied the guaranteed gain above one by $10^{13}$. The proposed excess is about $0.00722382534237$, still much larger. **Whether Hervay’s triangular bipyramid minimizes the Nieuwland number remains open.**

## Looking along a diameter

The [reduction](Lean/FlatTransfer.lean) only needs to consider solids with $\nu(K)<1.0073$. Scale a diameter to length one and put its endpoints at the origin and $(1,0,0)$. Choose a vertex farthest from the diameter line. Rotate about that line to place this vertex at $(a,h,0)$ with $h>0$. Write $H=\max_i |Z_i|$ for the greatest distance of a vertex from the resulting $XY$ plane.

The earlier reduction gives $h>1/260$ and $H>h/260$. Suppose $H<1/530$. Then $h<260/530$, and looking along the diameter gives a $YZ$ shadow in a rectangle of width $2h$ and height $2/530$.

The $XY$ shadow contains the triangle with vertices $(0,0)$, $(1,0)$ and $(a,h)$. The triangle contains a rectangle of width $1-\alpha$ and height $\alpha h$ for each $0\le\alpha\le1$. Its bottom left corner is $(\alpha a,0)$. Taking $\lambda=1.0073$ and $\alpha=1-2\lambda h$, the enlarged end-on rectangle fits whenever

$$
 \lambda\left(2h+\frac{2}{530h}\right)\le1.
$$

The left side is convex in $h$ and below one at both endpoints of $[1/260,260/530]$, so it stays below one throughout that interval. The [end-on projection](Lean/Transverse.lean) therefore gives $\nu(K)\ge1.0073$, a contradiction. Here containment may include contact, which suffices for a lower bound on the supremum.

Consequently **$H\ge1/530$**. The [weighted ball estimate](Lean/DeepBall.lean) uses this thickness to put a closed ball of radius $d/7000$ around every convex combination whose five weights are each at least $d/5$, for $d>0$. To see why, pick a vertex realizing $H$. Together with the two diameter endpoints and $(a,h,0)$ it gives a tetrahedron. Solving for the changes in its four weights one coordinate at a time bounds each change by $1321d/7000<d/5$. The fifth weight stays fixed.

## How the interior balls give a passage

In both cases below, call the points in the chosen plane the *waist*. Through each remaining vertex draw a line in a common direction transverse to the plane. The [geometric condition](Lean/SwivelDefs.lean) requires that each such line reach the center of a closed ball inside the hull within distance $1.01$ of its vertex. Write $r$ for the common radius, with $0<r\le1/7000$. The [planar estimate](Lean/SwivelGain.lean) gives

$$
 \nu(K)>1+\frac{r^2}{3\,240\,000}.
$$

It applies to the solid with the exactly planar waist. The proof chooses from [21 nearby directions](Lean/SwivelChoice.lean). The ten unordered vertex pairs each exclude at most one choice for each of two tests. The remaining direction allows an affine map that sends the solid [into itself](Lean/SwivelEnd.lean) while [expanding a plane](Lean/SwivelExpansion.lean).

Below $1.0073$ all five points must be extreme by the tetrahedron bound. The proof splits into two cases using an affine dependence $\sum_i a_i P_i=0$ with $\sum_i a_i=0$ and $\sum_i |a_i|=1$. The dividing threshold is $\rho=84/10^{17}$.

**A segment crossing a triangle.** If every $|a_i|\ge\rho$, the five extreme points split into two apices and three triangle vertices. The segment joining the apices meets the interior of that triangle. The five barycentric weights $|a_i|$ give the crossing point. Taking $d=5\rho$ gives radius $r=5\rho/7000=6/10^{19}$. The resulting gain $r^2/3\,240\,000$ exceeds $10^{-43}$ directly.

**Four points close to a plane.** Otherwise choose $j$ with $|a_j|<\rho$ and $i$ with $|a_i|\ge1/5$. Put $d=a_j/a_i$, so $|d|\le5\rho$. The replacement

$$
 P_i' = \frac{P_i+dP_j}{1+d}
$$

puts $P_i'$ exactly in the plane of the three points other than $P_i,P_j$. After a common rescaling, the [flattening lemma](Lean/Padding5.lean) retains an interior ball of radius $r=9/70000$. It also proves that a bound above $s(1+6\rho)$ for the flattened solid gives a bound above $s$ for the original. For $s=1+10^{-43}$ the [exact comparison](Lean/ExactPlane.lean) is

$$
 1+\frac{(9/70000)^2}{3\,240\,000}>s(1+6\rho).
$$

The gain on the left exceeds $5.10\cdot10^{-15}$, while $6\rho=5.04\cdot10^{-15}$. This leaves enough room to transfer the guarantee back to the original five points.

## Why five vertices matter

Let $m$ be the greatest lower bound for the passage numbers of full-dimensional convex hulls of five points in three dimensions. Allow the list to contain a redundant point. Then

$$
  1+10^{-43}<m\le q,\qquad q=2\sqrt{3}-\sqrt{6}.
$$

The point of the [attainment theorem](Lean/GlobalFive.lean) is that some hull with **all five points extreme** has passage number $m$. Requiring five actual vertices gives the same minimum. Because some solid attains the minimum, the strict inequality for every shape also holds for the minimum itself.

For the proof, normalize the diameter to one. A minimizing sequence might become almost a segment or almost planar. In both regimes the proof gives a passage number at least $1.0147$, strictly above $q$. The remaining normalized configurations lie in a compact set. The strict passage condition persists under small perturbations, which gives the semicontinuity needed for a minimum. [Compactness argument](Lean/Attain5.lean)

One problem remains. The limit could have only four extreme points. The [tetrahedron theorem](https://devsingh05.github.io/math/results/tetrahedron-nieuwland/) gives a lower bound of $q$ in that case. The next construction realizes exactly $q$ with a genuine fifth vertex. So even if a minimizer loses a vertex, another minimizer keeps all five.

## A cap that leaves the passage number unchanged

Take the regular tetrahedron $T$ whose vertices have coordinates $\pm1$ with an even number of negative signs. Put $P=(1,1,1)$ and

$$
 U=\operatorname{conv}\left(T\cup\left\{-\frac{251}{750}P\right\}\right).
$$

For every intermediate convex body,

$$
 T\subseteq K\subseteq U\quad\Longrightarrow\quad \nu(K)=q.
$$

The [lower bound](Lean/BumpLower.lean) places the entire enlarged outer solid through the inner tetrahedron at every positive scale below $q$. The [upper bound](Lean/BumpUpper.lean) rules out passing even the inner tetrahedron through the outer solid at any scale above $q$. These two comparisons give the [constant value on the whole interval](Lean/Plateau.lean).

In particular, adding the point $-bP$ gives five extreme vertices for every $1/3<b\le251/750$. At $b=1/3$ the point is still on the opposite face. At the other endpoint it lies one thousandth of the tetrahedron’s altitude beyond that face. The [family theorem](Lean/CapFamily.lean) makes no claim that this interval is maximal.

## The proposed minimum

[Bence Hervay](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) proposed a triangular bipyramid. Its equator is an equilateral triangle and the two apices sit at equal heights on opposite sides. The [contact scale](Lean/Family5.lean) satisfies

$$
 1.00722382534237159199565199348308<s
$$

$$
 s<1.00722382534237159199565199348309.
$$

The proof gives $\nu\ge s$ for the entire centered equilateral family and strict inequality at every other positive height. The [local theorem](Lean/WeightProof.lean) also gives $\nu\ge s+\lVert X\rVert_\infty/100000$ for every perturbation in its eight-coordinate chart with $\lVert X\rVert_\infty\le0.0006$. There is a [criterion using the ten squared distances](Lean/WeightMetric.lean) in the specified normalization.

Every [square-base pyramid](Lean/SlantAll.lean), even with the apex projecting outside the square, satisfies $\nu\ge1.00723$. That excludes this entire family from a counterexample to the contact-scale bound.

Hervay’s [upper certificate for the fixed candidate](https://github.com/bence-hervay/nopert-nieuwland-lean/blob/6e5b9fbf5f24845b10e50ae981332e99f04acc06/Polyhedra/Other/LowestNuTriangularBipyramid/Result.lean) is a separate result. The present build proves the lower and local statements without importing that upper certificate. Neither the value on one solid nor its local optimality settles the global comparison.

## Where a counterexample would have to occur

The [grid theorem](Lean/SharpGrid.lean) compares directly with the actual Nieuwland number of Hervay’s solid. Write the five points in the form

$$
 (0,0,0),\ (1,0,0),\ (x_0,x_1,0),\ (x_2,x_3,x_4),\ (x_5,x_6,x_7).
$$

For any positive integer $n$, take $x_i=k_i/n$ with integers $|k_i|<n$. Require all five vertices to be extreme, no four points coplanar, all ten distances different and all five tetrahedral volumes different. The original comparison holds for all five-vertex solids if and only if it holds on every one of these grids.

In fact, if a strict counterexample exists, there is a constant $d>0$ such that **every sufficiently large denominator** has a whole block of counterexamples. For a suitable integer center $k$, every integer displacement $r$ with $|r_i|<dn$ gives another such point at $(k+r)/n$. A strict failure persists on an open neighborhood. One can avoid the exceptional polynomial equalities there and round inside the remaining open set. Testing finitely many denominators still leaves infinitely many unchecked.

The [separate reduction for the algebraic scale](Lean/GlobalFive.lean) confines the remaining comparison to a normalized eight-coordinate domain and excludes the families already covered. The required inequality on that remaining domain is open.

## What the denominator-five check covers

The [reduced grid](Lean/Grid5.lean) adds a strict normalization to the generic conditions above. The first two points form the unique diameter of length one. The third point is strictly farther from the diameter line than either of the last two. In the notation above, $h=x_1>1/260$ and $H>h/260$. The test applies even when one of the five points is redundant.

For $n=5$ the [integer tests](Lean/MeshLengths.lean) put every admissible point in a larger list of 840 nodes. The [coverage theorem](Lean/MeshCover.lean) proves $\nu>1.2$ and strict passage at $1.2$ on this reduced grid. The [node theorem](Lean/MeshProof.lean) gives the same guarantee for all 840 nodes, even where some of the genericity tests fail.

The result extends beyond the lattice. Each node has an [interior ball](Lean/MeshBall.lean) of radius $1/45$. If each of its eight coordinates changes by at most $1/900$, each vertex moves by at most $\sqrt{3}/900$. The [perturbation estimate](Lean/MeshRadius.lean) proves $\nu>1.0073$ and strict passage at $1.0073$ throughout each of these closed boxes. This excludes those boxes from a search for a smaller value. This finite cover alone leaves the comparison outside the boxes open.

## What happened to the earlier obstructions

An earlier [one-grid test](Lean/MeshExterior.lean) asked for a margin with loss $6090/n$ outside two small neighborhoods. Enlarging only the equatorial radius of the [normalized candidate](Lean/TrapModel.lean) by a factor of $1.000004$ and rounding exposed an [obstruction](Lean/TrapWitness.lean). Allowing the squared lengths to [rescale together](Lean/MeshFlex.lean) covered that [first example](Lean/TrapRepair.lean).

A second enlargement by a factor of $1.000008$ from the original candidate escaped the [revised filters](Lean/FlexGrid.lean). For every denominator from $8\,700\,000$ through $160\,000\,000$, the [resolution theorem](Lean/Resolution.lean) finds a rounded shape $Q$ with

$$
 \nu(Q)<\nu(B)\,\frac{n+6090}{n-6090}.
$$

This inequality is unconditional. Applying it to the earlier test at $s$ uses the separate upper bound $\nu(B)\le s$. The obstruction concerns the extra margin. It gives no example below $s$.

The [adaptive criterion](Lean/Adaptive.lean) lets each grid cell or block use its own ball and margin. The [local coverage proof](Lean/LocalMargin.lean) uses $17.4/n$ around the second trial shape for all sufficiently large denominators.

The new [nine-distance test covers both earlier examples](Lean/OldTrials.lean) after rounding for every $n\ge8\,700\,000$. In fact, hold the pole distance at one and multiply the equatorial radius by $1+\delta$. Every nearest-grid rounding, including either choice at a tie, passes the local test whenever $|\delta|\le0.00005388$. This still leaves the other grid tuples to be checked.

## Reproducing the checks

Download the [proof bundle](https://devsingh05.github.io/math/five-vertex-nieuwland/v7/Proof.zip) and follow the build instructions in `Lean/README.md` after extraction. The bundle includes all 768 project modules, the dependency pin, source licenses and the verification logs. The [verification record](Verification.txt) distinguishes the formal proofs from the supplementary searches. The bundle also includes the boundary search data and replay scripts in the Audit/Search folder. See the [build entry point](Lean/FiniteFive.lean).

The [axiom audit](Audit/Lean.txt) and [kernel replay](Audit/Replay.txt) document the verification. The exact scale is represented in Lean as $1+1/10^{43}$. No journal peer review is recorded.

The proof uses Bence Hervay’s definitions and exact contact data, and the qualitative passage theorem of [Tom Murphy VII and the Noperts contributors](https://github.com/tom7/noperts/blob/df575cc1ba80616d9adc09bfce7f7c2aaedfc0c6/proof/Minimality/FewVertices.lean). The archive gives the full source credits and license texts. [Related work](Prior-work.md) · [Checksums](SHA256SUMS)
