# The five-vertex minimum is attained

How much can you enlarge a polyhedron and still slide it through a straight tunnel in the original? Its Nieuwland number $\nu(K)$ is the supremum of the positive scales that work with positive clearance. The two copies may be oriented independently. Once the motion starts, the enlarged copy slides without turning.

**Some solid with exactly five extreme vertices has the smallest possible Nieuwland number among all such solids.** The exact minimum remains open. [Illustrated summary (PDF)](https://devsingh05.github.io/math/five-vertex-nieuwland/v6/Global-five.pdf) · [Proof and checks (ZIP)](https://devsingh05.github.io/math/five-vertex-nieuwland/v6/Proof.zip) · [Explicit theorem](Lean/UniformBound.lean)

**What changed in the sixth edition.** A [rounded bipyramid](Lean/Resolution.lean) shows why one margin for every grid point can demand too much, even after enlarging the region covered by the local theorem. An [adaptive test](Lean/Adaptive.lean) allows different margins across the grid. The uniform bound is unchanged.

## The uniform scale

For every full-dimensional convex hull of five points, a copy enlarged by the factor

$$
 1+10^{-43}
$$

can pass straight through the original with positive clearance. In fact, every such solid has a Nieuwland number strictly above this scale. The result also covers five-point descriptions with a redundant point. See the [matrix statement](Lean/UniformBound.lean) and [exact scale](Lean/OrientStrong.lean).

The first edition proved that some uniform gain exists. The next three gave $10^{-5000}$, $10^{-105}$ and $10^{-56}$ above one. The fifth edition multiplied the fourth edition’s guarantee by $10^{13}$. The proposed excess is about $0.00722382534237$, still much larger. **Whether Hervay’s triangular bipyramid minimizes the Nieuwland number remains open.**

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

## A finite sufficient test with a margin

The [rounding theorem](Lean/MeshRound.lean) replaces each free coordinate of a normalized shape by its nearest multiple of $1/n$. Every vertex moves by less than $0.87/n$. For a putative counterexample, the radius $1/7000$ lets us compare the rounded hull to two dilations of the original with factors $1-6090/n$ and $1+6090/n$. The [comparison](Lean/MeshLoss.lean) bounds the loss from rounding in the direction needed to rule out a counterexample.

The resulting [sufficient condition](Lean/MeshExterior.lean) for the proposed algebraic lower bound uses **one** integer $n\ge 8\,700\,000$. This test keeps ties and redundant points. Consider all full-dimensional grid hulls $Q$ in the displayed chart with $|k_i|\le n$ and diameter at most $1+1.74/n$. Omit the following two neighborhoods.

- The [local test](Lean/MeshLocal.lean) compares ten squared distances after rescaling and relabeling with the candidate's squared distances, allowing error $0.000075$ in each.
- The node test covers a grid tuple when each of its five vertices is within $0.0019$ of the corresponding vertex of one of the 840 checked nodes.

For every remaining grid point the required inequality is

$$
  \nu(Q)\ge s\,\frac{n+6090}{n-6090}.
$$

Here $s$ is the proposed contact scale. The diameter allowance accounts for the motion of both endpoints of an edge. It excludes copies of the proposed minimizer normalized using a much shorter edge. The threshold on $n$ ensures that errors in the two neighborhood tests are small enough. It gives no guarantee that the displayed inequality holds at that resolution. **No denominator has been verified to meet this condition.** The unrounded comparison for arbitrary five-vertex solids remains open.

### Why the local test needs room to rescale

A [stress test](Lean/TrapWitness.lean) shows a limitation of that sufficient condition. Take the [candidate with pole distance one](Lean/TrapModel.lean), enlarge just the equatorial radius by a factor of $1.000004$ and round to the nearest grid point. At every denominator in the stated range below, the result passes the diameter test but misses both exclusion tests. The [equatorial edges](Lean/TrapLocal.lean) have shifted just far enough.

The rounded solid is within $0.000002$ of the original candidate at every vertex. The candidate contains a [ball of radius $1/10$](Lean/TrapBall.lean). The rounding comparison therefore limits the increase in its passage number to a factor of $(1+0.00002)/(1-0.00002)$. For

$$
  8\,700\,000\le n\le 300\,000\,000
$$

the old margin asks for more than this. In precise terms, if the old grid inequality held at any such denominator, the candidate itself would have passage number strictly above $s$. **Assuming Hervay’s separate upper bound for that one solid**, none of these denominators can work for the old test. The obstruction concerns the extra margin and gives no counterexample to the conjecture.

The [revised local test](Lean/MeshFlex.lean) multiplies all ten normalized squared distances by a common factor $0<t\le1$ before comparison and allows absolute error $0.000134$. For any fixed labeling the ten two-sided constraints are linear in $t$. They can be checked by intersecting intervals. Rounding consumes the remaining tolerance in the local theorem. The choice $t=0.9999963$ [covers the widened example](Lean/TrapRepair.lean) and every grid point at vertexwise distance less than $10^{-7}$ from it.

The [revised condition](Lean/FlexGrid.lean) uses this larger exclusion region with the same margin elsewhere. Lean proves that it retains all earlier exclusions and that one successful grid would suffice. A second example shows how much the margin still asks of the remaining points.

## A limit on the revised grid test

Let $B$ be Hervay’s bipyramid and put $v=\nu(B)$. Keep the poles one unit apart, multiply the equatorial radius by $1.000008$ and round as before. The [resolution theorem](Lean/Resolution.lean) supplies a full-dimensional grid hull $Q$ for **every integer denominator** in the interval

$$
 8\,700\,000\le n\le160\,000\,000.
$$

It satisfies the diameter constraint and escapes both the revised local test and the node test. Yet

$$
 \nu(Q)<v\,\frac{n+6090}{n-6090}.
$$

This statement uses the **actual** value $v$ and requires no upper certificate for $B$. To see the obstruction, each rounded vertex lies within $0.0000038$ of the corresponding vertex of $B$. The ball of radius $1/10$ inside $B$ therefore gives

$$
 \nu(Q)\le v\,\frac{1+0.000038}{1-0.000038}.
$$

Throughout the interval, $6090/n>0.000038$. The margin demanded by the test is larger than the possible increase from this perturbation.

**If $v\le s$**, as in Hervay’s separate upper certificate, the displayed strict inequality rules out the revised grid condition at the algebraic scale $s$ for every denominator in that interval. It does not show $\nu(Q)<v$ or $\nu(Q)<s$. The failure concerns the extra margin. It leaves both the conjecture and the behavior of this test at larger denominators open.

## Letting the margin vary by region

The [adaptive criterion](Lean/Adaptive.lean) keeps the revised filters and the same lower threshold $n\ge8\,700\,000$. At each remaining grid tuple $Q$, one option is to establish the earlier inequality $\nu(Q)\ge s(n+6090)/(n-6090)$. Alternatively, choose a reference tuple $P$ whose hull contains a closed ball of radius $R>0$ about some center $c$. Write $D(Q,P)=\max_i\lVert Q_i-P_i\rVert$ for the largest distance between corresponding vertices. It suffices to find $0<u<1$ with

$$
 D(Q,P)+\frac{0.87}{n}\le uR,
$$

$$
 \nu(P)\ge s\,\frac{1+u}{1-u}.
$$

The second inequality concerns the **reference hull**. Every original tuple that rounds to $Q$ lies within $uR$ of $P$ in the same distance. Dilating the reference hull about $c$ by factors $1-u$ and $1+u$ gives inner and outer bounds for that original hull. The passage comparison then gives it a Nieuwland number at least $s$.

Taking $P=Q$ allows $u=0.87/(nR)$ whenever this is below one. An interior ball with $R>1/7000$ thus reduces the required margin. For example, a radius of $1/10$ would replace $6090/n$ by $8.7/n$. A single reference tuple can also cover a block of grid points if its ball and passage bound pay for the extra distance to each point.

### Covering the example that obstructed the uniform margin

Call the unrounded bipyramid with equatorial radius enlarged by $1.000008$ the trial solid $T_*$, and let $k=\nu(T_*)$. Up to a similarity this solid belongs to the [axial family](Lean/Family5.lean) at height $\theta/1.000008$, where $\theta$ is the candidate’s height parameter. Thus $k>s$ without any assumption about the candidate’s upper bound.

Use $P=T_*$, $R=1/10$ and $u=17.4/n$ in the adaptive test. For any tuple $Q$ with $D(Q,T_*)\le0.87/n$, the two allowances of $0.87/n$ add up to $uR$. The passage inequality follows as soon as

$$
 n>17.4\,\frac{k+s}{k-s}.
$$

The [local coverage theorem](Lean/LocalMargin.lean) therefore accepts **every rounding cell around this trial solid for all sufficiently large denominators**. The loss parameter here is $17.4/n$ instead of $6090/n$. The proof supplies no numerical threshold and makes no claim that coverage starts within the interval above.

Covering all remaining tuples by either method at a single eligible denominator would imply the algebraic lower bound for all shapes. **No such complete adaptive cover has been verified.**

## Reproducing the checks

Download the [proof bundle](https://devsingh05.github.io/math/five-vertex-nieuwland/v6/Proof.zip) and follow the build instructions in `Lean/README.md` after extraction. The bundle includes all 732 project modules, the dependency pin, source licenses and the verification logs. The [verification record](Verification.txt) distinguishes the formal proofs from the supplementary searches. The numerical search data are separate from this proof bundle.

The [axiom audit](Audit/Lean.txt) and [kernel replay](Audit/Replay.txt) document the verification. The exact scale is represented in Lean as $1+1/10^{43}$. No journal peer review is recorded.

The proof uses Bence Hervay’s definitions and exact contact data, and the qualitative passage theorem of [Tom Murphy VII and the Noperts contributors](https://github.com/tom7/noperts/blob/df575cc1ba80616d9adc09bfce7f7c2aaedfc0c6/proof/Minimality/FewVertices.lean). The archive gives the full source credits and license texts. [Related work](Prior-work.md) · [Checksums](SHA256SUMS)
