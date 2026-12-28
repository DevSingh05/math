# The five-vertex minimum is attained

How much can you enlarge a polyhedron and still slide it through a straight tunnel in the original? Its Nieuwland number $\nu(K)$ is the supremum of the positive scales that work with positive clearance. The two copies may be oriented independently. Once the motion starts, the enlarged copy slides without turning.

**Some solid with exactly five extreme vertices has the smallest possible Nieuwland number among all such solids.** The exact minimum remains open. [Illustrated summary (PDF)](https://devsingh05.github.io/math/five-vertex-nieuwland/v4/Global-five.pdf) · [Proof and checks (ZIP)](https://devsingh05.github.io/math/five-vertex-nieuwland/v4/Proof.zip) · [Explicit theorem](Lean/UniformBound.lean)

## A stronger uniform scale

For every full-dimensional convex hull of five points, a copy enlarged by the factor

$$
 1+10^{-56}
$$

can pass straight through the original with positive clearance. In fact, every such solid has a Nieuwland number strictly above this scale. The result also covers five-point descriptions with a redundant point. See the [matrix statement](Lean/UniformBound.lean) and [exact scale](Lean/OrientStrong.lean).

The first edition proved that a uniform gain exists. The second gave $10^{-5000}$ above one and the third gave $10^{-105}$. This fourth edition increases the guaranteed gain by a factor of $10^{49}$ over the third. The gain is still very small next to the proposed excess of about $0.00722382534237$. **Whether Hervay’s triangular bipyramid minimizes the Nieuwland number remains open.**

## Why flattening helps

The key improvement is to make a nearly planar configuration exactly planar and keep track of the cost. In both cases below, call the points in the chosen plane the *waist*. Through each remaining vertex draw a line in a common direction transverse to the plane. The [geometric condition](Lean/SwivelDefs.lean) requires that each such line reach the center of a closed ball inside the hull within distance $1.01$ of its vertex. Write $r$ for the common radius, with $0<r\le 10^{-6}$. The [planar estimate](Lean/SwivelGain.lean) gives

$$
 \nu(K)>1+\frac{r^2}{3\,240\,000}.
$$

It applies to the solid with the exactly planar waist. The proof chooses from [21 nearby directions](Lean/SwivelChoice.lean). The ten unordered vertex pairs each exclude at most one choice for each of two tests. The remaining direction allows an affine map that sends the solid [into itself](Lean/SwivelEnd.lean) while [expanding a plane](Lean/SwivelExpansion.lean).

The [reduction](Lean/FlatTransfer.lean) only needs to treat solids with passage number below $1.0073$. After normalizing the diameter to one, it uses an affine dependence $\sum_i a_i P_i=0$ with $\sum_i a_i=0$ and $\sum_i |a_i|=1$. The dividing threshold is $\rho=4\cdot10^{-20}$.

**A segment crossing a triangle.** If every $|a_i|\ge\rho$, the five extreme points split into two apices and three triangle vertices. The segment joining the apices meets the interior of that triangle. The five barycentric weights $|a_i|$ give the crossing point. The [weighted ball estimate](Lean/WeightBall5.lean) gives radius $r=5\rho/10^6=2\cdot10^{-25}$. The resulting gain $r^2/3\,240\,000$ exceeds $10^{-56}$ directly.

**Four points close to a plane.** Otherwise choose $j$ with $|a_j|<\rho$ and $i$ with $|a_i|\ge1/5$. Put $d=a_j/a_i$, so $|d|\le5\rho$. The replacement

$$
 P_i' = \frac{P_i+dP_j}{1+d}
$$

puts $P_i'$ exactly in the plane of the three points other than $P_i,P_j$. After a common rescaling, the [flattening lemma](Lean/Padding5.lean) retains an interior ball of radius $r=9\cdot10^{-7}$. It also proves that a bound above $s(1+6\rho)$ for the flattened solid gives a bound above $s$ for the original. For $s=1+10^{-56}$ the [exact comparison](Lean/ExactPlane.lean) is

$$
 1+\frac{(9\cdot10^{-7})^2}{3\,240\,000}
 =1+2.5\cdot10^{-19}.
$$

Since $6\rho=2.4\cdot10^{-19}$, we have

$$
 1+2.5\cdot10^{-19} > (1+10^{-56})(1+6\rho).
$$

This leaves enough room to transfer the improved guarantee back to the original five points.

## Why five vertices matter

Let $m$ be the greatest lower bound for the passage numbers of full-dimensional convex hulls of five points in three dimensions. Allow the list to contain a redundant point. Then

$$
  1+10^{-56}<m\le q,\qquad q=2\sqrt{3}-\sqrt{6}.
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

## Reproducing the checks

Download the [proof bundle](https://devsingh05.github.io/math/five-vertex-nieuwland/v4/Proof.zip) and follow the build instructions in `Lean/README.md` after extraction. The bundle includes all 697 project modules, the dependency pin, source licenses and the verification logs. The [verification record](Verification.txt) distinguishes the formal proofs from the supplementary searches. The numerical search data are separate from this proof bundle.

The [axiom audit](Audit/Lean.txt) and [kernel replay](Audit/Replay.txt) document the verification. The exact scale is represented in Lean as $1+1/10^{56}$. No journal peer review is recorded.

The proof uses Bence Hervay’s definitions and exact contact data, and the qualitative passage theorem of [Tom Murphy VII and the Noperts contributors](https://github.com/tom7/noperts/blob/df575cc1ba80616d9adc09bfce7f7c2aaedfc0c6/proof/Minimality/FewVertices.lean). The archive gives the full source credits and license texts. [Related work](Prior-work.md) · [Checksums](SHA256SUMS)
