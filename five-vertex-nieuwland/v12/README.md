# The five-vertex minimum is attained

How much can you enlarge a polyhedron and still slide it through a straight tunnel in the original? Its Nieuwland number $\nu(K)$ is the supremum of the positive scales that work with positive clearance. The two copies may be oriented independently. Once the motion starts, the enlarged copy slides without turning.

**Some solid with exactly five extreme vertices attains the minimum.** Its identity remains open. The [new uniform bound](Lean/Uniform12.lean) holds for every shape. Writing $m$ for the minimum gives

$$
 1+10^{-28}<m\le 2\sqrt3-\sqrt6.
$$

[Illustrated summary (PDF)](https://devsingh05.github.io/math/five-vertex-nieuwland/v12/Global-five.pdf) · [Proof and checks (ZIP)](https://devsingh05.github.io/math/five-vertex-nieuwland/v12/Proof.zip) · [Current Lean results](Lean/Passage12.lean)

## A larger guaranteed enlargement

Every full-dimensional hull of five points admits strict passage at $1+10^{-28}$. The new guarantee applies even when one of the five points is redundant. The [matrix theorem](Lean/Uniform12.lean) states it in the original definition of the problem. The [eleventh edition](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-c54727d8cee5) gave $1+10^{-43}$. The guaranteed excess over one has therefore grown by **a factor of $10^{15}$**. It remains tiny compared with the conjectured excess of approximately $0.00722382534237$.

[The global argument](Lean/Chord12Universal.lean) uses no enumeration of the large grid. The problem of identifying the minimizing solid and proving the proposed sharp bound remains open.

## How the uniform estimate improves

Normalize a diameter to length one and place it on the $x$ axis. Take a point farthest from that line and rotate it to $(a,h,0)$, with $h>0$. Let $k$ be the spread of the five $z$ coordinates divided by $h$. The [projection bound](Lean/Shape12Slab.lean) gives

$$
 \nu(K)\ge\frac{1}{\min(2h,0.9510566)+k}.
$$

For context, Bezdek and Fodor studied the maximal possible width of polygons of unit diameter, as described in [Bingane’s survey of the bounds](https://arxiv.org/pdf/2010.02490). The numerical constant here comes from a [finite choice of directions](Lean/Shape12Rays.lean) and a [count of changes of supporting vertices](Lean/Shape12Width.lean) for the projection to the $xy$ plane. A [rational pentagon](Lean/Shape12Pentagon.lean) of diameter one has width greater than $0.9510565$ in every planar direction. This limits the improvement available from that width estimate alone.

If the passage number is below $1.0073$, then $h>1/113$, some $|z_i|\ge1/233$ and $k>0.04169$. The [rounded tests](Lean/Shape12Screen.lean) include a margin for moving the coordinates to a grid. The [new interior ball estimate](Lean/Chord12Ball.lean) gives different allowances to the coefficients representing a point as a convex combination. In the [resulting normalization](Lean/Chord12Orient.lean), the hull contains a ball of radius $1/934$. A combination in which all five weights are at least $467d$ can be the center of a ball of radius $d$ inside the hull.

### A chord controls a plane

For the remaining shapes, the construction starts with three or four coplanar points. A projection along a chosen direction sends the other points inside the hull with room for a ball of radius $\delta$. With at most four active points there are at most six connecting segments. The [angular separation argument](Lean/Shape12Ordered.lean) and [selection of axes](Lean/Shape12Axes.lean) use seven candidate adjustments. The [chord selection](Lean/Chord12Choose.lean) uses the slope parameter $\delta/(15\sqrt{\eta})$, where $\eta=(a^2+b^2)/(1+a^2+b^2)$ for the selected direction $(a,b,1)$.

The [affine map](Lean/Chord12Map.lean) uses both endpoints of the selected chord. Keeping the signed cross terms together in the [squared length estimate](Lean/Chord12Energy.lean) gives an [expansion on a plane](Lean/Chord12Pass.lean). Under the [projection hypotheses](Lean/Chord12Gain.lean) with $0<\delta\le1/1000$, the resulting estimate is

$$
 \nu(K)>1+\frac{\delta^2}{1360}.
$$

The earlier estimate used $3240000$ in the denominator. To get a guarantee independent of the shape, take a signed affine dependence of the five vertices and normalize the sum of the absolute coefficients to one. The [two cases](Lean/Chord12Both.lean) use the threshold $\rho=18/10^{11}$.

- **All coefficient magnitudes are at least $\rho$.** The segment joining two vertices crosses the triangle of the other three. At the intersection the argument can use $\delta=\rho/467$. The resulting excess is greater than $1.092\cdot10^{-28}$.
- **A coefficient magnitude is smaller than $\rho$.** Move one point into the plane of three others and use $\delta=1/1000$. The [transfer estimate](Lean/Chord12Thin.lean) brings the passage back to the original shape. The arithmetic required here is $(1+10^{-28})(1+4.02\rho)<1+(1/1000)^2/1360$.

## Displaced poles

Give an equilateral triangle circumradius one. Put a pole on each side of its plane, at heights $h,b>0$ and lateral distances $r,t$ from the central axis. The [shared edge construction](Lean/Ana12Pose.lean) places a side of the enlarged shadow exactly along an edge of the opening. A [choice among the three edges](Lean/Ana12Orbit.lean) and [two side estimates](Lean/Ana12Bounds.lean) yield the [asymmetric bound](Lean/Ana12.lean) $\nu(K)\ge2509/2491$ when $r,t\le1/2$ and

$$
 h\le1.0595(1+r),\qquad 2t+0.242b\le1,\qquad 1.918t+0.6186b\le1.089.
$$

The roles of the poles may be exchanged. For example, suppose both heights lie between $1$ and $1.1177$ and both offsets are at most $0.18$. For a possible minimizer, [both model offsets must be below $0.055$](Lean/Ana12Near.lean). This conclusion survives [independent movements](Lean/Ana12Stable.lean) of all five vertices by at most $0.00000025$ in these units. For equal heights and centered poles the particular pair of views used in the proof has an [exact height cutoff](Lean/Ana12Sharp.lean) of $94977919/89640000$, even allowing free translation.

## Changing two coordinates at a time

The separate computational search started with the 116,374,987 boxes left by version 11. It subdivided the two long intervals for the positions of the last two vertices along the diameter. Each pass tried a triangular opening on pairs of quarters and then pairs of eighths, before further geometric and two-apex checks.

| Disposition | Share of the incoming grid tuples |
| --- | ---: |
| Projection certificates | 45.64453% |
| Geometric exclusions | 0.73129% |
| Still open | 53.62418% |

The integer replay removed **46.37582%** of the incoming tuples. It closed 12,946,905 entire parent boxes. Subdivision left **327,545,164** smaller boxes containing **0.09143314%** of the original raw grid. This includes impossible configurations. The percentage does not measure the remaining proof work. The large count is external to Lean. The [54 formal examples](Lean/Bulk12.lean) give a bound of $1.00722384$ throughout their closed real regions.

### A vertical direction that cannot be shared

Fix the triangle with corners $(0,0),(1,0),(0.45,0.021)$. In space, put the first three vertices at those positions with third coordinate zero. Add $(p,-0.014,0.015)$ and $(t,-0.014,-0.0149)$. Use $(p,t)=(0.88,0.02)$ for one solid and exchange these numbers for the other.

[Both solids](Lean/Bulk12Pair.lean) have five extreme vertices and diameter one. [Each fits](Lean/Bulk12Match.lean) in that opening at scale $1.00722384$, allowing boundary contact. Yet no single unit direction for the vertical coordinate works for both even at $0.77$. Each copy may choose its own sign, horizontal direction and translation. The [positive bound and the obstruction](Lean/Bulk12Stable.lean) both survive independent changes of up to $0.000002$ in each normalized coordinate of the two examples. The obstruction concerns this specific opening.

## Results through the eleventh edition

The [version 11 proof](Lean/Passage11.lean) and earlier results follow. Counts in this section refer to their original searches.

**All 128 largest boxes left by the [tenth edition](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-e58058db3e2d) now have complete Lean proofs.** On every one of these closed eight-dimensional regions the passage number is at least **1.00722384**. The proof covers the points between grid nodes as well. Whether any five-vertex solid has a smaller passage number than Hervay’s proposed minimizer, with $s\approx1.00722382534237$, remains open.

Two sweeps removed **27.02405%** of the previously open grid tuples. The remaining **116,374,987 boxes** contain **0.17050730%** of the original raw grid. The grid includes geometrically impossible tuples.

## Nine pieces cover the largest box

A box describes ranges for eight coordinates of a normalized solid. The ranking uses the number of integer tuples in each box, with all coordinates expressed in units of $10^{-12}$. Box 98,722,568 had the most such tuples in the previous list. Its last two vertices can each slide a long way along the direction of the unit diameter. These two longitudinal coordinates vary over nearly $0.45$ and $0.36$ respectively.

The [proof for this box](Lean/Twin11Largest.lean) divides just those two intervals. Six of the resulting nine pieces admit fixed viewing directions with a translation that depends on the shape. On the other three pieces both viewing directions change with the shape. Every piece includes the entire intervals for the six other coordinates. Adjacent pieces share the dividing face. The [joining argument](Lean/Twin11Cover.lean) therefore covers every real point, including ties on a cut.

The [full list of 128 boxes](Lean/Twin11.lean) uses the same approach. The four further groups of proofs cover [ranks 2–32](Lean/Twin11A.lean), [33–64](Lean/Twin11B.lean), [65–96](Lean/Twin11C.lean) and [97–128](Lean/Twin11D.lean).

| Projection choices in the proof | Pieces |
| --- | ---: |
| Both directions fixed on the piece | 752 |
| Both directions vary with the shape | 167 |
| Total | 919 |

For each piece, a pair of quaternions describes the two orientations. Their coefficients and the translation can vary affinely in the shape coordinates. The search adjusts the orientations, their changes across each interval, and all eight interval widths. It optimizes a smooth approximation to the [integer test](Lean/CamCheck.lean) for containment. Lean checks the exact inequalities for the selected data. The [comparison with the rounded grid](Lean/Twin11Cover.lean) also accounts for a possible error in the input coordinates. In every case the orientations stay fixed during the actual passage.

### Trying to freeze the two views

A separate experiment fitted a region about the center of each of the same 128 boxes. The baseline optimized both central orientations and allowed translation to vary. A second search could also adjust both orientations with the shape. It gave a larger certified region on 124 inputs and tied on four. The median fractions of each parent’s real volume covered by a single region were 16.79% and 19.15% respectively. The two searches can choose different central orientations.

Now take the center orientations of the second search and hold those particular orientations fixed. In [31 examples](Lean/Twin11Frozen.lean) no translation can give a fit at a selected corner at any scale at least $1.00722369$. In [five of them](Lean/Twin11Fail.lean) the failure persists even for an unenlarged copy. Three balanced support directions eliminate the translation from the inequalities. These obstructions apply to the specified pair of orientations. Other fixed choices might succeed.

## A bound for thin shapes

Take a full-dimensional hull of five points and normalize a diameter to length one. Look along that diameter. Use the direction to a farthest projected vertex as the first transverse axis. Let $w$ bound all pairwise distances of the five projected vertices. The [transverse diameter theorem](Lean/Geo11Width.lean) gives

$$
 \nu(K)\ge \frac{1}{0.975+w}.
$$

In particular, $w\le0.0178278$ gives $\nu(K)\ge1.007224$ and strict passage at $s$. If the greatest distance from the diameter line is $h$, the [radius estimate](Lean/Geo11.lean) follows by taking $w=2h$. It gives $\nu(K)\ge1.0073$ for $h\le0.0088764$.

To see where $0.975$ comes from, first suppose the longitudinal coordinates are all different. For each triple, take the middle point and subtract the point at the same longitudinal coordinate on the segment joining the other two. This gives ten transverse vectors. Let $D$ be their greatest length.

Use the direction of a longest vector as a reference, and choose [seven additional directions](Lean/Geo11Rays.lean) relative to it. Each vector can have absolute projection greater than $0.975D$ on at most one of these seven directions. A vector with projection greater than $0.9999999999D$ on the reference direction cannot exceed $0.975D$ on any of the other seven. The longest vector already exceeds the reference threshold.

If every direction exceeded its threshold, a [small perturbation](Lean/Geo11Dense.lean) removing ties would give eight distinct maximizing triples. The [counting argument](Lean/Geo11Count.lean) allows at most seven. The [resulting direction](Lean/Geo11Profile.lean) supplies a tilted moving coordinate of width at most $0.975D$. Its perpendicular transverse coordinate has width at most $w$. The host shadow contains a unit segment and a transverse segment of length $D$. [Convexity](Lean/Geo11Frames.lean) gives a fit at any positive scale $r$ with $r(0.975+w)\le1$. A limiting argument covers coincident longitudinal coordinates.

## Choosing the cut and the projections together

The first search of this edition started with all **125,427,695** open boxes from the previous ledger. Passage estimated what would be left on both sides of each proposed cut, taking account of the geometric constraints and possible projection fits. A decision tree ranked projected views separately on the two sides. An integer verifier checked the chosen cuts and witnesses.

| First sweep | Share of incoming grid tuples |
| --- | ---: |
| Excluded by ordering or geometric constraints | 2.56240% |
| Covered by a pair of triangles | 9.72916% |
| Still open after this sweep | 87.70844% |

The sweep removed **12.29156%** of its input tuples. Of the 39,075,649 parents cut, 5,018,201 closed completely. The other cuts could leave more than one child open. The 138,947,734 boxes retained at this stage contain **0.20492956%** of the original raw lattice. Lean checks [45 of the projection regions](Lean/RankSamples.lean). The full counts come from integer replay outside Lean.

This first pass does not yet credit the camera proofs or the new thin-shape theorem. The raw lattice includes impossible configurations, so the percentages do not measure the effort required to finish the proof.

### A test with three support directions

A triangular host opening with vertices $(0,0),(1,0),(a,h)$ has three outward normal directions. For a moving view with orthonormal rows $u,v$, let $H_B(d)$ be the largest dot product of $d$ with a vertex allowed by a box $B$. The [three-direction test](Lean/Aperture11.lean) uses the inequality

$$
 r\bigl(H_B(-hu+av)+H_B(hu+(1-a)v)+H_B(-v)\bigr)\le h.
$$

The three maxima can come from different vertices. The test pulls each direction back to three dimensions before bounding its support. Four checks at the endpoint pairs for $a,h$ cover the whole rectangle, and the translation can be chosen separately for each solid.

### Sixty directions replace a continuous search

Consider a triangular opening and fix the moving projection plane. The remaining choices are the rotation within that plane, the handedness and a translation. The [exact test](Lean/RollGeometry.lean) tries at most **60 directions for each handedness** when the moving shadow contains at least two distinct points. It works for any triangle of positive height after a similarity taking one side to the unit interval.

To see why, choose an angle that fits. Denote its direction on the unit circle by $(p,q)$. After eliminating translation, each side contributes the maximum of five linear functions of $(p,q)$. Select one maximizing vertex on each side. Move along the tangent in whichever direction makes the sum for those three vertices nonincreasing.

If the three vertices stayed maximal forever, the total support cost in the tangent direction would be nonpositive. A nonconstant shadow has positive cost in every unit direction. So at some first time a different linear function ties a selected one, possibly immediately. The [tangent argument](Lean/RollEvent.lean) shows that the new direction still fits after normalization. The unnormalized vector has length at least one.

At a tie, two projected points have equal support on one of three sides. Each side and ordered pair of distinct vertices gives one candidate direction perpendicular to the difference of the two linear forms. Reversing the pair reverses the direction. Discard zero differences. This gives at most $3\cdot5\cdot4=60$ candidates. [Squaring the comparison](Lean/RollFinite.lean) after checking signs gives an exact [rational test for an optimum](Lean/RollLimit.lean).

The broader problem of fitting similar copies of convex polygons has a substantial literature, including [Timothy M. Chan and Isaac M. Hair, SoCG 2024](https://doi.org/10.4230/LIPIcs.SoCG.2024.34). The result used here specializes to a triangular opening. The number 60 concerns a **fixed** moving projection plane. The possible planes still form a continuous family.

### A sharp failure of the end-on test

Take the five points

$$
 (0,0,0),\quad (1,0,0),\quad (0.5,0.753,0),
$$

$$
 (0.282,0.188,0.339),\quad (0.329,0.507,-0.297).
$$

Use the first three points as the triangle in the $xy$ plane. Project the moving copy onto the $yz$ plane. With boundary contact allowed, the [exact maximum scale](Lean/RollExample.lean) over all planar rotations, reflections and translations is

$$
 \sqrt{\frac{535508500000}{645552792369}}=0.9107880049\ldots
$$

So this method cannot even fit the original size. With unrestricted views, Lean proves **at least 1.00722384** for this same solid and its whole box. The example has five extreme vertices. It belongs to box 98,722,501 in the previous search. The last page of the [illustrated summary](https://devsingh05.github.io/math/five-vertex-nieuwland/v12/Global-five.pdf) shows the optimal restricted fit.

## The second sweep

The second pass started from all 138,947,734 boxes left by the first. Its three-direction tests succeeded on 17,418,831 whole boxes and 37,788,119 half boxes. [Twenty examples](Lean/ApertureSamples.lean) from the stream have additional Lean checks. This large pass uses a finite menu of rational frame proposals. The sixty-direction theorem is a separate exact comparison for a fixed plane.

| Stage | Boxes still open | Original raw grid retained |
| --- | ---: | ---: |
| Version 10 | 125,427,695 | 0.23364863% |
| First pass | 138,947,734 | 0.20492956% |
| Second pass | 116,374,987 | 0.17050730% |

The second pass removed **16.79712%** of its input tuples. It credited the camera proofs only for surviving parts of the ranked boxes and applied the new thin-shape cutoff to the remaining tuples. Taken together, the two integer replays removed **27.02405%** of the tuples left by version 10. These counts use external verifiers. The [Lean reduction](Lean/Passage11.lean) keeps the unproved global comparison explicit.

## Results through the tenth edition

The [tenth-edition proof](Lean/FrontierAttempt.lean) and earlier results follow. The open counts below refer to their respective editions.

**What changed in the tenth edition.** Lean proves a passage number of at least **1.01** for a family of pyramids with narrow trapezoidal bases. The apex can extend arbitrarily far to the side. The theorem survives small independent perturbations of all five vertices with a lower bound of **1.0077**. Both numbers exceed the proposed minimum $s\approx1.00722382534237$. The uniform guarantee for all shapes remains unchanged.

Two successive sweeps started from all 65,286,713 open boxes in the [ninth edition](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-2eaa7dc78548). Integer replay removed **20.66276% of the previously unresolved tuples**. The remaining boxes contain **0.23364863% of the original raw grid**, which includes impossible coordinates. **No complete covering has been found.**

## A long, narrow pyramid with a skew apex

Take the base vertices

$$
 (0,a,0),\ (0,-b,0),\ (1,c,0),\ (1,-d,0).
$$

Choose $0<w\le1/64$ and allow $a,b,c,d$ to vary independently in $[0.92w,w]$. The apex $(x,y,z)$ satisfies $0\le x\le1$ and $z>0$. Its sideways coordinate $y$ is unrestricted. This includes every rectangular base with aspect ratio at least 32 when the longitudinal coordinate of the apex is between the two ends.

The [trapezoid theorem](Lean/Region10.lean) gives $\nu\ge1.01$, with strict passage at every positive scale below $1.01$. The base contains the rectangle $[0,1]\times[-0.92w,0.92w]$. Write $H=\sqrt{y^2+z^2}$ for the distance of the apex from the long axis. The [choice of projection](Lean/Region10Data.lean) depends on $H$.

- For $H\le2.18w$, the [small-height construction](Lean/Region10Low.lean) turns the moving shadow in the transverse plane to fit inside the central part of that rectangle.
- For $2.18w\le H\le0.94$, rotate the host view about the long axis. A triangle of height $H$ appears above the unit base. The moving shadow has width at most $H+w$ and height at most $2w$. The inequality $1.01(H+w+2w/H)\le1$ gives the required fit.
- For $H\ge0.94$, the [large-height construction](Lean/Region10Wide.lean) inclines the moving view and chooses a sign according to the apex position. This keeps the projected width at most $2w$ while making room for the height.

The [stability theorem](Lean/Region10Ball.lean) permits each vertex to move independently by up to

$$
 \frac{wz}{5000(1+|y|+z)}
$$

in Euclidean distance. Every perturbed hull is full-dimensional, satisfies $\nu\ge1.0077$ and permits strict passage at $s$. This includes perturbations that destroy coplanarity of the four base vertices.

## What the first sweep removed

The search used the same denominator $10^{12}$ and trial enlargement $1.00722384$ as the ninth edition. Integer replay checked 184,726,146 cuts. The table partitions the **raw tuples left open by the ninth edition**.

| Outcome | Boxes | Share of input tuples |
| --- | ---: | ---: |
| Order or geometric exclusion | 100,678,233 | 11.08761% |
| Verified projection | 8,792,668 | 7.03793% |
| Still open | 140,541,958 | 81.87446% |

Together the first two rows remove **18.12554%** of the input. The retained boxes account for **0.24112076%** of the original coordinate grid, down from 0.29450058%. The number of boxes grew because subdivision replaced some large regions with many smaller ones. These counts include geometrically impossible tuples and give no estimate of the share of admissible solids left to prove.

Among the projection certificates, 1,995,278 boxes use different spin angles at the two endpoints of a coordinate interval. A separate stress check found two five-corner shapes in one of these boxes with distinct pairwise distances on each. A varying angle succeeds on the box, but no single common end-on spin works for both shapes in the prescribed triangle, even with independent translations. The integer check splits the direction circle for the two choices of reflection into 29 intervals and certifies a violated inequality on each. This is an obstruction to a restricted method. The large tree and this angular check were replayed outside Lean.

## Views that follow a change of shape

An end-on spin changes the orientation of a shadow within its plane. A tilt changes the sight line itself. The [sight-line theorem](Lean/SightLine.lean) interpolates a tilt and two translation coordinates between a pair of certified endpoint views. During the interpolation the longitudinal coordinates of the moving vertices stay fixed. The [support bounds](Lean/LiftSupport.lean) use one common host view throughout. Under these conditions the unnormalized projected points are convex combinations of the endpoint projections in the host shadow. [Normalizing the moving frame](Lean/VerticalView.lean) compresses the shadow vertically toward a unit segment inside that same convex shadow. The orientation is chosen before each passage.

### The second sweep

A second pass tested all 140,541,958 boxes left by the first. It accepted 15,114,263 whole boxes, including **536,556 using distinct endpoint tilts**. The other successes used constant tilts, sometimes allowing the translation to differ between faces. These descriptions refer to the successful witnesses. They do not rule out simpler placements.

| Stage | Boxes still open | Share of the original raw grid retained |
| --- | ---: | ---: |
| Ninth edition | 65,286,713 | 0.29450058% |
| First sweep | 140,541,958 | 0.24112076% |
| Second sweep | 125,427,695 | 0.23364863% |

The second pass removed **3.09892%** of the tuples entering it. The two sweeps together leave about $4.55\cdot10^{93}$ tuples in **125,427,695 boxes**. The first pass created smaller boxes. The second used that partition directly. The ledger counts each removed tuple only once.

Lean checks [twenty examples from the second sweep](Lean/SecondSamples.lean). These are the first five accepted boxes with distinct endpoint tilts along each of the four transverse coordinates, in stream order. The checker gives $\nu\ge1.00722384$ for every full-dimensional input in their real regions. The complete counts come from separate integer replays of the two sweep records. An open box may overlap a region handled by another geometric argument.

The [covering theorem](Lean/SightCover.lean) lets a tree use the new sight-line test alongside the earlier projection tests. It keeps a box whenever a test fails or a cut is invalid. Lean proves that an empty remainder would imply both the proposed minimum and uniqueness up to similarity. The current tree still has a nonempty remainder.

### When the direction has to change

In a box from sample row 1253 of the new sweep, [one rule for varying the spin](Lean/Corners10.lean) works at scale $1.00722384$ on every grid tuple. [Two endpoint examples](Lean/Corners10Real.lean) meet the normalization and ordering conditions. Each has five extreme vertices. Lean proves the following [separation on the closed real box](Lean/Corners10Cube.lean).

- Allowing the angle to vary gives $\nu\ge1.007223839$ throughout the box and strict passage at the proposed scale $s$.
- Even at $1.0064$, no single horizontal direction works at both endpoints in the prescribed triangle when viewed along the diameter. The endpoints may use different translations and different choices of reflection.

This comparison fixes the triangular opening method. The [two-apex proof](Lean/DiamondView.lean) allows a different kind of opening. For the final two vertices, the integer check uses longitudinal coordinates 0.46 and 0.54. The Lean examples use 0.50 and 0.50. These coordinates drop out of the end-on inequalities.

The [interpolation checker](Lean/AdaptiveSight.lean) can use more than one transverse coordinate by nesting the endpoint tests. Lean verifies [twelve positive examples](Lean/TiltExamples.lean) and the [transfer to every real point of a box](Lean/SheetSound.lean). The [negative criterion](Lean/TiltFailure.lean) uses four support inequalities to test whether two opposite faces can share a common tilt with separate vertical shifts. In [eight of the twelve examples](Lean/TiltBlocks.lean), no common tilt passes this support test even with a separate vertical shift on each face. This fixes the host frame and the moving horizontal axis. Other views or proofs of containment may still work.

### A fixed 3D tilt can fail even without enlargement

[Two explicit five-vertex solids](Lean/Reaim.lean) separate fixed and adaptive views when the host projection is $(x,y)$ and the moving horizontal coordinate is $(99y+20z)/101$. The second moving coordinate can be any

$$
 S x+T(99z-20y)/101,\qquad S^2+T^2=1.
$$

[Lean checks both statements for the same pair](Lean/ReaimSharp.lean).

- With separate choices of $(S,T)$ the enlarged copies fit at $1.00722384$, allowing boundary contact.
- With a single choice of $(S,T)$ the two fits are impossible even at scale $1$. Each solid can choose its own translation. The test uses the whole projected host polygon.

Four necessary inequalities in $S,T$ come from balanced triples of support directions. Their intersection misses the unit circle. These are actual full-dimensional solids with five extreme vertices. Their coordinates come from a training box and need not be in diameter order. A different host or a different moving horizontal axis could change the conclusion.

### Testing both views on retained boxes

A separate experiment selected 2,304 distinct boxes from the ninth edition. It included the 128 largest by lattice count, 2,048 chosen by a deterministic hash of the index, and 128 with the smallest maximum coordinate span. A baseline lets just the translation vary. A second rule also lets the two three-dimensional orientations vary, using normalized quaternions with affine coefficients. Both rules start from the same central pose for each box.

Each rule covered 14 whole boxes. Thirteen were common to both. [Lean checks all 15 distinct boxes](Lean/Camera10Data.lean) with the margin needed for rounding. It also checks subregions around the centers of the four largest boxes. Across all 2,304 inputs the adaptive rule gave a larger certified subregion on 856, including 94 of the 128 most compact boxes. These comparisons use the particular projections found by the search.

The [negative controls](Lean/Camera10.lean) are stronger than a comparison of two fitted widths. On the two subregions from indices 56,826,178 and 56,648,171, the adaptive views succeed while the central orientations fail at a corner for **every** translation and every scale at least $1.00722369$. This excludes just the specified pair of central orientations in each case. The sample overlaps other tests and its counts are kept separate from the global sweep.

## Results through the ninth edition

The [ninth-edition proof](Lean/AngleAttempt.lean) and the earlier regions remain available. Counts in the historical account below describe the search up to that edition.

**What changed in the ninth edition.** A projection angle can now depend on the shape within a box. A separate argument uses a pair of triangles to make a larger opening. Passage applied the new tests to all 4,843,672 boxes retained in the eighth edition. After removing overlaps and applying further geometric cuts, **48.0518% of the previously unresolved grid tuples were eliminated**. **No complete covering has been found.**

A [new theorem](Lean/Cone9.lean) proves the proposed lower bound and its equality condition throughout a neighborhood of every centered equilateral bipyramid, at every positive height.

## The target and the gap

[Bence Hervay](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) proposed a triangular bipyramid $B$ with an equilateral equator. The [contact scale](Lean/Family5.lean) is $s\approx1.00722382534237$. The global goal here includes a proposed equality case.

1. Every full-dimensional convex hull $K$ of five points satisfies $\nu(K)\ge s$.
2. If $\nu(K)=s$, then $K$ is similar to $B$.

The lower bound holds at $B$. With Hervay’s [separate upper certificate](https://github.com/bence-hervay/nopert-nieuwland-lean/blob/6e5b9fbf5f24845b10e50ae981332e99f04acc06/Polyhedra/Other/LowestNuTriangularBipyramid/Result.lean), these claims would identify the minimum and its unique shape. The present build studies the [two claims](Lean/GridCriterion.lean) without importing that upper certificate.

The seventh edition proved that the pair of claims is [equivalent to a finite rational certificate](Lean/RationalCover.lean) at some denominator $n\ge8\,700\,000$. Equivalently, one fixed set of rational data works on every sufficiently fine grid. Checking supplied data is finite. The equivalence gives no successful denominator or estimate of the time needed to find a certificate.

The eighth and ninth editions use $n=10^{12}$ and $r=1.00722384$. The [exact comparison](Lean/Domain8Q.lean) gives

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

## What remains after two projection searches

The [initial box](Lean/Domain8Q.lean) has about $1.95\cdot10^{96}$ integer tuples. Many of those tuples violate the geometric conditions. Each tuple has the same weight in the table. **The percentages count raw tuples.** They do not estimate how much of shape space has been proved or how close the proof is to completion.

| Stage | Share of the eighth edition’s open tuples left | Share of the initial box left |
| --- | ---: | ---: |
| Eighth edition | 100% | 0.56691173% |
| Rotations, subdivisions and geometric tests | 65.46754742% | 0.37114321% |
| Include the two-triangle search, counting overlaps once | 64.47515213% | 0.36551720% |
| Coordinate cuts | 61.59215625% | 0.34917316% |
| Second two-apex pass | 54.25013022% | 0.30755035% |
| Additional half-box tests with tilted views | 51.94822412% | 0.29450058% |

The first search refined the 4,843,672 original boxes and left 24,117,774 smaller ones. It used distinct endpoint angles on 7,243,370 successful leaves. Those leaves alone covered 12.8032% of the input tuples. The other gains came from constant directions and geometric exclusions.

The second search tested the same original boxes. It covered 796,576 whole boxes, including 104,695 with a tilted host view. Of the original input tuples, 3.02535% passed this search and 2.03295% belonged to the intersection of the two searches’ covered sets. Counting only newly covered tuples removed another 927,319 smaller boxes. The next pass made 70,140,300 coordinate cuts, checking each discarded strip against the order or geometric conditions.

After those cuts 23,190,455 open boxes remained, containing about $6.80\cdot10^{93}$ tuples. This stage eliminated 38.4078% of the v8 input tuples. A final pass chose from 56 pairs of views and divided the two host apex abscissa intervals into quarters. It covered 2,566,782 of those parent boxes completely and another 6,089,493 in part. Each view stayed fixed within its parent. The translation could adapt inside the subboxes.

The second two-apex pass removed 11.9204% of the tuples still open at its start. A further search cleared 29,716,816 half-boxes, including 5,174,655 using an inclined view of the moving body. That removed another 4.2431% of the then-open tuples. Each such split leaves the opposite half on the list. **65,286,713 smaller boxes remain**, with about $5.73\cdot10^{93}$ raw tuples. The count of boxes grew because of subdivision. The figures are from separate integer replay. Lean proves the geometric rules and selected regions. It has not checked the aggregate search trees. Some separately proved regions overlap the listed open boxes, so this is a conservative count.

## An angle that changes with the shape

Look along the diameter of the moving solid. Its projection lies in the $YZ$ plane. Suppose a triangle in the host shadow has vertices $(0,0),(1,0),(a,h)$, with $h>0$. Write $(X_i,Y_i)$ for the moving vertices after a rotation in the plane, allowing a reflection. The [translation formula](Lean/EndView.lean) gives containment in this triangle at scale $r$ precisely when

$$
 r\bigl(h(X_j-X_i)+aY_i+(1-a)Y_j-Y_k\bigr)\le h
$$

for every triple $i,j,k$. Each index can pick a different extremal vertex. The translation can depend on the shape.

**Interpolating the rotation.** Let $w$ run from zero to one across a single coordinate interval. The search varies one of $a,b,u,c,v$ and holds the choice of reflection fixed. Choose integers $P_0,Q_0,d$ with $P_0^2+Q_0^2=d^2$ and $d>0$. For $M=10000$ and two integer parameters $t_0,t_1$, set

$$
 T=(1-w)t_0+wt_1,\qquad
 (P,Q)=\frac{1}{Md}(MP_0-TQ_0,MQ_0+TP_0).
$$

Use $X=Py+Qz$ and $Y=\pm(Pz-Qy)$ on each transverse point $(y,z)$. The pair $(P,Q)$ describes a rotation with an extra factor. Its [squared norm](Lean/Rotor.lean) is $1+(T/M)^2$. Dividing $P$ and $Q$ by this length preserves each upper bound with positive right side $h$ and gives a genuine orthogonal projection. The sight line in this test stays along the diameter. The angle changes between shapes and stays fixed during each passage.

**Why endpoints alone can fail.** Each side expression before normalization is at most quadratic in $w$. For a fixed triple, let $F_{ij}$ be the left side using endpoint direction $i$ on endpoint shape $j$. The [interpolation identity](Lean/Blend.lean) gives

$$
 (1-w)^2 F_{00}+w^2 F_{11}+w(1-w)(F_{01}+F_{10}).
$$

It suffices to check $F_{00},F_{11}\le h$ and $F_{01}+F_{10}\le2h$. The [mixed test](Lean/Slices.lean) uses the same choices for the other coordinates in both terms before maximizing their sum. For the corner checks the height of the opening and the height used in the moving shadow can vary independently. The remaining expressions are affine in each coordinate separately and attain their extremes at corners. The [moving-angle theorem](Lean/MovingSpin.lean) proves that a successful block check works for every grid tuple inside and transfers the result to the associated normalized shapes.

### A box where the angle has to change

The test is strictly more powerful than a single common spin in this triangular opening. In box 965511 of the previous search, let $v$ run from $-0.027966216464$ to zero and let $w$ be its fractional position in that interval. Start with the vector $(2499,100)$, add $-0.04w$ times its perpendicular $(-100,2499)$ and normalize. The [integer certificate](Lean/SpinExample.lean) covers the whole block, about $1.28\cdot10^{87}$ grid tuples. A [perturbation estimate](Lean/SpinExampleCube.lean) gives $\nu\ge1.007223839$ on the entire closed real box.

Fixing the other seven coordinates at suitable values gives two [full-dimensional five-vertex examples](Lean/SpinExampleReal.lean) at opposite ends of the interval. No single unit spin works on both at scale $1.007$ or above, even if each shape may choose its own reflection and translation. The proof covers the circle with 28 angular sectors across the four possible pairs of reflections. This conclusion is specific to the end-on moving view and the chosen host triangle. It places no upper bound on the best passage with arbitrary views.

## Two triangles sharing the diameter

A second triangle can admit a shadow that crosses the diameter line. In the host view use the horizontal unit segment as a common base. Tilt the view about that segment if needed. Choose an upper apex and, for a two-sided opening, a lower one. Their guaranteed heights $H_1>0$ and $H_2<0$ are the heights nearest zero allowed by the box. The shortened apices still belong to the host shadow by convexity.

For an apex with horizontal coordinate $x_i$, write

$$
 L_i=x_i/H_i,\qquad U_i=(1-x_i)/H_i.
$$

Let $(X_k,Y_k)$ now denote the enlarged moving points, and fix a vertical shift $w$. The [horizontal translation criterion](Lean/DiamondShift.lean) asks that every lower bound on the horizontal shift be at most every upper bound. For each ordered pair of apices this requires

$$
 (L_i+U_j)w + \max_k(L_iY_k-X_k)+\max_l(U_jY_l+X_l)\le1.
$$

At the four endpoint pairs of apex coordinates, replace the two maxima by [bounds over the moving box](Lean/DiamondBounds.lean). The resulting linear inequalities must admit one common vertical shift. The [rational test](Lean/DiamondCheck.lean) checks their interval intersection. For each fixed pair of moving points the inequality is affine in the apex coordinates, so it extends to every intermediate position. The horizontal shift can be chosen separately there. [Lean verifies](Lean/DiamondView.lean) the resulting containment throughout the real box. An upper-only variant requires every vertically shifted moving point to lie above or on the base. Lean also verifies [three actual box certificates](Lean/DiamondExamples.lean), including a tilted view.

## A region where the moving view must tilt

A shape from the eighth edition’s open box number 1,958,800, counting from zero, has the following coordinates in the order $(a,h,p,b,u,t,c,v)$.

$$
 (0.5,0.45,0.5,-0.225,0.38,0.5,-0.225,-0.38).
$$

Allow each of the eight coordinates to vary independently by up to $0.00028$. Throughout this closed cube, [Lean rules out](Lean/AxisTrap.lean) every fit at scale at least $1.0072$ whose moving view has unit normal $\omega$ with $|\omega_x|\ge0.995$. This includes every end-on orientation, regardless of the rotation in the plane, the translation or the choice of host view. Yet an [oblique projection](Lean/AxisEscape.lean) gives $\nu\ge1.015$ throughout the cube, with strict passage at $1.0149$.

**Why tilting is necessary.** Use twice the area of a triangle. At the center, the last three points form a triangle perpendicular to the first coordinate axis with doubled area $0.513$. No vertex triangle has larger area. In any projection the largest triangle inside the host shadow can be chosen with all three corners at projected vertices, by [affinity in each argument](Lean/ShadowArea.lean).

The coordinate tolerance moves each vertex by at most $0.0005$ in Euclidean distance. The [area estimate](Lean/AreaChange.lean) bounds the doubled area of every host triangle by $0.515001$. For $|\omega_x|\ge0.995$, the last three moving points have projected doubled area at least $0.508434$ before enlargement. The contradiction follows from

$$
 (1.0072)^2\cdot0.508434>0.515001.
$$

The center was still listed in the search after the second two-apex pass, as open box 16,845,662 counting from zero. A separately proved region can overlap the unresolved ledger.

This example also explains why the new angle rules and two-apex test cannot cover the entire search region on their own. Both look along the diameter of the moving solid.

## Can the orientations be frozen?

The eighth edition found 49 examples on which a restricted triangular opening failed for every in-plane angle. We returned to these same examples and compared three projection rules on real eight-dimensional cubes. The first kept both views and the translation fixed. The second allowed the translation to depend affinely on all eight shape coordinates. The third also varied the two view orientations by normalizing quaternions whose components depend affinely on the coordinates.

The replay checked 147 cube certificates, three per input. The third rule certified a larger half-width than the second on 38 of the 49 inputs. On input 16010 the three certified half-widths in units of $10^{-12}$ were 41,845, 50,794 and 123,594. These figures compare the witnesses found by the search. Better witnesses may exist.

For **20 of the 49 examples**, freezing the two orientations at their values at the center fails at a particular corner of the cube covered by the third rule. No translation works at that corner for those orientations. To prove this, the checker combines three necessary edge inequalities with nonnegative weights. The translation terms cancel, giving a contradiction of the form $0\ge c$ with $c>0$. This excludes the specified pair of fixed orientations only.

**Checking all 49 moving-camera cubes.** On a unit parameter cube the [integer calculation](Lean/Jet9.lean) represents each quantity by a constant, eight linear coefficients and a bound on the remaining error. Multiplication retains the constant and linear parts exactly and bounds all higher products by the triangle inequality. The [quaternion rows](Lean/CamFrame.lean) give genuinely orthonormal views after division by their squared norms. The checker verifies that the denominators stay positive. A [signed area test](Lean/CamSign.lean) then proves [containment](Lean/CamCheck.lean). Each cube is checked over the reals, including the boundary, by the [real box theorem](Lean/CamRegion.lean).

Lean checks [all 49 moving-camera regions](Lean/CamTable.lean) and [all 20 negative controls](Lean/Frozen9Table.lean). At each designated corner the specified frozen pair fails at **every scale at least $1.00722369$**. The [separation argument](Lean/Frozen9.lean) rules out all translations. The moving-camera certificate still gives strict passage there at $s+13000/10^{12}$. The [example with index 16009](Lean/TiltSample.lean) is among these cases. An independent integer replay covers all 147 cube tests, including the two baselines. These are separate experiments and their counts are not added to the grid totals.

The [combined verifier](Lean/MovingCover.lean) also accepts individual moving-angle, two-apex, fixed-angle and quaternion rules in a subdivision. A failed test retains the whole input box. An empty remaining list would imply the global result. No such empty list was obtained.

## A neighborhood at every positive height

Place the poles at $(0,0,0)$ and $(1,0,0)$. Let $C(\tau)$ have a centered equilateral triangle of radius $1/(\sqrt2\,\tau)$ in the plane $x=1/2$, with $\tau>0$. Here the unit of length is the distance between the poles, even when some other edge is longer.

**The [uniform neighborhood theorem](Lean/Cone9.lean) holds for all $\tau>0$.** Each of the five vertices can move independently by at most $1.7\cdot10^{-8}$ in Euclidean distance. If the perturbed hull is full-dimensional, its passage number is at least $s$, and equality implies similarity to $B$. The allowed perturbations need not preserve the equatorial symmetry or the centering of the poles.

### Transferring a strict margin

The unperturbed hull contains a [ball about the midpoint](Lean/Cone9Ball.lean) of radius

$$
 b(\tau)=\frac{1}{2\sqrt{1+2\tau^2}}.
$$

Moving each vertex by less than $g b(\tau)$, for $0<g<1$, places the perturbed hull between dilations by $1-g$ and $1+g$ about the midpoint. A passage witness at scale $\lambda$ for the center gives a [lower bound for all such perturbations](Lean/Cone9Projection.lean) whenever

$$
 \lambda(1-g)>1.007223825343(1+g).
$$

Here $1.007223825343>s$. Away from the candidate height, the [height table](Lean/Cone9Table.lean) joins 96 intervals covering $[0,1.58023]$ and $[1.58085,10]$. It interpolates two quaternions and a translation on each piece. After clearing positive denominators, Lean checks coefficient signs of degree-ten polynomials. A separate integer replay checks 15,840 coefficients. Raising either of two selected scale numerators by one at denominator $10^{12}$ breaks that particular coefficient test with the projection data held fixed.

The [height-dependent theorem](Lean/Cone9Profile.lean) gives larger tolerances on many intervals. For example, one can take $g=0.0125$ on $2.2<\tau\le4$. The ball radius tends to zero as $\tau$ increases. For $\tau\ge200$, a [separate estimate for long thin shapes](Lean/Cone9Tail.lean) supplies the absolute tolerance needed for the uniform result.

### The central interval

The candidate parameter is $\theta\approx1.58054146790664$. At the candidate itself we seek a non-strict bound on the supremum. The [moving reference height](Lean/Cone9Pivot.lean) lets the six pole-to-equator distances be compared with a nearby centered shape before recovering the remaining height coordinate.

The [central estimates](Lean/Cone9Center.lean) allow displacements of $0.000021$ per vertex when $|\tau-\theta|\le0.00043$. With the poles fixed, multiply the candidate equatorial radius by $1+\delta$. For $|\delta|\le0.000309$, all eight free coordinates can then vary independently by up to $0.000012$. The corresponding earlier [coordinate bound](Lean/RadialTube.lean) was $0.00000167$ for $|\delta|\le0.0002$.

## Earlier checks and the remaining question

Lean verifies a [2,048-cut partition](Lean/SearchRun.lean) by [joining smaller proofs](Lean/Piece.lean). Its [counting argument](Lean/HoleMass.lean) bounds the number of retained tuples by 1.71% of the initial coordinate box. The [geometric pruning rules](Lean/CoverRun.lean), [end-on tests](Lean/Prune8.lean) and [fixed rotations](Lean/Spin8.lean) also underlie the larger integer searches. The [prior global implication](Lean/GlobalAttempt.lean) still has a hypothesis about the [remaining cells](Lean/Partition.lean).

The earlier [nine-distance test](Lean/NineMetric.lean) omits the pole distance. After [rescaling](Lean/RadialBoxOptimum.lean), the [geometric bound](Lean/RadialBoxMetric.lean) allows squared-length errors up to $0.00200077$. A [rational block test](Lean/RadialBox.lean) accounts for rounding. Lean checks the [6,114 earlier stress entries](Lean/RadialBoxSamples.lean), their [scale data](Lean/RadialBoxBench.lean) and [continuous neighborhoods](Lean/RadialBoxUnion.lean), including [larger boxes](Lean/RadialBoxExamples.lean) at the [two weakest distinct inputs](Lean/Retained.lean).

A [width estimate](Lean/Sector8.lean) and a [highest-point argument](Lean/Broad8.lean) give lower bounds on entire regions. The [corner method](Lean/CornerHull.lean) reduces a box to eight host shadows. An [exact translation formula](Lean/TriangleSupport.lean) and its [interval test](Lean/TriangleQ.lean) treat triangular openings. A [fourteen-piece cover](Lean/VerifiedBoxes70.lean) gives [strict passage with a rounding margin](Lean/VerifiedBoxes.lean) throughout one real cube of side $0.14$.

The earlier angular search found triangular fits for 16,019 of 16,068 test shapes. Lean checked [alternate projections on the remaining 49](Lean/EdgeCases.lean). The 7,599 projection records in a separate integer archive cover regions that can overlap. No sample frequency or sum of these regional counts establishes a global comparison.

## The earlier uniform estimate

The previous guarantee was a strict passage at $1+10^{-43}$. The [earlier theorem](Lean/UniformBound.lean) also gives a strictly larger passage number, even with a redundant point. The [end-on projection](Lean/Transverse.lean) and [interior balls](Lean/DeepBall.lean) control thin configurations. Depending on an affine dependence among the five points, the proof uses a segment crossing a triangle or an [exact flattening](Lean/Padding5.lean) followed by transfer back to the original hull.

The [attainment theorem](Lean/GlobalFive.lean) gives a minimizer with five extreme vertices. A minimizing sequence can be kept away from collapse to a segment or a plane. If the limit has only four extreme vertices, the [tetrahedron theorem](https://devsingh05.github.io/math/results/tetrahedron-nieuwland/) gives the regular value as a lower bound. A [small cap](Lean/CapFamily.lean) realizes that same value with a genuine fifth vertex. Every [square-base pyramid](Lean/SlantAll.lean) has passage number at least $1.00723$.

## Earlier grid checks

The [denominator-five proof](Lean/MeshCover.lean) gives strict passage at $1.2$ on a reduced grid contained in 840 nodes. The [perturbation estimate](Lean/MeshRadius.lean) gives strict passage at $1.0073$ within coordinate half-width $1/900$ of each node. An [earlier obstruction](Lean/Resolution.lean) concerned the extra margin in a sufficient test. The [adaptive criterion](Lean/Adaptive.lean) reduced that margin [locally](Lean/LocalMargin.lean). Both [trial examples](Lean/OldTrials.lean) pass the seventh edition’s local test.

The [original rational grid checker](Lean/RatGrid.lean) pairs a [scale comparison](Lean/ScaleCheck.lean) with a [geometric filter](Lean/RatScreen.lean). Each surviving tuple requires a [local comparison](Lean/RatLocal.lean) or a [rational projection](Lean/RatCheck.lean). The [block checker](Lean/BlockTree.lean) can group tuples together. The present search adds further ways of proving the required geometric conclusion on selected regions.

## Reproducing the checks

Download the [proof bundle](https://devsingh05.github.io/math/five-vertex-nieuwland/v12/Proof.zip) and follow the instructions in `Lean/README.md`. The [build entry point](Lean/Passage12.lean) brings together 923 project modules. The [verification record](Verification.txt), [axiom audit](Audit/Lean.txt) and [kernel replay](Audit/Replay.txt) document the formal checks. The Lean project is self-contained apart from its pinned dependencies. To replay the large searches, unpack the [version 10 bundle](https://devsingh05.github.io/math/five-vertex-nieuwland/v10/Proof.zip) and the [version 11 bundle](https://devsingh05.github.io/math/five-vertex-nieuwland/v11/Proof.zip) separately. Place their Audit subfolders global8 through global11 beside global12 as described in the new replay guide. No journal peer review is recorded.

The proof uses Bence Hervay’s definitions and exact contact data, and the qualitative passage theorem of [Tom Murphy VII and the Noperts contributors](https://github.com/tom7/noperts/blob/df575cc1ba80616d9adc09bfce7f7c2aaedfc0c6/proof/Minimality/FewVertices.lean). The archive gives the full source credits and license texts. [Related work](Prior-work.md) · [Checksums](SHA256SUMS)
