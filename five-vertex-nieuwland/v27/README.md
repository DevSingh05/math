# The five-vertex minimum is attained

How much can a convex solid grow and still slide through a straight tunnel in the original? The two copies can start in different orientations. The moving copy keeps its orientation during the slide. The supremum of scales with positive clearance is the Nieuwland number $\nu(K)$.

**Some solid with five extreme vertices attains the minimum $m$.** The [uniform theorem](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Boost.lean) gives strict passage at $1+10^{-24}$ for every full-dimensional hull of five points. Together with the earlier example at the tetrahedron value, this gives

$$
1+10^{-24}<m\le 2\sqrt3-\sqrt6.
$$

The [version 13](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-cb26a6db3e2d) guarantee for all shapes is unchanged. [Bence Hervay](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) evaluated the proposed minimizer, a triangular bipyramid, at $s\approx1.00722382534237$. **The comparison with every five-vertex solid remains open.**

[Illustrated summary (PDF)](https://devsingh05.github.io/math/five-vertex-nieuwland/v27/Global-five.pdf) · [Proof bundle (ZIP)](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Proof.zip) · [Current Lean results](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage27.lean)

**Version 27.** A new prism test lets the equator and the direction of the pole segment vary across a grid cell. It uses three tetrahedra for the crossing and height parameters. The key is to choose an opening whose shape stays fixed on each piece. [An exact counterexample](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Need27.lean) shows why the same argument can fail for the full projected host.

Together the two searches cover **1,676,565 additional representative cells**. Of the 108,723,738 carried over from [version 26](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-24bd849cbe7b), **107,047,173 remain pending**. The unrestricted minimum conjecture is still open.

## Three tetrahedra for a changing equator

Put the equator at $A=(0,0,0)$, $B=(1,0,0)$ and $C=(a,h,0)$. Write $D=(d,e,T)$ for the pole displacement. The crossing $J$ lies in the equatorial triangle and the two poles are
$$
J-rD,\qquad J+(1-r)D,\qquad 0\le r\le1.
$$

First fix $a,h,d,e,T$. The [prism of possible crossings and splits](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Map27.lean) is the product of the triangle with a unit interval. Write $A^+$ for crossing at A with $r=0$, and $A^-$ for the same crossing with $r=1$, and similarly for B and C. Use the following subdivision.

| Piece | Four corners |
| --- | --- |
| 1 | $A^+,B^+,C^+,C^-$ |
| 2 | $A^+,B^+,B^-,C^-$ |
| 3 | $A^+,A^-,B^-,C^-$ |

Choose one moving view and one convex opening per piece. The opening can be the projected equator. More generally, shrink the projected equator and add a segment parallel to the projected pole displacement, with a common total pole weight. The crossing-dependent offset then enters the translation.

For each of the four corners find a translation putting all five images into the chosen opening. Take the barycentric coordinates of a shape inside the piece. Each translated image is an affine combination of its four endpoint images if the translation is interpolated with those same coefficients. Convexity gives [a fit throughout the tetrahedron](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Prism27.lean).

We now allow all five active coordinates to vary. With frames fixed on each piece, the [corrected active-corner bound](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Box23.lean) uses 32 corners for each of the four prism corners. The correction matters because the projected support costs can have quadratic terms. [The rational test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Lens27.lean) checks the specialized equatorial opening. Lean verifies [one full parent](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Record27.lean) with signed indices $(29,116,5,7,5)$ at scale $697/692$ using three different moving projections. In units of $1/512$ its five intervals are
$$
[58,60],\ [232,234],\ [160,192],\ [224,256],\ [80,96].
$$

## A failure at the center

If the opening itself changes shape with the crossing, successful corner tests are insufficient. In the prism of version 26, take a vertical pole segment of length $h=0.866$ and write the crossing as $(x,hy)$. Consider the tetrahedron of triples $(x,y,r)$ given by

$$
(13/32,95/512,1/32),\quad (13/32,97/512,1/32),
$$
$$
(1/8,3/16,47/512),\quad (1/8,3/16,49/512).
$$

All four corners pass at $1.008$ with identical projection frames and the same translation. At their barycenter the [best scale in those frames](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Need27Sharp.lean) is exactly
$$
\frac{99157000}{99647157}<1,
$$
even after optimizing translation. The [failed mixed term](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Need27.lean) is negative. This explains the mixed area checks in the earlier full-polygon proof. Other views can still work.

## A common tolerance for all positive heights

Take the poles $(x,y,-u)$ and $(p,q,v)$, and choose a longest equatorial edge as the unit base. Both $u$ and $v$ may be arbitrary positive numbers. Allow each of $(a,h,x,y,p,q)$ to vary independently by at most $0.00001$ from
$$
(0.5,0.8660254,0.5,0.288675135,0.5,0.288675135),
$$
subject to $a^2+h^2\le1$ and $(1-a)^2+h^2\le1$. [The all-heights theorem](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Center27.lean) gives the candidate lower bound here. Equality requires similarity to the proposed shape.

The earlier all-heights tolerance at the equatorial apex was $1.5\times10^{-9}$ around the exact equilateral coordinates. The new tolerance is over 6,600 times as large, with the altitude reference rounded to $0.8660254$. The lateral allowance on the poles is unchanged. In the difficult part of the height range, [14 strips](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Center27Board.lean) use [a choice based on three scores](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Center27Gate.lean). Their sum is a positive multiple of the ordered height difference. At least one score is nonnegative, selecting a certified placement.

## The grid count

| External integer replay | Additional cells | Pending |
| --- | ---: | ---: |
| More rational host directions | 1,662,971 | 107,060,767 |
| Three-piece prisms | 13,594 | 107,047,173 |

The directional pass uses [an integer rounding bound](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Dir27Price.lean) to handle larger denominators. The prism records required 5,220,096 corner checks. The two passes had zero overlap. Within the saved prism placements, 465 use one moving view, 7,763 use two and 5,366 use three. These counts describe the chosen certificates.

The [combined result](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage27.lean) has no grid total as a premise. It still needs suitable views for every shape in the remaining region. The unconditional lower bound for all five-vertex solids is unchanged.

## Results from version 26

**Version 26.** Can the two viewing directions stay fixed as the poles move? For one whole family, the best scale a single pair of frames can guarantee is **exactly 1**, even if the translation changes with the shape. Choosing the frames to suit the shape guarantees **at least 1.008**. This exceeds [Hervay’s proposed five-vertex minimum](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices).

The external grid searches cover **20,847,726 additional representatives**. They leave **108,723,738** of the 129,571,464 inputs from [version 25](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-74c9836d730b) pending. The global comparison remains open.

## An entire family with arbitrary crossings

Take the triangle with vertices $A=(0,0,0)$, $B=(1,0,0)$ and $C=(1/2,h,0)$, where $h=433/500$. Pick any point $(x,y)$ in the triangle and any $0\le w\le h$. Put the poles at

$$
U=(x,y,-w),\qquad V=(x,y,h-w).
$$

The pole segment is vertical with length $h$. The three parameters $(x,y,w)$ fill a triangular prism. The [placement theorem](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Prism26.lean) gives a fit at $1.008$ on the entire closed prism. For interior crossings and positive pole heights, the hull has five extreme points. The theorem gives a lower bound on the Nieuwland number. Boundary contact is allowed at the certified scale, so any smaller positive scale admits clearance.

### Why a single pair of frames fails

Choose the crossing $J_0=(1/2,h/2)$ with equal pole heights. For three more shapes choose the crossing $(1-\varepsilon)E+\varepsilon J_0$, once for each equatorial vertex $E$, with lower height $\varepsilon h$. All four shapes have the same equator and pole displacement.

For a common pair of frames choose a unit direction in the projection plane that annihilates the host base edge. Let $a,b$ be the absolute horizontal and vertical components of its pullback in the host, and $u,v$ the horizontal length and absolute vertical component in the moving copy. Both pairs are nonnegative and have squared sum one.

At a common scale $s$ the [width inequalities](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Need26Compare.lean) imply
$$
s\max(u,v)\le\max(a,b),\qquad s(1-\varepsilon)(u+v)\le a+b.
$$
Along the nonnegative quarter of a unit circle, the maximum of the coordinates and their sum cannot both strictly decrease. Thus $s(1-\varepsilon)\le1$. Letting $\varepsilon$ tend to zero gives the [upper bound of one](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Family26.lean). Equal views give the matching fit at one.

At $\varepsilon=1/256$ all four shapes are [in a single representative cell](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Need26Cell.lean) with indices $(127,221,0,128,27)$ in the stored convention. The [common scale](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Need26.lean) is at most $256/255$. At scale $1.0072$ or higher, at least one entry of the two frames must [change by more than $1/5000$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Need26Motion.lean) between the central shape and an outer one. This test allows a different translation at each shape.

### Rotating both views along a path

Join the central shape to each outer one by moving the vertices linearly. [Six explicit plans](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Arms26.lean) give a fit at **1.014** for every real parameter along all three paths. Each path uses one plan on either side of the midpoint. A plan may change at that midpoint.

Let $z$ run from zero to one. Use $k=0$ on the first half and $k=256$ on the second. Write
$$
t=\frac{512z-k}{k+257-512z}.
$$
The two quaternions have independent integer coefficients and are linear in $t$. After the positive denominators are cleared, each [signed area test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Motion26.lean) is a polynomial of degree at most eight. [Integer convolution](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Series26.lean) checks the coefficients and proves positivity throughout the relevant parameter interval. Checking only the ends of an interval would not establish this.

## Filling the prism between the paths

The [initial subdivision](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Prism26Domain.lean) uses three tetrahedra. Repeated edge bisection gives **9,028 tetrahedra** using 1,223 distinct pairs of frames. Each tetrahedron fixes both frames and assigns a common translation to each corner. Interpolate these four translations with the same barycentric weights that locate the shape.

For one moving point and an oriented pair of host points, let $U_i,V_i$ be the vectors from the translated moving image to those two host images at corner $i$. For every pair of corners, including equal corners, check
$$
\det(U_i,V_j)+\det(U_j,V_i)>0.
$$
The [quadratic identity](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Mixed26.lean) then gives a positive determinant throughout the tetrahedron. The [planar sign argument](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Prism26Lift.lean) puts the moving point inside the projected host. [Exact integer midpoints](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Prism26Sound.lean) ensure that the two children cover their parent. The three root proofs and all 259 data modules are in the proof ZIP.

This argument also covers nearby shapes. Every reference hull contains three fifths of its equator plus two fifths of the pole segment, in the sense of a Minkowski sum. The resulting smaller prism contains a [ball of radius $433/2500$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Prism26Ball.lean). The strict comparison with the candidate persists when each labeled point moves by Euclidean distance at most **0.00006668**.

### An eight-coordinate consequence

Take the equator $(0,0,0),(1,0,0),(a,H,0)$ and pole displacement $(d,e,T)$, directed from the lower to the upper pole. Allow the crossing anywhere in the closed triangle and any division into two positive heights. The [comparison holds strictly](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tube26.lean) under the following simultaneous conditions.

$$
|a-1/2|,\ |H-0.866|\le0.000028,\quad
|d|,\ |e|\le0.000010,\qquad |T-0.866|\le0.000038.
$$

This includes a genuinely equilateral triangle with $H=T=\sqrt3/2$. For that slice too, one fixed pair has best uniform scale one while adaptive views beat the proposed minimum on every interior crossing and positive split.

## Independent heights near the proposed shape

The [all-heights theorem](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Center26.lean) allows a different kind of freedom. Normalize a longest equatorial edge to one. Let the opposite vertex $(a,H)$ differ from $(1/2,\sqrt3/2)$ by at most $1.5\times10^{-9}$ in each coordinate. Each pole foot may move independently by up to $10^{-5}$ per coordinate from $(0.5,0.288675135)$. Both positive heights are arbitrary, with no bound on their ratio.

The candidate lower bound holds throughout this family, and equality forces similarity to the candidate. If the taller pole reaches $0.645275$, [the larger window](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Center26Unbounded.lean) allows $|a-0.5|\le10^{-5}$ and $H\ge0.8660254-10^{-5}$, still with a longest base of length one.

An external stress test froze the two orientations of 58 adaptive certificates at their central values. In 45 cases the resulting pair failed at a corner even with a fresh translation. This tests the particular frozen choices. The four-shape argument above rules out every common choice.

## The remaining grid

Each representative fixes closed intervals for the two coordinates of the equatorial apex and the three components of the pole displacement. The searches allow the host direction to depend on the height split. After folding, the horizontal and vertical components of the translation vary independently on a rectangle. The [side inequalities](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Dir26Grid.lean) are affine in each coordinate separately. Thus the four corners suffice for a rectangle. [The placement proof](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Bands26.lean) requires every interval and both relative signs.

| Intervals per folded axis | Newly covered | Pending |
| --- | ---: | ---: |
| 12 | 17,960,082 | 111,611,382 |
| 15 | 2,887,644 | 108,723,738 |

Among the accepted parents, 1,053,407 require a direction change if the choice is confined to the saved placements. The [cell with signed indices $(86,177,58,-20,143)$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Dir26Record.lean) illustrates the distinction. [Two of its proposed triangles](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Dir26Rigid.lean) force incompatible directions. With different triangles, [the same cell](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Dir26Archive.lean) can be handled by one horizontal row $(24/25,7/25)$ throughout.

The two integer replays are external computations. The outstanding cells correspond to about $0.039553465467\%$ of the raw chart after reflection, including inadmissible parameters. This percentage is not a measure of proof completion. The prism, the paths and the all-heights result do not reduce that count further.

We also tried four different crossings in each of 1,024 distinct pending representatives, including oblique pole segments. All 4,096 test shapes have strict rational fits at $1.00722384$. These point tests add no complete cells.

The [remaining comparison](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage26.lean) still requires suitable frames for every shape outside the proved regions. The overall five-vertex conjecture is open.

## Results from version 25

**Version 25.** The large weight spread seen in the [previous experiments](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-c207db84f2d1) survives perturbations. We now have a [proof in Lean](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/BufferedExtreme.lean) on an entire box of five points. The same two views permit scale **1.00722384** throughout the box, yet **every translation** in those views fails at that scale if the total pole weights must lie in an interval of length **0.95**.

## A box with fifteen free coordinates

Start at [sample 3938](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/BufferedRecord.lean), numbering from zero. Its vertices are the following integer triples divided by $10^{12}$.

| Point | First | Second | Third |
| --- | ---: | ---: | ---: |
| A | 0 | 0 | 0 |
| B | 1000000000000 | 0 | 0 |
| C | 499895792292 | 865855412910 | 0 |
| U | 500113000355 | 288788135355 | 645140349645 |
| V | 499886999645 | 288788135355 | −645366350355 |

After division, vary each of the 15 entries independently by at most $3/100000$ in either direction. The first two points are free to move too. [Four points stay affinely independent](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/BufferedSolid.lean), and the coordinate functionals $-x,x,y,z,-z$ expose the five vertices respectively.

For any moving vertex, take a convex combination of projected host vertices representing its translated image. Add its two coefficients on $U,V$ to get its total pole weight. The spread is the largest of the five totals minus the smallest. **Every representation of every fit in this pair of views needs a spread greater than $19/20$.** This does not constrain other pairs of views.

## Certifying the fit and the obstruction together

The positive proof places a square of radius $0.00011$ around each translated moving image at the center of the box. Every corner belongs to the host shadow. A vertex moves by at most $\sqrt3\,(0.00003)<0.000052$ in Euclidean distance. At the chosen scale $s$, the combined error from moving both copies is at most $(1+s)0.000052<0.00011$. The same translation therefore works throughout.

For the negative proof fix a direction $n$. At the center let $A,H,M$ be the largest scalar products with $n$ over the projected equatorial vertices, the two projected poles and the five unscaled moving images, respectively. If every total weight lies in $[L,L+b]$, any new translation $z$ must satisfy the [perturbed support inequality](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/StableWeights.lean)

$$
n\cdot z+(A-H)L+\min(0,A-H)b+sM-A
\le (1+s)e(|n_1|+|n_2|),
$$

where $e$ bounds each vertex displacement. Taking $e=0.000052$ and $b=19/20$, the [three directions](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/BufferedGap.lean) $(-95,31),(85,53),(60,-80)$ give incompatible conditions. Multipliers $9980,5740,7670$ cancel both components of the translation. The remaining inequality fails throughout $0\le L\le1/20$.

## How far the checks extend

The [general certificate](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/StableCertificate.lean) uses any finite list of directions. External integer checks establish a positive radius at each of the 4,096 sample centers, using 81,920 translated square corners and 36,864 directions. The smallest certified Euclidean radius per vertex is $0.00000002135$. The excluded spread budget is $19/20$ on 3,656 neighborhoods and $3/4$ on the other 440. These are separate calculations from the Lean proof of the specific box above.

The neighborhoods may overlap other regions. They do not change the **129,571,464** pending grid cells. The [remaining comparison](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage25.lean) allows arbitrary relabeling of the verified box and still requires suitable views for every shape left over. **The global five-vertex conjecture remains open.**

## Results from version 24

**Version 24.** Fix the two views of the solid. How much scale can we lose if all five moving points have to use the same total weight on the two host poles? **Up to half.** If the weights may instead range over an interval of length $b$, the sharp guaranteed fraction is $(1+b)/2$. This assumes a nondegenerate projected equator that meets the projected pole segment.

The [two new searches](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Bands24.lean) cover **8,682,327 additional representative cells**. Of the 138,253,791 carried over from [version 23](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-2fb1294f1842), **129,571,464 remain pending**. The bound for all solids is unchanged.

## Why the weight range matters

Write $E$ for the projected equatorial triangle and $S$ for the segment joining the projected poles. Every point of the projected solid can be written as

$$
(1-l)e+lp,\qquad e\in E,\quad p\in S,\quad 0\le l\le1.
$$

The total pole weight is $l$. The split between the two poles determines $p$. Each moving vertex may have its own $l_i$ and $p_i$, but the translation must be the same for all five. The **spread** is the largest $l_i$ minus the smallest. A budget of zero forces a common total. A budget of one permits the complete host polygon.

Suppose a copy fits at scale $s$ with boundary contact allowed. Choose $R\in E\cap S$ and set $c=(1+b)/2$. Shrink the entire placement toward $R$ by the factor $c$. For each point with mass $l$, allocate a fraction $1-l$ of the added contribution from $R$ to the poles and the remaining fraction to the equator. The new mass is

$$
cl+(1-c)(1-l)=1-c+bl.
$$

All five masses now lie in $[1-c,c]$. The result is a single placement at scale $cs$. [The construction](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Retain24.lean) works simultaneously at all five vertices. [The sharpness theorem](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sharp24.lean) says that no larger fraction works uniformly, even if the original scale is greater than one.

In a family with equatorial altitude $0<t\le1/8$, the [exact optimum with the specified frames](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Swap24Bound.lean) is $2/(1+t)$. Projected widths force the restricted scale to be at most $1+b+2t$. Letting $t$ decrease to zero gives the matching upper limit on the guaranteed fraction.

Here the pole segment meets an equatorial edge. [A second family](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/In24.lean) moves the crossing strictly inside the triangle, to barycentric coordinates $(1/4,1/4,1/2)$. The [attained scale](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/In24Bound.lean) is $2/(1+6t)$ and the same upper estimate holds for the restricted scale. The sharp fraction survives this stronger requirement.

## A fixed range can miss a strict improvement

For every prescribed $r>1$ and every $0\le b<1$, there are a five-vertex solid and two views with the following properties.

* Their best scale with the full host is $s=r+(1-b)/5$.
* Even at the smaller scale $r$, no placement in those views can use a spread at most $b$.

The [family](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Turn24.lean) exchanges two pairs of endpoints. At scale $s$ the moving poles land at the ends of the equatorial edge and the ends of that edge land at the poles. The [extreme coordinates](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Force24.lean) force both a zero and a unit pole mass. More generally the [width estimate](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Surplus24.lean) requires $23r\le(17+6b)s$, which fails for the stated choice of $s$. Other pairs of views are free to do better.

There is a separate obstacle to simplifying the **split** between poles. Even with a common total mass, [a continuous family](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Weights24.lean) needs five distinct positions on the pole segment at every feasible scale at least one. No [fixed finite list](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Weights24Palette.lean) of absolute or normalized positions achieves every optimum in the family. For $0<t\le1$, the exact optimum in these views with the common total is

$$
\frac{3500+100t}{3360+207t}.
$$

At $t=1$ this gives a lower bound of $1200/1189$ for the whole solid. The [inner polygon](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Weights24Shape.lean) is pentagonal at the optimum.

## Eliminating all ten weights

Use an affine chart in which the equator is the unit coordinate triangle. Let $W,W+D$ be the other two images. At each moving vertex with image $Y_i$, subtract the pole contributions from its translated, scaled position to get

$$
Z_i=sY_i+z-l_iW-w_iD.
$$

Here $w_i$ is the amount on the second pole. For a common interval $[L,L+b]\subseteq[0,1]$, the [seven conditions](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Seven24.lean) are
$$
0\le w_i\le l_i,\qquad L\le l_i\le L+b,\qquad
Z_{i,1}\ge0,\quad Z_{i,2}\ge0,\quad Z_{i,1}+Z_{i,2}\le1-l_i.
$$

[Fourier–Motzkin elimination](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Eliminate24.lean) removes $w_i$ and $l_i$ independently for each vertex. Each resulting direction uses the maximum of the five moving projections in that direction. We then [eliminate the common translation and $L$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Envelope24.lean). The result is a finite list

$$
A_j s+B_j b+C_j\le0.
$$

The same list answers two questions. At fixed $b$, the [upper envelope of feasible scales](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Finite24.lean) is the minimum of the affine upper bounds from $A_j>0$ whenever the scale is bounded. At a scale feasible with the full polygon, the [least possible spread](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Range24.lean) is the maximum of zero and all $(A_js+C_j)/(-B_j)$ for $B_j<0$.

If the projected equator degenerates, the [full-polygon decision](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Planes24.lean) can use another noncollinear triple. A change of triple preserves the unrestricted fit. A spread budget below one still refers to the original choice of poles.

The [continuous box test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Box24.lean) permits both weights to vary from vertex to vertex. For each section of a mesh, hold the ten chosen coefficients fixed. The new contributions to the support inequalities are affine in each of the eight coordinates separately. Thus [the same correction](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Active24.lean) as in version 23 suffices. [Adjacent sections](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Mesh24.lean) may use different weights and frames.

## What a successful opening must contain near the candidate

Take equatorial vertices $(0,0,0),(1,0,0),(a,h,0)$ and poles $(x,y,-u),(p,q,v)$. Assume $|a-0.5|\le0.0001$ and $0.86597\le h\le0.86608$. Each coordinate of both triples $(x,y,u)$ and $(p,q,v)$ must be within $0.000113$ of the corresponding entry of $(0.5,0.288675135,0.64525335)$.

* At scale at least $1.007$, [no three projected host vertices suffice](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Center24Triple.lean), even with arbitrary views and translation. In particular, the equatorial triangle alone cannot work. The [equator-only upper bound](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Mass24Energy.lean) is strictly below $1.00693$, while [one nearby example](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Center24Witness.lean) fits at $1.006566$.
* The [host poles](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Center24.lean) must project more than $0.525$ apart. The unit vertical must project to length greater than $0.4075$.
* In every [representation by pole weights](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Mass24Lift.lean), some total is below $0.27705$. When the projected equator has width at most $0.01$ in some unit direction, [the spread exceeds $0.27955$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Mass24Width.lean). For a segment, [it exceeds $0.283$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Mass24Limit.lean).

These restrictions on successful projections can coexist with the earlier local passage proof.

## Two searches with oblique triangles

The grid calculation used a different consequence of allowing independent positions. In a side view the normalized host contains the quadrilateral with vertices $(0,0),(1,0),(X,-r),(X,1-r)$, where $X$ and $r$ range over $[0,1/2]$ after reflection. The three target points of the moving triangle may use arbitrary offsets. For a common translation of the form

$$
(a_0+kX,\ c_0-kr),
$$

the mixed terms in the four side inequalities cancel. Each inequality is affine in $X,r$. [Splitting the square on the diagonal](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Dir24Kite.lean) lets each half use its own triangle, determined by tests at three corners. Both signs of the relative orientation are necessary. [The lifting argument](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Offset24.lean) and [the four certificates together](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Bands24.lean) cover every crossing and height split.

| External search | Newly covered | Pending |
| --- | ---: | ---: |
| Oblique targets | 6,999,892 | 131,253,899 |
| Finer rational targets | 1,682,435 | 129,571,464 |

The integer checkers replayed 1,111,337,856 corrected active corners. In 8,508,034 accepted cells, all three edges of all four targets are oblique to both normalized diagonals. The [signed cell $(65,105,26,-2,40)$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Dir24Record.lean) is checked directly in Lean, with a strict gain over $697/692$ throughout the cell.

The external counts do not enter the Lean proofs. After reflection the outstanding boxes occupy about $0.047137824004\%$ of the raw chart, including inadmissible coordinates. This percentage does not measure how close the proof is to completion.

## Trying to break the claim

We tested 4,096 distinct shapes with at least one pole coordinate just outside the tolerance above. Each has a strict rational placement at $1.00722384$. In the chosen views all 4,096 host shadows are quadrilaterals and none admits a common total pole weight even at scale one. At the test scale all require a spread above $0.75$ and 3,656 require a spread above $0.95$. The views were chosen for a large fit, so these counts describe those particular frames. The tests add no grid cells.

The proof bundle contains the new search programs, checksums, rational placements, and two ways to calculate the minimum spread. [The combined theorem](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage24.lean) reduces the remaining comparison to finding suitable views on every unresolved shape. It keeps the fixed-solid upper bound explicit in the statement identifying the comparison with the original conjecture. **No universal choice of views or counterexample is known here.**

## Results from version 23

**Version 23.** The searches certify **30,101,419 additional representative cells**. They leave **138,253,791** of the 168,355,210 inputs from [version 22](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-64a16d4008ef) unresolved. The guarantee for every solid is unchanged.

The new construction uses pentagonal openings inside the projected host. The host and moving views may be chosen independently. The two polygon searches reached **2,907,291 cells** missed by both directional sweeps. In **1,838,587** of them, the certified inner opening is pentagonal throughout every section. A separate theorem gives a quantitative stability estimate in all eight shape coordinates near the proposed minimizer.

## Building a pentagonal opening

Write $E$ for the projected equatorial triangle and $W,W+D$ for the projected poles. For $0\le l\le1$, the full shadow contains

$$
 lW + (1-l)E + [0,lD].
$$

This is a triangle swept along a segment. When $0<l<1$, the triangle is nondegenerate and the segment is parallel to none of the three sides, the resulting opening has five corners. The full shadow may be larger. The parameter $l$ is the total weight given to the two poles in a convex combination. A point can use any division of that weight between the poles. [The inclusion proof](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Segment23.lean) constructs the lift in three dimensions.

Use the equator $(0,0),(1,0),(a,h)$ in coordinates on the host plane. Let $Y_i$ be the moving images at the proposed scale in these coordinates. The numbered searches use [rational frames](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Frame23.lean) in which the two ends of the unit edge coincide in the moving image. The two moving poles project apart, since their vertical separation is positive and the two remaining moving columns are independent.

For the five points, select amounts $0\le w_i\le l$ on the upper pole. Put $Z_i=Y_i-w_iD=(x_i,y_i)$. The common shift $lW$ can be absorbed in the translation. A [single translation exists for these choices](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Opening23.lean) exactly when

$$
 \max_i(-y_i)+\max_i(ay_i-hx_i)
 +\max_i(hx_i+(1-a)y_i)\le h(1-l).
$$

The three maxima can occur at three different vertices. The test keeps that distinction.

## From corners to a continuous region

Write the spatial pole displacement as $(d,e,T)$, let the crossing be $(a\beta+(1-\beta)\alpha,h\beta,0)$ and let $r$ be the fraction of the height below the equator. This gives five active coordinates $a,h,d,e,T$ and three more coordinates $\alpha,\beta,r$ in the unit interval.

For a fixed pair of frames, let $X,P$ be the scaled moving images of the first and second unit coordinate vectors after changing to host coordinates. For equal half-width $\rho$ of the two apex coordinates, [the corrected corner test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Box23.lean) adds

$$
 \rho^2(|X_2|+|P_1|)
$$

to the left side of the inequality. The correction bounds the possible quadratic error between endpoints. The other coordinates interpolate separately. The [continuous covering theorem](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Mesh23.lean) allows a different frame pair and weights on every part of a mesh. For the search frames $X=0$, so $\alpha$ drops out.

### A fully verified parent

Take the closed box in $a,h,d,e,T$ given by

$$
 \frac1{512}\bigl([70,72]\times[96,98]\times[0,32]\times[-256,-224]\times[112,128]\bigr).
$$

[One camera pair](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Example23.lean) works for the entire box and every admissible crossing and split. The [inner opening at pole fraction $1/16$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Example23Hull.lean) has exactly five exposed vertices throughout. The proof retains enough room for a further factor of $128/127$. Consequently [Lean proves](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Example23Gain.lean)

$$
 \nu\ \ge\ \frac{697}{692}\frac{128}{127}
 =\frac{22304}{21971}=1.01515634245\ldots
$$

This is a lower bound on the indicated family. This example uses the original independent pair of views and a translation varying with the shape.

## How much can sharing one weight cost?

For a prescribed pair of views, a [support calculation](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Hinge23.lean) finds the best individual offsets $w_i$ for a common fraction $l$. Orient the segment and number the three support directions so that their changes along the segment are $d,-pd,-qd$, with $d>0$, $p,q\ge0$ and $p+q=1$. Let $A_i$ be the first support value at the moving point. One minimizing choice in units of the first support is

$$
 d w_i=\max\{0,dl+A_i-\max_j A_j\}.
$$

It reduces the first maximum as far as possible, moving each point only as much as needed. The resulting cost is the maximum of [four affine functions of $l$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Mass23.lean). [Cycling and reversing the supports](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Cycle23.lean) covers all segment directions, including a separate test for the zero vector. This gives [a finite decision for any common fraction](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Optimal23.lean).

In the [pentagon example from version 22](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Pentagon22.lean), keep both viewing frames fixed. Optimize the common pole weight and translation. [The two exact optima](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Gap23.lean) are

| Opening | Maximum scale |
| --- | ---: |
| Best common pole fraction | $75300/100273\approx0.75095$ |
| Full projected host | $2067/1915\approx1.07937$ |

The optimizing pole fraction in the first row is $96044/300819$. The difference changes whether even an unscaled copy fits in those views.

[Taking the union](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Stack23.lean) over all fractions recovers the full polygon. Each moving point may therefore choose its own $l_i$. The [general inequalities](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Free23.lean) subtract $l_iW+w_iD$ from point $i$, and the third support pays the additional cost $hl_i$. [Normalization](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Normalize23.lean) chooses three noncollinear projected vertices as a coordinate triangle. [The resulting test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Full23.lean) is exact for every pair of views of a full-dimensional five-point hull.

## A second trap with two pentagons

In a [continuous family](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Pair23.lean), both projections have five exposed vertices. For $3/4\le t\le5/4$, the best scale when every moving pair may translate separately is $35/(24+8t)$. Even checking all directional widths gives this same threshold. One translation for all five points has optimum $35/(31+8t)$ in the same two frames.

At $t=1$, pairwise tests permit $35/32$ while simultaneous placement permits only $35/39$. The example refutes the shortcut of using widths alone. Different choices of views remain possible.

## Quantitative stability near the candidate

Use the [version 22 tolerance](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Center22.lean) and $h\ge0.0086$. Write the poles as $(x,y,-u)$ and $(p,q,v)$. Let $H=\sqrt3/2$ and let $U$ be the exact positive pole height of the reference solid in the unit-edge coordinates. Define

$$
 E=\max\{|a-1/2|,|h-H|\},\qquad
 L=\max\{|x-1/2|,|p-1/2|,|y-H/3|,|q-H/3|\}.
$$

The [new estimate](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Center23Metric.lean) uses all eight deviations. With $s_*$ the exact contact value, it gives

$$
 \nu \ge s_*+\min\{D,1.00722384-s_*\},
$$

$$
 D=\max\{E/1875,L/1050,|v-u|/350\}
 +\frac{\sqrt6}{50000}\max\{|u-U|,|v-U|\}.
$$

In the narrower region $|a-1/2|\le0.0006$, $0.8656854\le h\le0.8661$ and pole deviations at most $0.000113$ from the rational centers, [triangles using projected poles are too small](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Center23.lean). Using two equatorial vertices and one pole forces scale below $0.987$. Using one equatorial vertex and both poles forces scale below $0.807$. These bounds allow independent views and arbitrary translation.

## The grid and the remaining proof

| Search | Newly covered | Pending |
| --- | ---: | ---: |
| 32 intervals on each folded diagonal | 24,376,245 | 143,978,965 |
| 128 intervals on each folded diagonal | 2,817,883 | 141,161,082 |
| Polygon placements on 16 sections | 2,443,253 | 138,717,829 |
| Polygon placements on 64 sections | 464,038 | 138,253,791 |

[Integer intervals](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Intervals23.lean) make the first two searches practical. A [continuous cell example](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Record23.lean) also shows how few labels can suffice. The [altitude obstruction](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Altitude23.lean) excludes some cases that pass the earlier area condition. The two polygon passes clear 1,699,280 cells where the earlier area test obstructed a complete directional certificate.

All counts are external integer checks. The remaining cells occupy $0.050296436166\%$ of the raw chart, which includes inadmissible points. That percentage does not measure proof completion.

We sampled 4,096 more points in different pending cells. All had strict rational fits at $1.00722384$. When we held their two frames fixed and optimized over the common weight and translation, only 870 still passed at this scale. The same frames with the full polygon succeeded in all 4,096 cases. No sampled point is deducted from the grid.

The [remaining mathematical obligation](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage23.lean) is to find suitable independent views and weights for **every** remaining shape at the exact contact value. The equivalence is proved. A global construction or counterexample is still missing.

## Results from version 22

**Version 22.** The adaptive openings and refined lifting tests clear **149,225,725** of the 317,580,935 representative cells left by [version 21](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-158a4031f745). Another **168,355,210** remain pending. The uniform guarantee for all five-vertex solids is unchanged.

How much can be lost by replacing the full projected host polygon with something simpler? In one example, using all five host vertices permits a scale above $1.079$. Omitting **any one** rules out even scale one in those same orientations. For the large search we use a different family of projections, where the full shadow is a quadrilateral with two crossing diagonals. Only two limiting configurations determine whether a specified triangle can be placed throughout that family.

## A pentagon that needs every corner

Take the convex hull of

$$
 (0,0,0),\quad (1,0,0),\quad (0.5,0.8,0),\quad
 (0.5,0.1,-0.7),\quad (0.5,0.5,0.7).
$$

Project the host using the orthonormal rows $(8,12,9)/17$ and $(12,1,-12)/17$. Use $(8,-1,-4)/9$ and $(-1,8,-4)/9$ for the moving solid. With boundary contact allowed, the [largest scale for these two frames](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Pentagon22.lean) is

$$
 \frac{2067}{1915}=1.0793733681\ldots
$$

The translation $(-121/195330,319/39066)$ attains this value. Three supporting inequalities give the matching upper bound. For each possible deletion from the host, [a width comparison](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/FiveNeeded22.lean) forces the scale below one, even with a new translation. The [solid has five extreme points](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Expose22.lean). The ratio above is a lower bound on its unrestricted Nieuwland number.

### Ten smaller translation problems

For fixed views and scale, each moving vertex defines a convex set of translations that place it in the projected host. The five points fit together exactly when every triple fits. The ten tests may use different translations. This [application of Helly’s theorem](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Triple22.lean) uses the full projected polygon.

Pairs cannot replace triples. In [another pair of views](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Pair22.lean) of the same solid, every pair fits at unit scale. The largest common scale for all five points is exactly $1/2$.

## Adaptive openings from crossing diagonals

Normalize a longest equatorial edge to length one. The equator is the triangle with vertices $(0,0,0),(1,0,0),(a,h,0)$. Write $U=(d,e,T)$ for the upper pole minus the lower pole. Their joining segment meets the equator.

Project onto a horizontal row and the vertical axis. The equator becomes a segment. The two projected poles form a second segment crossing it. Use these two diagonals as coordinate directions and reverse their signs as needed. In the resulting coordinates the opening is

$$
 K(X,r)=\operatorname{conv}\{(0,0),(1,0),(X,-r),(X,1-r)\},
 \qquad 0\le X,r\le 1/2.
$$

The [folding argument](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Fold22.lean) also covers the boundaries. The [host construction](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Opening22.lean) permits shortening the horizontal diagonal to a width certified for an entire cell, while keeping the crossing on that diagonal. This coordinate change can distort lengths, so the metric comparison is carried out separately.

### Two configurations decide a whole family

Fix a triangular target with vertices $(0,0),(b,0),(c,A)$, where $0\le c\le b\le1$ and $A\ge0$. [Lean proves the following three conditions equivalent](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sharp22.lean).

1. Some translate fits in $K(X,r)$ for every point of the folded square.
2. Translates fit at $(X,r)=(1/2,1/2)$ and $(0,1/2)$.
3. The two inequalities $A+b-1\le c$ and $2(A+b-1)\le b-c$ hold.

The first endpoint gives a diamond and the second a limiting triangle. Each host may use its own translation. To see why the inequalities suffice, [place the left end of the base](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Diamond22.lean) at $((1-b)X,-(1-b)r)$. With $D=A+b-1$, the extra space needed by the third point is controlled by

$$
 DX\le(1-r)c,\qquad D(1-X)\le(1-r)(b-c).
$$

These local inequalities are useful when the global two-case test fails. We subdivide the square and change the triangle, the matching of vertices or the roles of the diagonals between pieces. The [height split](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Height22.lean) is independent of the horizontal row, so each height band can also use [its own host direction](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Band22.lean).

## Returning to Euclidean lengths

The moving projection in this construction looks down the pole line. The projected moving solid is a triangle. In each permitted region we compare its squared lengths with the squared lengths of the three chosen points in the projected host. The comparison must hold for every linear combination of the two marked edges.

A [correction at the 32 corners](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Metric22.lean) controls the full five-coordinate box. [Lifting the targets into the solid](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Panel22.lean) cannot decrease the norm of any such combination. The [three-point expansion argument](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Lift19.lean) then gives a passage strictly above $697/692$. The final host plane may change during this step.

[One complete representative cell](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Example22.lean) has intervals in $(a,h,d,e,T)$, in units of $1/512$, given by

$$
 [150,152]\times[308,310]\times[192,224]\times[256,288]\times[880,896].
$$

It admits the strict gain throughout, for every permitted crossing and split. In this certificate family every successful target for that parent needs $A+b-1>0.1$, even allowing either diagonal choice and arbitrary horizontal unit rows.

## What limits this construction

For $n$ equal intervals along each folded diagonal, [the last pair of intervals](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Cap22.lean) forces

$$
 bA\le\frac{2n+1}{4(n+1)}<\frac12.
$$

The projected area comparison therefore requires

$$
 4(697/692)^4 h^2 < d^2+e^2+T^2.
$$

[This limitation](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Limit22.lean) holds for every finite refinement in this family. Among the remaining cells, **35,565,634** lie entirely on the excluded side. They remain in the count. The area test limits this choice of certificates, while other projections and openings remain available.

## Attempts to break the argument

In [an eight-dimensional example](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Stress22.lean), both opposite seven-dimensional faces fit strictly at $1.00722384$ with the same views and translation. This includes every one of the 256 corners. At the center the best scale in those views is **exactly one**, even with free translation.

We also selected 4,096 points from different surviving cells before searching for placements. Of these, 3,072 were selected from boxes beyond the area limit. All 4,096 had strict rational fits at $1.00722384$. In 148 of the recorded placements, a width test rules out every single-vertex deletion from the host at the recorded scale. These checks concern individual solids and do not remove any cells.

## A wider region near the proposed minimizer

Let $\epsilon$ be the largest coordinate difference of either positive-height pole triple from $(0.5,0.288675135,0.64525335)$. For equatorial altitude $h\ge0.0086$, the [common tolerance](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Center22.lean) rises from $0.00005$ to $0.000113$. Writing $\delta=0.8660254-h$, the permitted tolerance is

$$
 R(h)=\max\{0.000113,\min(0.0018,\delta/4),\min(0.0128,\delta/10)\}.
$$

For $\epsilon\le R(h)$ the comparison and rigidity hold. If $E$ is the largest squared equatorial side length minus the smallest, the gain over the exact reference value is at least $\min(E/3600,0.000000014)$. In the narrower range $0.4994\le a\le0.5$, $h\ge0.8656854$, $\epsilon\le0.000113$, every fit at scale at least 1.007 has [moving pole separation greater than 0.288](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Center22Tilt.lean) before enlargement.

## Counting complete cells

| First successful test | Newly covered | Pending |
| --- | ---: | ---: |
| Refined lifting | 8,595,212 | 308,985,723 |
| Quadrilateral opening | 77,953,332 | 231,032,391 |
| Rotated host directions | 22,747,322 | 208,285,069 |
| Crossing subdivision, after overlap | 18,708,603 | 189,576,466 |
| Combined changes of view and target | 5,560,959 | 184,015,507 |
| Four intervals on each diagonal | 15,660,297 | 168,355,210 |

The rotated and subdivided searches started from the same inputs. Their overlap of 17,132,068 is counted once. The final cells occupy $0.061247268604\%$ of the raw coordinate chart, which includes inadmissible points. That share does not measure proof completion.

The [proof archive](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Proof.zip) includes the Lean sources, external integer replay programs and reproduction guides. The aggregate counts are external checks. The [remaining comparison](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Conclusion22.lean) still requires suitable views for every remaining shape. The [placement theorem](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage22.lean) isolates that hypothesis explicitly.

## Results from version 21

**Version 21.** Three searches clear **44,682,065** of the 362,263,000 representative cells carried over from [version 20](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-656472d2c441). **317,580,935 remain pending.** The uniform guarantee for all solids is unchanged.

There is a new way to check an entire family of five-vertex shapes using just **six boundary configurations**. There is also a limit to what it can prove. Near the proposed minimizer, no fixed moving view can handle this family using only the equatorial triangle as the opening. An unrestricted placement still exists there. Both statements have Lean proofs.

## Six tests for a fixed moving view

Choose the longest edge of the equator as unit length. Write $A=(0,0,0)$, $B=(1,0,0)$, $C=(a,h,0)$ and $U=(d,e,T)$ with $T>0$. Let $R$ be any point of the closed equatorial triangle. The two poles are

$$
 R-rU,\qquad R+(1-r)U,\qquad 0\le r\le1.
$$

Keep the triangle, $U$, the scale and the orthonormal moving rows $c,f$ fixed. We ask for containment inside the equatorial triangle after projection. The translation may change with the shape.

[The six endpoint theorem](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Uniform21.lean) says that this is possible for **every** $R,r$ exactly when it is possible for the three choices $R=A,B,C$ with each of $r=0,1$. A pole can coincide with a vertex in these six limiting configurations. The test concerns the triangle alone. The projected host may offer more room.

### Why the six tests are enough

The three outward linear forms on the moving solid have rows

$$
 L=-f,\qquad M=af-hc,\qquad N=(1-a)f+hc.
$$

They sum to zero. For a row $X$ put $b(X)=\max(0,X\cdot B,X\cdot C)$. Define

$$
 B_0=b(L)+b(M)+b(N),\qquad
 P_0=\max(|L\cdot U|,|M\cdot U|,|N\cdot U|).
$$

The [exact condition](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Six21.lean) at scale $s>0$ is

$$
 s(B_0+P_0)\le h.
$$

For the upper bound, adding the poles can increase the support in direction $X$ by at most $\max(-rX\cdot U,(1-r)X\cdot U)$. The three increases sum to at most $P_0$ because the three dot products sum to zero. For the converse, choose a row attaining $P_0$ and a vertex maximizing its support. Set the crossing there and choose the endpoint of the split that adds $P_0$ to that row. The other two support values cannot decrease. See the [support argument](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Support21.lean), the [translation formula](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Panel21.lean) and the [passage conclusion](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tilt21.lean).

## Where the uniform triangle test must fail

Let $D$ be the distance between the projected poles **before** enlargement. The [projected equator estimate](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Gate21.lean) gives $B_0\ge h^2$. The same norm comparison on the pole displacement gives $P_0\ge hD$. Thus a necessary condition for the six tests is

$$
 \boxed{s(h+D)\le1}.
$$

Take $0.498\le a\le0.5$, $h\ge0.864$ and both other equatorial edges of length at most one. Suppose the positive-height coordinate triples of the two poles each differ from $(0.5,0.288675135,0.64525335)$ by at most $0.00005$ in each coordinate. For a valid crossing, every successful view at $s\ge1.007$ has [pole separation $D>0.23$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Axis20.lean). This contradicts the necessary condition above.

[The obstruction and the unrestricted fit](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Barrier21.lean) hold together in this region at the proposed minimum. They distinguish two questions. The six tests ask one moving view to work for every crossing and split through the same triangle. The full comparison allows the views to depend on the shape and uses the whole projected hull.

## Separated views and moving signs

In the horizontal search one moving row is a horizontal unit vector, and the other is vertical. The equator projects to a segment. The poles project at least $T$ apart because their vertical separation survives. Choose the vertical sign using the shorter height. The [horizontal sign calculation](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Fee21.lean) proves that the ranges of two reflected placements cover the whole crossing interval.

The [resulting view](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Select21.lean) can vary with the crossing and height split. [A closed example](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Range21.lean) handles $118/256\le a\le119/256$, $211/256\le h\le212/256$, $3/16\le d\le4/16$, $6/16\le e\le7/16$ and $0<T\le3/32$ at scale $1.00722384$. The two pole images remain separated throughout.

## A correction for tilted views

For arbitrary moving rows the five active coordinates are $a,h,d,e,T$. A tempting shortcut is to test just the 32 corners. [A rational counterexample](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Stress21.lean) uses the box

$$
 \frac1{512}\bigl([56,58]\times[86,88]\times[128,160]\times[-64,-32]\times[16,32]\bigr).
$$

The moving quaternion is $(427,-400,489,371)$. Every uncorrected corner passes at $1.00722384$. Strictly inside the box there is a genuine crossing with positive pole heights for which **no translation of this view** fits in the triangle. Other choices remain available.

The missing term comes from the quadratic dependence on the apex. When both apex half-widths equal $\rho$, [the corrected test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Correction21.lean) requires

$$
 1.00722384\,(B_0+P_0+4\rho^2)\le h
$$

at all 32 corners. The [interpolation estimate](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Curve21.lean) and [coordinate calculations](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Path21.lean) cover the interior. The three pole coordinates require no additional correction. [A positive example](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tests21.lean) verifies a tilted box where the projected poles stay at least $2573/5200$ apart before enlargement.

## What the searches covered

| First successful search | Additional cells | Pending |
| --- | ---: | ---: |
| Pole-aligned views | 39,221,932 | 323,041,068 |
| Horizontal and vertical rows | 4,019,658 | 319,021,410 |
| General tilted rows | 1,440,475 | 317,580,935 |

The pole-aligned search accepted 21,850,985 parents directly and 17,370,947 by covering all four children. In [one Lean example](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Mixed21.lean) the children use different target triangles. The horizontal search also ran on the full input. Of its 4,214,520 successes, 194,862 were already covered.

The last search used 7,863 rational frames. It covered 315,336 parents directly and 1,125,139 by certifying all 32 children. The checker evaluated 1,162,233,088 corrected corners. For 1,315,429 of these parents a projected pole coordinate difference has a strict sign on every accepted box, with the coordinate and sign allowed to change across children.

The counts are **external integer checks**. The [proof bundle](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Proof.zip) includes reconstruction instructions, the arithmetic checks and the independent replays. The pending representatives occupy $0.115535271107\%$ of the raw coordinate chart after reflection. The grid includes infeasible parameters, so this fraction cannot measure proof completion.

## Testing the boundary of the central estimate

A further 3,840 sampled shapes just beyond the common pole tolerance all have strict rational placements at $1.00722482403219$. At the smaller scale $1.00722384$, a [spatial perturbation bound](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Guard.lean) and [four translated placements](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Halo.lean) give a neighborhood around each tested shape. Across the new and previous samples the external calculation covered 7,936 placements.

[The complete Lean example](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tight21.lean) concerns record 2,947. Each of the 15 spatial coordinates may change by at most $0.000000063762$, independently, provided the new hull is full-dimensional. Its passage number remains at least $1.00722384$. These neighborhoods can overlap, and none is subtracted from the grid count.

## The remaining proof obligation

[Passage21](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage21.lean) supplies separated lifts at the proposed value on the covered regions. To finish the lower bound one must still prove the unrestricted lift condition for **every** remaining shape. One equivalent formulation asks for separated triangle lifts at every scale strictly between one and the exact contact value. No global proof or counterexample is known from these calculations.

## Results from version 20

**Version 20.** In a region near the proposed minimum, viewing the moving solid straight along its pole line cannot work. The new lifting test allows the two poles to project apart. It applies to **any pair of views**, including fits with boundary contact. The guaranteed tolerance on six pole coordinates has grown fivefold.

A separate calculation clears **13,520,712** more representative cells from [version 19](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-4b2f000c1d22). That leaves **362,263,000** pending. These counts come from two searches with the moving view along the pole line. The new general test still has to be solved over the remaining region.

## How to check a fit without guessing both views

Write $P_i$ for the five vertices, $K$ for their convex hull and $r>0$ for a proposed scale. Use the [two-view definition](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/FiveBase.lean). With the host viewed along a nonzero vector $n$, each moving vertex must land somewhere in the projected host. Pick a point $W_i$ of the original solid over each landing point. Call it a lift. The squared distance between two landing points, multiplied by $\|n\|^2$, is

$$
D_{ij}=\|n\|^2\|W_i-W_j\|^2-\langle n,W_i-W_j\rangle^2.
$$

The missing part of the squared distance must come from depth. Put

$$
G_{ij}=\|n\|^2r^2\|P_i-P_j\|^2-D_{ij}.
$$

A [fit at scale $r$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Lift20.lean) exists exactly when the lifts and $n$ can be chosen so that $G_{ij}=(z_i-z_j)^2$ for five real numbers $z_i$. The ten comparisons must agree on the **same five depths**. The reverse implication uses [congruence from pairwise distances](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Length20.lean) to recover an orthogonal moving view and a translation.

There is a short [test using only squared distances](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Line20.lean). An all-zero array passes. Otherwise choose $a,b$ with $G_{ab}>0$ and check for every $i,j$ that

$$
4G_{ab}G_{ij}=(G_{ai}-G_{bi}-G_{aj}+G_{bj})^2.
$$

The recovered depths can be taken to be $(G_{ai}-G_{bi})/(2\sqrt{G_{ab}})$. Requiring $D_{34}>0$ gives [exactly the test for separated poles](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Apart20.lean), with the poles numbered 3 and 4.

## A direction determined by five points

Choose any nontrivial affine dependence $\sum_i w_iP_i=0$ with $\sum_i w_i=0$ and normalize it by $\sum_i|w_i|=1$. Its value on the lifts,

$$
N=\sum_i w_i W_i,
$$

projects to zero, since the moving images satisfy the same affine dependence. When $N\ne0$, use $n=N$. This fixes the host direction.

At every positive scale **strictly below** the passage number, the lifts can be chosen with $N\ne0$. [Shrinking a larger fit](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/AxisFree20.lean) leaves space to adjust one lift. A [perturbation of the moving plane](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Turn20.lean) avoids every direction that would cause a pair of distinct vertices to coincide. This works simultaneously for all ten pairs.

Each lift can also be confined to a [triangle of host vertices](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sparse20.lean), with edges and vertices allowed. There is a subtlety in doing this independently five times. The new weighted sum could be zero. To prevent that, for each $i$ keep the projected position fixed and [avoid decreasing](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Thin20.lean) the linear functional $Y\mapsto w_i\langle N,Y\rangle$. The new weighted sum has inner product at least $\|N\|^2$ with $N$. This [preserves the fit and all strict separations](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Preserve20.lean).

At the limiting scale the spare room can vanish. If $N=0$, the unique [affine map through the first four vertices](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Split20.lean) also takes the fifth to its lift in the normalized chart. This maps $K$ into itself. On the plane of the moving view it expands every length by at least $r$. Conversely such a map suffices for the lower bound. This yields [an exact alternative at contact](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Alternative20.lean), without dividing by a possibly zero vector length.

## A way to break a weaker test

Shrink all five lifts towards one point in the solid by a factor $0<t<1$, keeping $n$ and $r$ fixed. Every shadow distance gets shorter, and every squared gap remains nonnegative. But the new gaps are

$$
t^2 G_{ij}+(1-t^2)\|n\|^2r^2\|P_i-P_j\|^2.
$$

The equatorial triangle has positive altitude. On those three vertices alone the new squared distances have a strictly positive two-dimensional Gram determinant. They cannot be distances on a line. [Lean proves this obstruction](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Stress20.lean) for every such contraction. It rules out those particular lifts at that direction and scale.

We reconstructed the lifts of **4,096** strict rational placements at scale $1.00722384$. In 704 cases the first choice gave $N=0$. Each was repaired by changing a single lift. All placements had separated poles. A change to the moving view in 40 cases gave five distinct images in all 4,096 examples. The exact checker also rejected 40,960 arrays with one pair corrupted and 4,096 contracted configurations. These are point checks. None contributes to the count of whole cells.

## Where the poles must project apart

Normalize the equator to $(0,0,0),(1,0,0),(a,H,0)$, with both remaining equatorial edges at most one. Write the poles as $(x,y,-u)$ and $(p,q,v)$. Let $\delta$ be the largest absolute coordinate deviation of either $(x,y,u)$ or $(p,q,v)$ from

$$
(0.5,\ 0.288675135,\ 0.64525335).
$$

These rational coordinates specify a box. The reference value $s$ still uses the exact contact data. For $H\ge0.0086$, the [uniform tolerance](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Axis20Radius.lean) for $\delta$ rises from $0.00001$ to **$0.00005$**, retaining any larger earlier tolerance. The proof gives the target lower bound and rigidity there. In the common box the gain over $s$ is at least $\min(F/100000,0.000000014)$, where

$$
F=\max\left\{\frac{|1-2a|}{9}, \frac{|1-a^2-H^2|}{9}, \frac{|1-(1-a)^2-H^2|}{6}\right\}.
$$

For $0.498\le a\le0.5$, $H\ge0.864$ and $\delta\le0.00005$, every successful moving view at scale at least $1.007$ has [projected pole distance greater than $0.23$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Axis20.lean) before enlargement. A view along the pole line gives zero. At the target, [the five lifts exist and obey this strict separation](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Compare20.lean).

## What cleared more cells

These searches still start with the moving view along the pole line. Each host target uses the same total weight on the poles, with its own split between the two poles and its own equatorial weights. This cancels their common translation. The [corrected corner argument](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Bulk20.lean) controls every crossing point and height split, including the interior between the 32 corners. [Its interpolation proof](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Bulk20Swing.lean) subtracts an explicit bound on the possible loss.

| Test | New representatives covered | Still pending |
| --- | ---: | ---: |
| Independent positions on the pole segment and repeated equatorial vertices | 11,391,050 | 364,392,662 |
| Mixed equatorial targets, with duplicates excluded | 2,129,662 | 362,263,000 |

The two passes checked a total of 432,662,784 corners for the accepted representatives. The [proof archive](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Proof.zip) contains the independent enumeration and the integer bounds. Lean checks the implication from successful corner tests to a strict improvement on $697/692$. Consequently a placement with **all distinct images** also exists at $697/692$ for each shape satisfying those tests. The enumerated counts are external. After reflection the pending part occupies $0.131790511659\%$ of the raw chart, which includes infeasible parameters.

## The remaining universal comparison

[Passage20](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage20.lean) gives two equivalent ways to finish. After the earlier exclusions, the larger central region and the affine alternative, the first option is to construct triangle lifts at $s$ with nonzero weighted sum. The second is to construct such lifts with all distinct vertices separated at **every** $1<r<s$. Either construction is required for **every remaining shape**. The implication and its converse have formal proofs. A construction covering that entire domain is still missing.

## Results from version 19

**Version 19.** Three new passes clear **81,267,074** of the 457,050,786 representative cells carried over from [version 18](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-6d5d4154fc40). Another **375,783,712** remain pending. The new argument characterizes exactly when a moving view along the pole line beats a given scale. Some solids require a different moving view. The uniform bound for all solids is unchanged.

## Three chords suffice for a fixed moving view

Take the equatorial triangle and the two poles to be

$$
 A=(0,0,0),\qquad B=(1,0,0),\qquad C=(a,H,0),
$$

$$
 (x,y,-u),\qquad (p,q,v).
$$

Use a longest equatorial side as the unit edge. Here $H,u,v>0$ and the segment joining the poles meets the closed triangle. Write $U=(d,e,T)=(p-x,q-y,u+v)$ and $S=U\cdot U$. Looking along $U$ collapses the poles to a common point inside the projected triangle. Keep this direction for the moving copy and allow any viewing plane for the opening.

Fix a positive scale $z$. For each equatorial edge vector $E_i$, let $L_i=E_i\cdot E_i$, $g_i=E_i\cdot U$ and

$$
 P_i=L_i-g_i^2/S.
$$

These are the [squared lengths in the moving projection](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Lift19Direction.lean). Choose three points in the solid as a target triangle. Write $Y_i$ for its corresponding squared edge lengths and put $q_i=Y_i-z^2P_i$.

**A fit at some scale strictly greater than $z$ exists in this moving view if and only if** a choice of target points satisfies

$$
 \sum_i q_i>0,\qquad
 \left(\sum_i q_i\right)^2>2\sum_i q_i^2.
$$

For necessity, lift the three moving corners in a successful placement back to points of the host solid. Orthogonal projection cannot increase distances, which gives [strict positivity of a difference of Gram matrices](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Lift19Criterion.lean). For sufficiency, the [expanding affine map](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Lift19.lean) takes the projected equator to the chosen triangle. It also takes both poles to the image of the crossing point.

[The three-chord theorem](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Lift19Chords.lean) lets us choose each target point on a segment joining two vertices of the solid. These segments can be diagonals. To replace one target point, [hold fixed its coordinate along the opposite side](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Chord19.lean) while moving it to a vertex chord. Its squared distances to the other two points increase by the same nonnegative amount. [The inequalities survive](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Lift19Push.lean), so the procedure can be repeated for the other points. Once the three chords are chosen, only three scalar positions along them remain.

This equivalence concerns a **strict improvement** with the moving direction prescribed. A fit at the exact boundary is a separate question. On the [obstruction region from version 18](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Add18.lean), no choice of these three chords can beat $s$ with that moving direction, although the passage number is at least $1.007224$.

## Moving the three targets towards the poles

For a test that works across an entire cell, choose one pole for each equatorial vertex. Move all three vertices the same fraction $l$ towards their chosen poles. For an oriented edge let $b_i$ be the change in the pole label along the edge, with the lower pole labeled zero and the upper pole one. The [new edge vector](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Lift19Blend.lean) is

$$
 (1-l)E_i+l b_i U.
$$

Its squared length is independent of the crossing point and the height split. This special family of targets gives a [sufficient test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Lift19Test.lean) in just $a,H,d,e,T$. For each fixed choice, [matching the sorted side lengths](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Lift19Order.lean) gives the best assignment. The three-chord theorem above allows the three fractions to differ and the chords to be chosen more generally.

### An example where lifting makes a difference

Suppose $0.4\le a\le0.5$, $0.75\le a^2+H^2\le1$, with a longest edge normalized as above. If

$$
 d=3a,\qquad e=3H,\qquad 0<T\le2.5,
$$

then [Lean proves](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sector19.lean) **$\nu>1.1$**. Take $l=0.185$, move $A,B$ towards the lower pole and $C$ towards the upper one, then [exchange the last two target points](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sector19Choice.lean). The result applies even to the equilateral triangle. In that case the [unmodified Gram test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sector19Plain.lean) fails for every assignment at every scale at least one.

This is one of [seven verified regions](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sector19Family.lean). [Completing a square](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sector19Form.lean) gives a lower matrix bound affine in the five quantities

$$
 a,\qquad a^2+H^2,\qquad d,\qquad ad+He,\qquad S.
$$

For these particular regions the [interpolation proof](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sector19Box.lean) checks the entire box in Lean from 32 corners of the affine bound.

## Continuing the representative grid

The numerical passes use $\lambda=697/692>s$. Each representative cell contains five closed coordinate intervals and the full range of the other three coordinates. Earlier local exclusions can overlap these cells.

| First successful test | Newly cleared | Pending |
| --- | ---: | ---: |
| Sorted intervals | 53,038,568 | 404,012,218 |
| Corrected corners | 27,606,676 | 376,405,542 |
| All eight children | 621,830 | 375,783,712 |

**Sorted intervals.** The calculation bounds the three moving and three target squared side lengths, then sorts the lower and upper endpoints separately. This allows the best assignment to change within a cell. [Lean checks](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Lift19Box.lean) the positivity criterion from intervals enclosing the ordered residuals.

**Corrected corners.** The second pass fixes the fraction, the pole choices and the assignment throughout each cell. It bounds the loss between the corner values and the interior before accepting the cell. The interval arithmetic, the general correction argument and the counts are documented separately in the [proof archive](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Proof.zip).

**All eight children.** Bisect only $d,e,T$. Each child can use a different earlier comparison or a new lifting test. Of the 4,974,640 children in newly accepted parents, the earlier tests certify 684,016, the sorted intervals 266,416 and the corrected corners 4,024,208. The parent enters the table only if all eight pass.

The pending representatives occupy **0.136709318031%** of the enclosing product chart after reflecting the cells back. This raw coordinate volume includes inadmissible parameters. The counts are external checks and give no estimate of the fraction of the proof left.

### Why checking the center and all corners can fail

Consider this closed box in $(a,H,d,e,T)$ coordinates, in units of $1/512$.

$$
 [90,92]\times[6,8]\times[384,416]\times[-32,0]\times[16,32].
$$

Move $A,B$ towards the lower pole and $C$ towards the upper one by fraction $7/16$. Interchange the $AC$ and $BC$ sides in the assignment. An [exact calculation](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Stress19.lean) verifies the uncorrected Gram test at the center and at **all 32 corners**. At the interior point

$$
 \frac{1}{10240}(1801,159,8304,-320,328)
$$

[Lean rules out all six assignments](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Stress19Inside.lean) for those pole choices and that fraction. Keeping $7/16$ and sending $A$ towards the upper pole and both $B,C$ towards the lower one succeeds. The example rules out inferring coverage from uncorrected point tests. It does not contradict the proposed minimum.

### A separate diagnostic

Of 4,096 individual probes from distinct pending cells, 318 passed the original sorted comparison. The diagnostic also tested fractions $j/256$ for $1\le j<256$ and all six nonconstant choices of poles. Allowing the targets to move towards the poles added 822 examples, for 1,140 verified successes. The tested choices missed 2,956 examples. The sample does not rule out other placements or certify any additional cells.

[The combined Lean results](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage19.lean) retain the earlier comparisons. A proof for every remaining five-vertex solid is still missing.

## Results from version 18

**Version 18.** Of the 1,019,765,565 representative cells carried over from [version 17](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-429e36df57a3), the new projection tests clear **562,714,779**. Another **457,050,786** remain pending. On an explicit eight-dimensional region, looking along the pole line fails for every opening. Another moving view succeeds throughout that region. The uniform lower bound for all solids is unchanged.

## Testing entire families of pole positions

Choose a longest equatorial edge as the unit interval and write the vertices as

$$
 (0,0,0),\quad (1,0,0),\quad (a,H,0),\quad
 (x,y,-u),\quad (p,q,v).
$$

Here $u,v,H>0$ and the pole segment meets the closed equatorial triangle. [Every possible exception has this form](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Radon15Chart.lean). Write $d=p-x$, $e=q-y$ and $T=u+v$. The pole displacement is $U=(d,e,T)$, with length $D=\sqrt{d^2+e^2+T^2}$.

A cell gives closed intervals for $a,H,d,e,T$. The two coordinates of the crossing point and the division of the height between the poles vary freely. Looking along $U$ makes the poles project to a single point inside the projected triangle. All three new tests below can therefore work with just five coordinates. The first two use the scale

$$
 \lambda=\frac{697}{692}>s.
$$

### Independently choosing two edges

In the first test, the opening contains the original equatorial triangle. Independently pick a side of that triangle and a side of the projected moving triangle. [Align these two sides](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Face18Align.lean) and try the two assignments of their endpoints. There are nine pairs of sides. The longest projected edge need not be paired with the longest original edge.

Let $L$ be the squared length of the chosen side of the opening, and $P$ the squared length of the chosen projected side. From one end of each side, take its dot product with the vector to the third vertex. Call these dot products $A$ for the opening and $B$ for the moving image. The [four inequalities](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Face18Support.lean) for one ordering are

$$
 \lambda^2P\le L,\qquad \lambda^2LT^2\le D^2P,
$$

$$
 \lambda\bigl(B+(L-A)T/D\bigr)\le\sqrt{LP},
$$

$$
 \lambda\bigl(P-B+AT/D\bigr)\le\sqrt{LP}.
$$

Reversing the opening edge exchanges $A$ and $L-A$. The [pairing rule](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Face18Pair.lean) assigns the larger projected contribution to the smaller of the two other charges. The [metric identities](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Face18Metric.lean), [interval bounds](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Face18Bound.lean) and [bounds on ratios](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Face18Ratios.lean) lead to a [comparison over the whole cell](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Face18.lean).

### Using the pole chord in the opening

The second test picks a host edge $J$ and a moving edge $E$, again independently. View the opening in the plane parallel to $J$ and $U$. Convex combinations of the two host segments give a [parallelogram inside the opening](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tilt18Allocation.lean). Either segment can be the vertical axis. Write $l$ for the length of that segment and put $g=J\cdot U$, $K=\|U\times J\|$ and $R=\|U\times E\|$.

Let $F$ go from the start of $E$ to the third equatorial vertex. Define

$$
 b=(U\times E)\cdot(U\times F),\qquad c=HTD/K.
$$

In [the two frames](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tilt18Frame.lean) the contribution of the three moving corners is the span of $0,R^2,b-\sigma gc$, with $\sigma$ equal to $1$ or $-1$. For positive $K,R$ the [support test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tilt18Tripod.lean) asks whether one sign satisfies

$$
 \lambda\bigl(l^2c+\max\{R^2,b-\sigma gc,R^2-b+\sigma gc\}\bigr)
 \le lDR .
$$

[The interval calculation](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tilt18Box.lean) keeps separate bounds on the two signed contributions. [Choosing the cheaper sign for the larger contribution](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tilt18Bill.lean) gives a [second comparison on closed cells](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tilt18.lean). For $a=0.1$, $H=0.2$ and $(d,e,T)=(0.8,0,0.4)$, use the marked edge in both copies and take $l=D$. The required fractions at unit scale sum to about $0.947214$ for one sign and $1.344427$ for the other.

## Counting without double counting

A representative cell is one member of a group related by the [two reflections](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Orbit16.lean). The initial pass over the representatives gives the following disjoint counts.

| Decision on the original cell | Representatives |
| --- | ---: |
| Triangle test alone | 320,226,571 |
| Two-segment test alone | 30,164,152 |
| Both tests | 66,046,330 |
| Neither test | 603,328,512 |
| Total | 1,019,765,565 |

The triangle test clears 386,272,901 cells and the two-segment test clears 96,210,482. Subtracting the overlap leaves **416,437,053** cells in their union. For each remaining cell, bisect only the three intervals for $d,e,T$. The intervals for $a,H$ stay intact. A parent passes only if all eight children pass. Different children can use different tests. This step clears another **75,852,689** parents, leaving **527,475,823**.

### Permuting the equator with a Gram matrix

The third test compares every direction in a plane at once. Project the equator along $U$ and [send its three images to the equatorial vertices in a chosen order](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Gram18Map.lean). The affine map is constant along the pole direction. Both poles go to the image of the crossing point, which lies in the triangle. The perpendicular feet themselves can be outside the triangle.

Index equatorial edges by their opposite vertices. For edge $i$ let $L_i$ denote the squared length and $g_i$ the dot product with $U$. For a permutation $\sigma$ of the three vertices set $k=\lambda^2$ and

$$
 z_i=D^2(L_{\sigma(i)}-kL_i)+k g_i^2 .
$$

These numbers compare the [squared lengths](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Gram18Lengths.lean) after the map with $k$ times the projected squared lengths, clearing a positive factor. The [quadratic form](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Gram18Form.lean) is positive definite if

$$
 \sum_i z_i>0,\qquad
 \left(\sum_i z_i\right)^2>2\sum_i z_i^2 .
$$

The [pointwise argument](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Gram18Form.lean) gives [strict expansion on the projection plane](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Gram18.lean) and hence $\nu>\lambda$ by the [affine frame argument](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/SwivelExpansion.lean).

[Matching the sorted edge lengths](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Gram18Order.lean) maximizes the determinant gain among all six assignments. For this Gram test to succeed, some pair of sides must reverse their length order under projection. The test cannot certify an equilateral equator, even though another view can work there.

One [continuous range for a single permutation](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Gram18Sector.lean) is

$$
a\le1/2,\qquad 0.02\le1-a^2-H^2\le0.18,
$$

$$
T\le1.5d,\qquad |e|\le0.1d.
$$

These inequalities imply $d>0$. They leave the division between the two heights and the crossing point free.

Checking the center of a cell alone can give a wrong answer. For example, take the following center and corner in $(a,H,d,e,T)$ coordinates, in units of $1/512$.

| Point | $a$ | $H$ | $d$ | $e$ | $T$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Center | 71 | 213 | 1328 | $-432$ | 664 |
| Corner | 70 | 212 | 1312 | $-416$ | 672 |

[Lean checks](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Gram18Challenge.lean) that a permutation qualifies at the center and no permutation qualifies at the corner. This concerns the permutation test alone.

Of the 603,328,512 cells that missed both initial tests, the Gram test accepts 43,515,852 at parent level. Many of those were already cleared by subdivision. The count below includes only new acceptances at each stage.

| Stage | Newly cleared | Pending |
| --- | ---: | ---: |
| Union of the first two tests | 416,437,053 | 603,328,512 |
| First two tests on all eight children | 75,852,689 | 527,475,823 |
| Additional Gram tests on parents | 20,734,559 | 506,741,264 |
| All eight children pass a combination of the three tests | 238,914 | 506,502,350 |

After those steps, 513,263,215 representatives have passed. The remaining 506,502,350 occupy 0.184264481504% of the raw chart.

### A second subdivision

If a child still lacks a certificate, bisect its three pole-difference intervals once more. The two apex intervals remain unchanged. Require either the triangle or the two-segment test on every outstanding grandchild. The [subdivision theorem](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Cover18.lean) includes the closed faces of each child. This final step clears **49,451,564** more complete parents.

The reference computation checked 3,001,401,982 grandchildren. The independent implementation visited them in another order and checked 3,255,791,871. Both stop on the first failure within a parent. A signed 64-bit product was insufficient in the first implementation. The reported counts use the corrected 128-bit comparisons and agree across both implementations.

The **457,050,786 pending representatives** occupy **0.166274107323%** of the enclosing product chart after restoring the reflected copies. This chart includes inadmissible parameters. The fraction describes raw coordinate volume and gives no estimate of the share of the proof left. Lean checks the geometric implications. The Gram comparison in Lean is pointwise. Passing from these inequalities to whole cells uses a separate interval argument in the [proof archive](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Proof.zip). Two integer enumerations agree on the counts.


## A region where the moving view must change

There is a geometric obstruction shared by the pole-line views. Suppose every vertex pair other than the two poles has distance at most one. Then [any three points of the solid have a pair at distance at most one](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Add18Split.lean). Indeed, represent each point as a blend of a point of the equator with one on the pole segment. The pole segment has length at most two. Two of the three chosen segment points lie in the same half. All distances between the two pairs of endpoints are then at most one, so convexity of the unit ball gives the claim.

Lift three projected moving points to the host. An orthogonal projection cannot increase their distances. Hence [every projected moving triangle](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Add18Triple.lean) must have a pair at distance at most $1/z$ before enlargement by a factor $z$.

Consider the following [eight-dimensional region](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Add18.lean). Both poles vary independently in the stated intervals.

| Coordinate | Lower endpoint | Upper endpoint |
| --- | ---: | ---: |
| $a$ | 0.498 | 0.4986 |
| $H$ | 0.864 | 0.8648 |
| $x,p$ | 0.475 | 0.525 |
| $y,q$ | 0.2867 | 0.30 |
| $u,v$ | 0.58 | 0.6455 |

Here **every successful moving view at scale at least 1.007 must separate the two projected poles by more than 0.05** before scaling. This holds for any host view, either sign, any rotation in the image plane and any translation. A moving view along the pole line makes the two images coincide. No further subdivision will make that view work on these shapes. Yet the [earlier vertex exchange](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Core16.lean) proves $\nu\ge1.007224$ throughout this region.

The [cone exclusion](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Add18Chamber.lean) holds on a larger family. Assume $0.498\le a\le0.5$, $H\ge0.864$ and $(1-a)^2+H^2\le1$. For both pole triples require first coordinates in $[0.4,0.6]$, second coordinates in $[0.2,0.4]$ and heights in $(0,0.68]$. [In the four-parameter test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Add18Disk.lean), the squared radius of the moving disk point must exceed $0.008$. Thus the inner closed disk of squared radius $0.008$ can be discarded for this family.

## Twelve choices near the proposed minimum

For a pole foot $(x,y)$ write its three barycentric coordinates multiplied by $H$ as

$$
 (A,B,C)=\bigl(H(1-x)-(1-a)y,\ Hx-ay,\ y\bigr).
$$

Assume $0.496\le a\le0.504$, $H\ge0.8632$ and both other equatorial edges have length at most one. For both feet, suppose all three weights are in $[0.095,0.49]$. Allow positive heights up to $0.72$.

[Choose a pole, an edge and an order of its endpoints](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Focus18Select.lean). If any weight is at least $0.47634$ times the height of its pole, take the edge opposite that weight. [The other pole determines the order](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Focus18Gate.lean). The [twelve choices](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Focus18.lean) give a lower bound of $2509/2491$ whenever this condition holds.

Fix the equator, heights and horizontal differences. The three upper-foot weights differ from the lower-foot weights by

$$
 \mu=\bigl(-Hd-(1-a)e,\ Hd-ae,\ e\bigr).
$$

If the test fails, the three lower-foot weights must each be strictly below the corresponding cap $m_i=\min(0.47634u,0.47634v-\mu_i)$. Because the weights sum to $H$, the three positive differences from the caps sum to $S=\sum_i m_i-H$. This confines the lower foot to a reflected and translated copy of the triangle with linear scale $S/H$. For $T\le1.3125$, the [weight bounds](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Focus18Window.lean) and [area estimate](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Focus18.lean) force $u,v>0.60405$ and $(S/H)^2<0.0075$. The area comparison is relative to the full equator for the specified slice.

### Letting the view depend on the equator

Now restrict to $a\le1/2$ and heights at most $0.69$ under the same weight and side conditions. Let $\Delta=1-a^2-H^2$ be the deficit in the squared length of the shortest side relative to the unit edge. The [adjustable construction](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sharp18Route.lean) replaces the common weight threshold by [three thresholds chosen from the sides](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sharp18Tune.lean). For each edge, cap the absolute difference of the squares of the two adjacent lengths at $0.006$ and call the result $g$. [Exchange the endpoints](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sharp18Frame.lean) with half-angle parameter $0.226-4.3g$. The weight threshold drops to $0.47634-9.8g$. The three thresholds sum to at most

$
 1.42902-19.6\min(\Delta,0.006).
$$

The [resulting comparison](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sharp18.lean) gives $\nu\ge2509/2491$ if this upper bound times $T$ is at most $2H$. In particular, when $T\le1.3125$, the construction works for $\Delta\ge0.0058$ or $a\le0.4971$. When $\Delta\ge0.005$ in the same height range, any remaining lower-foot position lies in a triangle of relative area less than $0.000142$, using the [refined caps](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sharp18Cap.lean). Neither area estimate enters the grid counts above.

### Checks against difficult shapes

Take $a=0.5$, $H=0.865$ and poles $(0.511,0.28,\pm0.645)$. Requiring the endpoints of the marked edge to land on those same two endpoints in either order [rules out the specified placement](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sharp18Limit.lean) at every scale at least $1.00722$. The earlier weight test also misses the example. [The adaptive exchange on a different edge](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sharp18.lean) proves $\nu\ge2509/2491$ for the same solid.

In two of the most heavily sampled representative cells, a separate search tested 4,096 configurations. The first weight criterion handled 4,094. The other two have independent strict rational placements at $1.00722384$. A second set of 4,096 configurations was selected to miss the earlier sufficient criterion. The adjustable construction handled 4,025. All 71 remaining examples passed a separate strict rational check at $1.00722384$. These are individual tests. The [combined Lean results](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage18.lean) give sufficient conditions on continuous families. The full comparison remains open.

## The remaining comparison

[The combined reduction](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage18.lean) shows that a counterexample would have to survive the earlier exclusions, miss the new local comparisons even up to similarity and lie in a cell without a complete cover. In the stated chamber the four-parameter test can exclude the forbidden part of the moving disk. The theorem `target_iff` still requires a successful placement for every remaining shape. The aggregate cell counts do not enter its proof.

## Results from version 17

**Version 17.** For every equatorial triangle in the bounded region, each of the six pole coordinates can now vary independently by at least **0.00001** from its reference value. This is ten times the common tolerance guaranteed in [version 16](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-e53f150104e6). Larger tolerances from that edition still apply. The guarantee for arbitrary shapes remains $1+10^{-24}$.

## A larger range for both poles

Use a longest equatorial side as the unit edge. Let the triangle have vertices $(0,0,0)$, $(1,0,0)$ and $(a,H,0)$. Suppose $H\ge0.0086$ and both other edges have length at most one. The poles are $(x,y,-u)$ and $(p,q,v)$, where $u,v>0$.

Compare each triple $(x,y,u)$ and $(p,q,v)$ with the fixed reference triple

$$
 (0.5,\ 0.288675135,\ 0.64525335).
$$

The [comparison theorem](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage17.lean) applies when each of the six absolute differences is at most $r_{17}(H)$. In terms of the previous tolerance $r_{16}(H)$, the new allowance is

$$
 r_{17}(H)=\max\{r_{16}(H),0.00001\}.
$$

The same rule can be written directly in terms of the altitude.

| Altitude $H$ | Allowed change |
| --- | --- |
| Up to $0.7380254$ | $0.0128$ |
| Between $0.7380254$ and $0.8659254$ | $(0.8660254-H)/10$ |
| From $0.8659254$ up | $0.00001$ |

Here $\nu\ge s$, with equality requiring similarity to the proposed minimizer. The pole segment need not cross the triangle for this comparison. For example, at $H=0.8660054$ the allowed change increases from $0.000002$ to $0.00001$.

### Why the improvement is possible

Just below $H=0.8660154$, the previous formula allowed changes only slightly above $0.000001$. Three arguments now cover that transition.

- **At and above $0.8659954$**, the longest-side inequalities put $a$ between $0.499948$ and $0.500052$. The [new distance estimates](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tip17.lean) bound horizontal and vertical changes separately. After scaling the configuration by $\sqrt{18}$, the three equatorial and six pole-to-equator squared distances satisfy the [nine-distance comparison](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/NineMetric.lean).
- **From $0.8659354$ to $0.8659954$**, the proof [checks a larger box](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Join17.lean) using a translation that varies with the coordinates. Reflection covers the other half of the allowed range of $a$.
- **From $0.8657824$ to $0.8659354$**, [the next pair of regions](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Band17.lean) already contains the enlarged tolerance. These last two ranges give $\nu\ge1.00722384$. Below them the earlier estimates suffice.

In Lean, `window_test` supplies the four-parameter test for this family. The theorem `departure` shows that a failure in the bounded region requires at least one pole coordinate to deviate by more than $r_{17}(H)$. The unrestricted comparison remains open.

## Checking shapes near the transition

Mapping the 7,680 interior samples from version 16 to the five-coordinate subdivision put 7,629 of them in 2,855 representative cells still pending after the two projection tests. The two most populated cells contained 584 and 511 samples respectively. These counts describe where the samples fell. The projection tests are only sufficient conditions, and every sampled shape already had a verified fit.

Passage examined 512 further shapes near the change in tolerance in those two cells. Each had an altitude just below $0.8660154$ and at least one coordinate outside the previous tolerance. Each of the six changes in every example was below $0.00001$. This targets a gap in the old tolerance formula. The search did not check every other exclusion up to similarity. All 512 admitted strict rational placements at $1.00722384$.

Independent enumeration of 112,690 four-row systems checked the two relative signs for the 16 lowest retained results. The smallest retained optimum for its chosen pair of planes was approximately $1.00723480328328$. This is a lower bound on the passage number of that shape.

The [combined reduction](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage17.lean), `target_iff`, retains the earlier prism tests and adds the stronger coordinate exclusion. The global comparison still requires a successful placement on every remaining shape. This edition makes no new count of full cells. The counts in the next section belong to version 16.

## Results from version 16

**Version 16.** The [bounded region from version 15](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-c8b3fec0f5ba) has eight shape coordinates. A new projection test works for every height split and every crossing point at once. It lets us subdivide just five coordinates. A separate proof covers **every equatorial triangle in the bounded region** when the six pole coordinates lie within an explicit tolerance. The global comparison is still open.

## Varying three coordinates at once

Choose a longest side of the equatorial triangle as the unit edge. With $H,u,v>0$, write the triangle and the two poles as

$$
 (0,0,0),\qquad (1,0,0),\qquad (a,H,0),
$$

$$
 (x,y,-u),\qquad (p,q,v).
$$

The [normal form](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Radon15Chart.lean) lets us assume that the pole segment meets the closed triangle. Set $d=p-x$, $e=q-y$ and $T=u+v$. These describe the displacement from the lower pole to the upper pole. The remaining choices are the fraction $r=u/T$ and the point $(X,Y,0)$ where the segment meets the triangle.

In [the new coordinates](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Grid16Cube.lean), the crossing point has

$$
 X=a\beta+(1-\beta)\alpha,\qquad Y=H\beta,
$$

where $0\le\alpha,\beta\le1$. The boundary $\beta=1$ is included. Write $C=(X,Y,0)$ and $w=(d,e,T)$. The poles are $C-rw$ and $C+(1-r)w$, with $0<r<1$.

### Looking along the pole segment

The two poles project to a single point of the moving triangle. Put $S=d^2+e^2+T^2$. In this view an equatorial edge with components $(b,c,0)$ has [squared projected length](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Grid16Metric.lean) equal to $E(b,c)/S$, where

$$
 E(b,c)=(b^2+c^2)T^2+(be-cd)^2.
$$

Choose a longest projected edge by taking

$$
 M=\max\{E(1,0),E(a,H),E(a-1,H)\}.
$$

A parallelogram formed from this edge and the pole segment gives a [sufficient test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Grid16Ray.lean) at $\lambda=697/692$, which is strictly larger than the proposed minimum $s$.

$$
 \lambda^2(HTS+M)^2\le SM^2.
$$

This test uses just $a,H,d,e,T$. If it succeeds, **every** allowable choice of $\alpha,\beta,r$ has $\nu\ge\lambda$. In one [worked example](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Grid16Examples.lean), restricting the calculation to the original unit edge fails while choosing a longest projected edge gives at least $1.24$. Another example fails the three-edge test and still reaches at least $1.01$ by a different fit.

### Certifying a whole cell at its two endpoints

In a closed cell of the five coordinates, let $z$ bound $HT$ from above. Calculate a lower bound for each of the three edge expressions, then take the largest lower bound $k$. The maximizing edge can change inside the cell. For $k>0$, check

$$
 \lambda^2(zS+k)^2-Sk^2\le 0
$$

at both ends of an interval enclosing $S$. The left side is convex in $S$, so both endpoint checks suffice throughout the interval. The inequality forces $\sqrt S\ge\lambda$, making it safe to replace $k$ by the larger $M$. The [proof over the reals](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Grid16Cell.lean) establishes the conclusion on the entire cell. The endpoints here belong to a single scalar interval for $S$. An arbitrary projection test on shapes need not have this property.

### The initial five-coordinate subdivision

Subdivide $[0,1]^2\times[-8,8]^2\times[0,8]$ into 256 equal intervals per coordinate. Each of the resulting [closed cells](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Grid16Index.lean) retains the full range of the other three coordinates. The table gives the first decision for each cell in this initial pass.

| First decision | Cells |
| --- | ---: |
| Triangle or altitude excluded | 418,524,430,336 |
| Pole distance excluded | 333,843,170,760 |
| Thickness excluded | 29,158,603,496 |
| Earlier angle inequality excluded | 90,537,771,336 |
| New endpoint test succeeds | 221,488,449,276 |
| Pending after this pass | 5,959,202,572 |
| Total | 1,099,511,627,776 |

The [first screens](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Grid16Screen.lean) leave 227,447,651,848 cells for the endpoint test, which accepts about 97.38% of them. The pending cells account for **0.541986316603% of this raw coordinate volume**. This denominator includes invalid triangles and degenerate configurations. The coordinates differ from those of previous lattice searches. The fraction gives no estimate of the work left.

The counts are external integer calculations. Direct enumeration and subdivision of the pending parents from the coarser grid agree. Lean checks the continuous criteria and the [equivalence to solving the pending cells](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Grid16.lean) independently of these totals. A [separate transverse bound](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Grid16Reach.lean) forces $|e|<3.417$ in any exception, with $|e|<3.945H$ if $\sqrt S\ge1.2$. Those cuts are additional to the table.

### The slope test

Instead of building the opening from the pole segment, keep the opening parallel to the equator. The [moving view](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tri16Slope.lean) still looks down the pole line, with the image of the unit edge horizontal. Put

$$
 J=\sqrt{T^2+e^2},\qquad D=\sqrt S,
$$

$$
 W=J/D,\qquad K=T/J.
$$

The projected vertices are $(0,0)$, $(W,0)$ and $(b,HK)$, where

$$
 b=aW-\frac{Hde}{JD}.
$$

For an enlargement $z$, [a horizontal translation works](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tri16Cone.lean) if the following four inequalities hold.

$$
 zW\le1,\qquad zK\le1,
$$

$$
 z(b+(1-a)K)\le1,
$$

$$
 z(W-b+aK)\le1.
$$

Only the ratios $d/T$ and $e/T$ affect the projected coordinates. For example, [a sufficient range](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tri16Bands.lean) for $z=1.008$ is $H\le0.32$, $4|e|\ge3T$ and $4|d|\ge3J$. This allows every positive total height with those slopes, every height split and every crossing in the triangle.

For a closed cell, bound $W,K,|de|/(JD)$ from above by $w,k,l$ using [squared interval bounds](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tri16Prism.lean). Test $zw\le1$ and $zk\le1$. When $de\le0$, the last two inequalities follow by [testing](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tri16Cell.lean)

$$
 z\bigl(aw+(1-a)k+H_{\max}l\bigr)\le1
$$

at the two endpoints of the $a$ interval. For $de\ge0$, interchange $w,k$ in this weighted sum. Both signs work at zero.

### What remains after both tests

At $z=1.008$ the slope test clears **1,880,140,312** more cells. Direct counting and a separate refinement of the signed grid agree at five resolutions. Both are external arithmetic computations. The [proof archive](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Proof.zip) includes both programs.

| Stage | Cells left |
| --- | ---: |
| After the first projection test | 5,959,202,572 |
| After the slope test | 4,079,062,260 |
| Representatives under two reflections | 1,019,765,565 |

The second row occupies **0.370988551367%** of the enclosing product chart, including inadmissible parameters. Reflection reduces repeated work without changing which geometries are represented. These counts do not measure the fraction of the proof left.

[Two reflections](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Orbit16.lean) allow $a\le1/2$ and $d\ge0$ simultaneously. Reversing the unit edge replaces $a$ by $1-a$ and $d$ by $-d$. Exchanging the poles reverses both $d$ and $e$. At this even resolution, each orbit of closed cells has four members. Points on a dividing plane belong to a retained cell as well.

[The combined theorem](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage16.lean) states that the full comparison is equivalent to solving the four-parameter placement test for the shapes satisfying `Remaining`. That definition excludes the cells already handled and the shapes covered by the additional arguments below, including similar copies. At most the displayed number of representative cells are needed. **A proof for all the remaining shapes is still missing.**

## The version 16 tolerance for every equator

Let $H\ge0.0086$ with $a^2+H^2\le1$ and $(1-a)^2+H^2\le1$. For each pole, compare its two horizontal coordinates and positive height with the fixed reference values

$$
 (0.5,0.288675135,0.64525335).
$$

Measure each of the six changes separately in absolute value. Each must be at most the following tolerance.

- For $H\ge0.8660154$, use $0.00001$.
- For $H<0.8660154$, use the smaller of $0.0128$ and $(0.8660254-H)/10$.

[The comparison](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Trial16Pole.lean) gives $\nu\ge s$ with equality only for a copy of the proposed minimizer up to similarity. It requires no crossing assumption. In the second case the bound is at least $1.00722384$. In particular, for $H\le0.7380254$ each change can reach $0.0128$. Even the smallest allowed tolerance is at least $0.000001$.

The proof splits the lower range of altitudes into [thirteen intervals](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Trial16Atlas.lean). Another [35 certificates](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Trial16Wing.lean) extend the ranges of the third vertex’s horizontal coordinate to the limits allowed by the unit edge. [Joining the intervals](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Trial16Join.lean) and [reflecting across the midpoint](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Trial16Band.lean) cover the full range of $a$. At the upper end a [comparison of nine squared distances](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Trial16Tip.lean) handles a neighborhood containing the proposed minimizer.

## Exchanging vertices in the opening

Another approach maps the moving copy into the horizontal equatorial triangle. Prescribing the images of its three vertices can determine the enlargement exactly, leaving just the two pole images to check. For $k\ge0$ put

$$
 L(k)=\frac{\sqrt{4+k^2}+k}{2}.
$$

For an [exchange of the endpoints](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Core16Involution.lean) of the unit edge keeping the apex fixed, use $k=(1-2a)/H$, $b=\sqrt{kL(k)}$ and $c=b/L(k)$. The moving point $(X,Y,Z)$ goes to

$$
 (1-X-kY+cZ,\quad Y+bZ).
$$

Both $b$ and $c$ may change sign together. The two rows are perpendicular and have common length $L(k)$. The [converse](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Core16Limit.lean) shows that this scale is forced by the three specified images. A second [exchange](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Core16Pivot.lean) fixes the origin and swaps the other endpoint with the apex. It uses $k=(1-a^2-H^2)/H$.

For this second exchange take $b=\sqrt{k(L(k)+H)}$ and $c=ab/(L(k)+H)$. The two image coordinates are

$$
 aX+(H+k)Y+cZ,\, HX-aY+bZ.
$$

Each exchange column gives a range where the construction proves $\nu\ge1.007224$. Here the marked edge only has to have length one, so a different edge may be longer. Both pole heights range independently over $(0,0.67]$.

| Input | [Endpoints](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Core16Band.lean) | [Apex](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Core16Cross.lean) |
| --- | --- | --- |
| $a$ | $[0.48,0.4933]$ | $[0.49,0.5]$ |
| $H$ | $[0.81,0.92]$ | $[0.84,0.8588]$ |
| $x,p$ | $[0.47,0.61]$ | $[0.475,0.56]$ |
| $y,q$ | $[0.16,0.315]$ | $[0.125,0.30]$ |

[Allowing the third image to move](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Core16Slide.lean) gives [eight further ranges](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Core16Bands.lean). Combining the constructions gives the following [central comparison](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Core16.lean).

| Coordinate | Range |
| --- | --- |
| $a$ | $[0.46,0.5]$ |
| $H$ | $[0.84,0.8661]$ |
| $x,p$ | $[0.475,0.56]$ |
| $y,q$ | $[0.2867,0.30]$ |
| $u,v$ | $(0,0.6455]$ |

Throughout this box the four-parameter test succeeds if **$a\le0.4986$ or $H\le0.8588$**. The corner outside these two inequalities occupies $511/52200$ of this particular rectangular box. That fraction applies only to the table above.

### A placement that provably fails

Suppose $0.4997\le a\le0.5003$, $H\ge0.84$, $y\le0.43u$ and $q\le0.43v$. Require both endpoints of the unit edge to map to those endpoints, in either order, and all images to lie in the horizontal equatorial triangle. Under these restrictions [no orthogonal projection with translation](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Core16Block.lean) can reach $1.00722$. On the overlap with the second exchange’s box, [exchanging the apex instead](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Core16Cross.lean) gives at least $1.007224$.

## When edge directions miss a passage

For a chosen triangular opening, the four variables of a planar similarity describe rotation with scale and two translations. At a maximum, [four independent constraints](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Vertex13.lean) can be active simultaneously. As the triangle has only three sides, [two distinct projected points can be taken on the same side](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tri16Tie.lean). This explains the finite search over edge alignments for fixed planes.

Take the five points

$$
 A=(0,0,0),\quad B=(1,0,0),\quad C=(1/2,1/2,0),
$$

$$
 D=(1/2,0,1/2),\qquad E=(1/2,1/2,-1/4).
$$

Use $ABC$ as the opening and look from $E$ towards the midpoint of $AD$. [Lean checks](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tri16Example.lean) that the selected placement inequalities hold up to the exact scale $3\sqrt2/4\approx1.06066017$, giving a lower bound for this solid. An external integer check tried viewing along each pair of vertices, using every vertex triangle as the opening, every projected edge alignment and both relative signs. Those choices failed even at $1.007223825342$. This failure is confined to that family of views and openings.

The [orthogonal frames](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tri16Axes.lean) give a [placement test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tri16Cost.lean) using [signed polynomial comparisons](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tri16Sign.lean). The following counts are verified proposals at $1.00722384$ with boundary contact allowed. The midpoint search includes the original edge directions.

| Sample set | Inputs | Edge views | With midpoints |
| --- | ---: | ---: | ---: |
| Exterior feet from v15 | 5,760 | 5,746 | 5,760 |
| Earlier search from v14 | 7,680 | 3,903 | 5,475 |
| Interior feet from v16 | 7,680 | 5,355 | 5,879 |

The midpoint choices recover all 14 exterior misses. They still miss many nearly symmetric shapes. The general projection search below found strict placements for every v16 sample. All three rows are separate arithmetic checks of individual shapes.

## Stress testing the bounded region

Passage searched eight populations of 960 scalene bipyramids with unequal positive heights and both feet strictly inside the equator. All 7,680 distinct inputs satisfy the numerical bounds of the version 15 window and lie outside the six-coordinate tolerance above. The search did not decide every exclusion up to similarity.

Every input had a strict rational placement at $1.00722384$. Independent optimization methods agreed on 3,360 signed pairs of views in 1,680 revisits, with 11,308,608 four-row systems checked. In 493 revisits one sign could not reach unit scale. The smallest fixed-plane value among 80 finalists was approximately $1.007638108061$. This gives a lower bound on the passage number of that particular shape.

Lean verifies [eighty closed neighborhoods](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Trial16Finals.lean) of the finalists. The smallest coordinate radius is $0.00007$. The [combined test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Trial16.lean) applies throughout these neighborhoods. They contain 1,685 of the sample points. The sample statistics are separate from the formal comparisons.

## Results from version 15

**Version 15.** Call the perpendicular projection of a pole onto the equatorial plane its foot. Even when both feet lie outside the triangle, a large sideways displacement can help the moving copy fit. The new proofs give estimates in terms of the **distance between the poles**, allow unrestricted motion along an edge in several height ranges, and cover a full eight-dimensional region with both feet outside. For an equilateral triangle, they also give the exact comparison and equality condition over a larger range of independent heights and offsets.

## Looking along the line through the poles

Choose three points as the equatorial triangle. Call the other two points the poles. Write $A$ for the longest equatorial side and $D>0$ for the distance between the poles. Assume the hull has full dimension and the [line through the poles](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Chord15Line.lean) meets the closed triangle. The intersection can be beyond either end of the pole segment. There is no bound on the distance of either pole foot from the triangle.

[The first estimate](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Chord15Estimate.lean) is

$$
\nu\ge\frac{D}{(\sqrt3/2)D+A}.
$$

In particular, $D\ge7.89A$ gives $\nu\ge1.00728$ and $D\ge10A$ gives $\nu\ge1.035$. The comparison with Hervay’s number follows in both ranges.

To see why the length of an oblique segment matters, look directly along it. Both poles project to the same point, already inside the projected triangle. [Choose a longest side](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Chord15Plane.lean) of this projected triangle, of length $L$. Its [perpendicular width](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Chord15Width.lean) is at most $\sqrt3 L/2$. For the opening, take a plane containing the pole direction and parallel to that projected side. Convex combinations of the pole segment and the corresponding equatorial edge form a [parallelogram](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Chord15Blend.lean). For a trial scale $t$, the two fractions of this opening needed by the moving image are bounded by $t\sqrt3/2$ and $tA/D$. At the displayed scale these two upper bounds sum to one.

### How far can this opening go?

For a unit equilateral triangle and a perpendicular pole segment of length $D\ge1$, the construction uses a rectangle of side lengths $r$ and $(1-r)D$. Allow all allocations $0\le r\le1$, all planar rotations, both signs and every translation. The [two orthogonal widths](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Chord15Roll.lean) of a unit equilateral triangle sum to at least $1+\sqrt3/2$. The [exact maximum in these rectangles](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Chord15Sharp.lean) is $D/(1+\sqrt3 D/2)$.

For centered poles at equal heights of $3.9$ this maximum is about $1.005802948$, below $s$. The same solid has $\nu\ge1.01$ by [a different fit using both poles](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Pair14.lean). This separates the limit of the rectangle construction from the passage number of the solid.

### A second estimate from area

Now set the longest side to one. Denote the altitude to that side by $H$. Suppose the poles lie on opposite sides of the plane, at positive heights $u,v$, and their segment meets the triangle. Put $T=u+v$. The [projected area](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Chord15Area.lean) is $HT/(2D)$, while the [longest projected side](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Chord15Altitude.lean) has length at least $H$. The [second bound](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Chord15.lean) is therefore

$$
\nu\ge\frac{D}{1+T/H}.
$$

For example, take the unit edge on the first coordinate axis from the origin and the third vertex $(0.5,0.8,0)$. Put the poles at $(-0.7,0.4,-0.4)$ and $(1.7,0.4,0.4)$. Both feet are outside the triangle. The pole segment meets it at $(0.5,0.4,0)$. Here $T=H=0.8$ and $D=\sqrt{6.4}$, giving **$\nu\ge\sqrt{1.6}$**.

## Intermediate heights and unbounded motion along an edge

Take a unit equatorial edge, the third vertex $(a,H,0)$ and poles $(x,y,-u)$ and $(p,q,v)$ with $H,u,v>0$. Here $a$ is arbitrary and the chosen edge need not be longest. The pole line need not meet the triangle. The estimates here apply to the full hull even if one of the five points is redundant.

Let $W$ bound the span of $0,H,y,q$ and let $B\ge |p-x|$. Put $T=u+v$ and $z=BW/T$. [The estimate](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Strip15Height.lean) gives $\nu\ge1/C$ with

$$
C=\frac WT+\max\left(T+\frac z2,\frac T2+z\right).
$$

The formula allows any common displacement of the two feet parallel to the unit edge. To remove the constraint on their separation as well, suppose $\nu<1.0073$. The [width estimate in arbitrary coordinates](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Strip15Thickness.lean) forces $W>0.0086|p-x|$. Thus taking $B=W/0.0086$ gives $\nu\ge\min(1.0073,1/C)$ without restrictions on $x$ or $p$.

The [proved ranges](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Strip15Bands.lean) include the following. Every positive split of $T$ between the two heights is allowed.

| $W$ at most | Range of $T$ | $\lvert p-x\rvert$ at most | $\nu$ at least |
| ---: | --- | ---: | ---: |
| 0.055 | 0.58 to 0.62 | any | 1.0073 |
| 0.05 | 0.445 to 0.72 | any | 1.0073 |
| 0.0425 | 0.30 to 0.81 | any | 1.0073 |
| 0.03 | 0.15 to 0.90 | any | 1.0073 |
| 0.02 | 0.07 to 0.945 | any | 1.0073 |
| 0.125 | 0.30 to 0.70 | 1 | 1.01 |
| 0.16 | 0.30 to 0.70 | 0.5 | 1.01 |
| 0.18 | 0.30 to 0.70 | 0.25 | 1.01 |
| 0.20 | 0.30 to 0.70 | 0 | 1.01 |

### Why the sign matters

Project the host onto the $XZ$ plane. A [parallelogram inside the opening](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Strip15Fit.lean) comes from combining the unit edge with the projected pole segment. To check containment, subtract $(p-x)/T$ times the vertical coordinate from the horizontal one. The parallelogram becomes a rectangle. Test both moving views $(X,Y,Z)\mapsto(Z,\pm Y)$. If the same pole attains the horizontal maximum for both signs, its two shear terms cancel. Otherwise at least one maximum comes from a point of nonpositive height. Applying the same argument to the minima yields [the better of two signs](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Strip15Sign.lean).

The guaranteed scale $1/C$ is [sharp for this construction](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Strip15Sharp.lean) when $B=|p-x|$. The two signs, translation and fraction assigned to each segment may all depend on the shape. Even with $a=1/2$, $H=W$, $x=0$ and $p=B$, the best scale guaranteed over the positive splits and $y,q\in[0,W]$ is exactly $1/C$. Other views can do better.

For [one example](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Strip15.lean), take $a=0.30$, $H=0.16$ and poles $(-0.04,0.16,-0.20)$ and $(0.46,0,0.20)$. Optimizing translation and allocation gives a maximum of **1** for one sign and **5/3** for the other. The passage number of this solid is at least $5/3$.

## Large displacements across the edge

In the same unit-edge coordinates let $F$ bound the span of $0,1,a,x,p$. Suppose $0\le vy+uq\le HT$. This requires only the second coordinate of the crossing to be in $[0,H]$. Using the component of the pole segment perpendicular to the unit edge, [a different pair of views](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Hunt15Fit.lean) gives

$$
\nu\ge \frac{\sqrt{(q-y)^2+T^2}}{(1+|p-x|)F+HT}.
$$

For $H\le0.8661$, the [height-independent criterion](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Hunt15Shear.lean)

$$
(1+|p-x|)F\le0.4837|q-y|
$$

implies $\nu\ge1.008$. With $a,x,p\in[0,1]$, a separation $|q-y|\ge4.14$ suffices. This decreases to $2.28$ when $|p-x|\le0.1$.

### A construction that stops just short

Set $a=0.5$, $H=0.8$ and take poles $(0.5,-0.45,1.156)$ and $(0.5,1.25,-1.156)$. For these views, even after optimizing the mixing fraction and translation, the [exact limit in the resulting rectangle](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Hunt15Sharp.lean) is

$$
\frac{\sqrt{1.7^2+2.312^2}}{2.8496}\approx1.007063765812.
$$

This is below $s$. A [different placement](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Hunt15Camera.lean) gives $\nu\ge1.00722384$ for the same solid and every independent perturbation of its eight free coordinates by up to $0.04$.

### A region with both pole feet outside

The following coordinates vary independently, with the unit edge fixed as before.

| Coordinate | Minimum | Maximum |
| --- | ---: | ---: |
| Third vertex $a$ | 0.48 | 0.49 |
| Third vertex $H$ | 0.79 | 0.81 |
| Upper pole $p$ | 0.475 | 0.495 |
| Upper pole $q$ | −0.09 | −0.07 |
| Upper height $v$ | 0.3 | 1.5 |
| Lower pole $x$ | 0.475 | 0.495 |
| Lower pole $y$ | 0.87 | 0.89 |
| Lower height $u$ | 0.3 | 1.5 |

[All five points are extreme](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Hunt15Pierce.lean). Both feet are strictly outside the triangle, yet the pole segment crosses its interior. Splitting only the two height intervals gives [nineteen closed subregions](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Hunt15Atlas.lean). The [combined result](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Hunt15.lean) proves $\nu\ge1.00722384$ throughout the whole box.

## Independent heights over an equilateral triangle

Return to an equilateral triangle of circumradius one. Let $h,b$ be the positive pole heights on opposite sides, and let $r,t$ be the two lateral distances from the axis through the center. Both lateral directions are free. The [exact comparison and equality condition](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Drift15.lean) hold when all three conditions below are satisfied.

- Each height is positive and at most $1.11765$.
- Both lateral distances are at most $0.5$.
- At least one lateral distance is at most $0.36475$.

The heights may differ by an arbitrarily large factor. If $\nu<1.00722384$ in this family, then both lateral distances are at most **0.00009** and both heights lie between **1.11757 and 1.11765**.

The proof first [reflects the moving image](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Drift15Reflect.lean) when needed, then [exchanges the roles of the poles](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Drift15Broad.lean). Next choose the pole with the smaller score, comparing $h-0.9r$ to $b-0.9t$. Collapse its edge to an equatorial vertex in the moving projection. The two possible host directions are $120$ degrees apart. [One set of inequalities](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Drift15EarlyScore.lean) handles selected heights up to $1.095$ and [a second set](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Drift15Score.lean) handles the higher range. A [local distance comparison](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Drift15Near.lean) gives the exact bound in the remaining neighborhood, where equality forces similarity to Hervay’s candidate.

## What the searches checked

Passage tested 5,760 distinct scalene bipyramids in six populations with exterior pole feet. The trials included crossings within one thousandth of the altitude from the unit edge. All samples admitted strict rational placements at $1.00722384$. For 1,260 revisits, both signs gave 2,520 optimizations for fixed planes. Enumeration of 8,940,672 four-row systems agreed with the independent planar calculation. In 90 revisits one sign failed even to reach unit scale.

A separate check tested the pole estimates on 27,000 inputs, including very large displacements. It found that using the longest original edge can fail. For instance, take the triangle $(0,0),(1,0),(0.5,0.8)$ and poles $(-4.5,0.2,-0.5),(5.5,0.2,0.5)$. The unit side projects to length $1/\sqrt{101}$ in the pole view. Choosing a longest projected edge instead gives both bounds.

A further exact check reconstructed 7,875 parallelogram placements with large common offsets. These are individual arithmetic checks. The continuous region proofs above are independent of the sample records. Version 15 makes no new count of the unresolved global grid boxes.

## Why this coordinate system covers every candidate

Take any full-dimensional solid with exactly five extreme vertices. A [normalized affine dependence](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Radon15.lean) among the five vertices has coefficients whose sum is zero. Each sign must occur at least twice. Otherwise the lone vertex of one sign would be a convex combination of the others.

Choose a sign occurring exactly twice and take those two vertices as the poles. Normalize each side of the relation by its total weight. This gives a common point of the [open pole segment and the closed equatorial triangle](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Radon15Cross.lean). A zero coefficient allows the crossing to lie on an edge. This includes quadrangular pyramids.

After [choosing a longest equatorial edge](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Radon15Base.lean), a [change of coordinates](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Radon15Chart.lean) brings the five points to

$$
(0,0,0),\quad (1,0,0),\quad (a,H,0),\quad (x,y,-u),\quad (p,q,v).
$$

Here $H,u,v>0$, $0\le a\le1$, $a^2+H^2\le1$ and $(1-a)^2+H^2\le1$. Only the crossing must lie in the closed triangle. Neither pole foot has to be inside. Let $T=u+v$ and $D=\sqrt{(p-x)^2+(q-y)^2+T^2}$.

Every exception to the proposed lower bound has a representative satisfying

$$
 0.0086\max(1,D)<\min(H,T),\qquad H\le0.8661,
$$

$$
 D<7.89,\qquad D<s(1+T/H).
$$

The [lower estimates](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Radon15Bounds.lean) use thickness in two directions. The span normal to the equator is $T$. In a direction perpendicular to both the unit edge and the pole line, the span is at most $H$. The upper estimates follow from the two pole bounds. The crossing also gives $-D\le x,p\le 1+D$ and $-D\le y,q\le H+D$.

[The theorem `window_iff`](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage15.lean) makes the full comparison at the exact contact value equivalent to solving the four-parameter test on the remaining part of this bounded region. It still has eight shape coordinates. The four continuous parameters describe the two views for a fixed shape.

## The version 15 comparison

[The version 15 proof](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage15.lean) adds the new sufficient conditions to the earlier exclusions. Within this union, the theorem `local_result` gives the bound $s$ and the equality condition. For full-dimensional members, `disk_solution` supplies solutions to the four-parameter test. By `counterexample_iff`, failure would require a global minimizer outside the proved regions even up to similarity. The open step is to rule out every such shape.

## Results from version 14

[Version 14](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-44052437e8fd) established the following comparisons for independent vertex movements, laterally displaced poles and scalene equators.

## Moving all five vertices

The [centered family in version 13](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Shape13All.lean) has an equilateral triangle of circumradius one and two poles on the perpendicular through its center. Write the vertices as

$$
 (-\sqrt3/2,-1/2,0),\quad (\sqrt3/2,-1/2,0),\quad (0,1,0),
$$

$$
 (0,0,-h),\qquad (0,0,b),\qquad h,b>0.
$$

Now move each vertex independently by Euclidean distance at most **0.000000076**. The triangle may become scalene and the poles may move off the axis in different directions. For every resulting full-dimensional hull $Q$, [Lean proves](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tube14.lean) that $\nu(Q)\ge s$. Equality requires $Q$ to be similar to Hervay’s candidate.

Here $s$ denotes the exact contact scale. There is no bound on the ratio of the reference heights. The tolerance is measured in units of the original equatorial circumradius.

Relabel the reference poles so $h\le b$. The [transfer proof](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tube14Transfer.lean) gives larger tolerances in several ranges. Each row gives a sufficient condition, so when rows overlap the larger applicable tolerance may be used.

| Reference heights | Distance allowed per vertex |
| --- | ---: |
| All $0<h\le b$ | 0.000000076 |
| $h+b\le0.17$ | 0.00001 |
| $1.11727\le h\le1.11773$ and $b-h\le0.0001$ | 0.00001 |
| $h\ge1.11773$ | 0.00000019 |
| $h\ge1.13$ | 0.0000165 |
| $b\ge1.26$ | 0.0000125 |
| $b\ge1.5$ | 0.00004 |
| $b\ge3$ | 0.00014 |

### How the clearance is preserved

Suppose the reference hull contains a ball of radius $r$ centered at $z$. If every vertex moves by less than $tr$ with $0<t<1$, [the perturbed hull](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Perturb5.lean) lies between copies of the original scaled about $z$ by $1-t$ and $1+t$. To preserve strict passage at $s$, a sufficient lower bound for the reference passage number is any number greater than $s(1+t)/(1-t)$.

The proof combines [interior balls](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tube14Ball.lean) with [bounds adapted to the height range](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tube14Rates.lean). Across the bounded ranges, 1,093 [camera certificates](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tube14Board.lean) supply [the needed reference estimates](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tube14Profile.lean). For very small total height, a [direct projected rectangle](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tube14Flat.lean) works even after the movements. Close to the proposed minimizer, there need not be spare clearance in the reference shape. A [direct comparison of squared distances](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Tube14Center.lean) gives the larger tolerance in the central range and preserves the equality condition.

## Two poles free to move sideways

Keep the equatorial triangle exactly equilateral with circumradius one. Write the poles as $(x,y,-h)$ and $(u,v,b)$, and let

$$
 a=\max\{\sqrt{x^2+y^2},\sqrt{u^2+v^2}\}.
$$

For **every pair of lateral displacements with $a\le0.18$**, [the proposed bound and equality condition hold](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Offset14.lean) when both heights lie independently in $[1.117609,1.117614]$. The four lateral coordinates have no alignment requirement.

The same conclusion holds for $1.095\le h,b\le1.1177$ when $|h-b|\le0.04a$. A further case covers heights in $[1.11759,1.11763]$ with difference at most $0.0000056$. In the range with $|h-b|\le0.04a$ and $0.00002\le a\le0.18$, the passage number stays strictly above $s$ after [independent additional movements](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Offset14Stable.lean) of up to $0.0000000017$ per vertex.

### Collapsing an edge in the moving shadow

Use the pole with the larger displacement first. By symmetries of the equatorial triangle it can be written $(X,-Y,-h)$ with $X\ge0$ and $Y\ge a/2$. Put $W=\sqrt{h^2+(1+Y)^2}$. Before normalization, use the rows

$$
 \left(0,\frac hW,-\frac{1+Y}W\right),
 \qquad
 \pm\left(1,\frac{X(1+Y)}{W^2},\frac{Xh}{W^2}\right).
$$

Both rows annihilate the difference between the first pole and $(0,1,0)$. The first row has unit length, and the perpendicular second row has length at least one. A [choice among three host directions](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Offset14Host.lean) controls the pole positions in the opening. The proof [bounds the other projected points](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Offset14Margins.lean) and [normalizes the second row](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Offset14Chart.lean) by shortening the image toward a segment in the host shadow.

For an explicit [test of that choice](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Offset14Test.lean), take pole coordinates $(0,-0.05,-1.11761)$ and $(0,0.05,1.117612)$. The first host direction fails for both signs of the displayed moving rows, at every scale at least one and for every translation. Changing the host direction gives a fit at $1.00722384$.

## A scalene triangle with a common pole foot

Change the normalization for this family. Set one equatorial side to length one and take the vertices

$$
 (0,0,0),\quad(1,0,0),\quad(c,H,0),
$$

$$
 (x,y,-u),\qquad(x,y,v).
$$

Assume $H,u,v>0$, $0\le c,x\le1$ and $0\le y\le H$. The common foot $(x,y)$ can be outside the triangle. With no restriction on the ratio of pole heights, the [all-heights estimate](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Scalene14.lean) gives

$$
 \nu\ge\frac{\sqrt{4/5}}{4/5+H}.
$$

For $H\le0.088$ this gives $\nu\ge1.00723$. If $x$ and $y/H$ are in $[1/3,2/3]$ and $u/2\le v\le2u$, then $H\le0.154$ gives $\nu\ge1.0073$.

The [moving projection](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Scalene14Cross.lean) uses a pair of perpendicular segments. The width constant $\sqrt{4/5}$ is [sharp for this two-segment estimate](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Scalene14Sharp.lean). The proof uses [different openings](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Scalene14Host.lean) for short, intermediate and tall poles. The [perturbation result](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Scalene14Stable.lean) allows the two feet to separate. For instance, when $H\le0.088$, moving each of the five vertices independently by up to $0.0000007\min(H,u+v)$ preserves $\nu\ge1.007224$.

## Any equatorial triangle with independent pole feet

Keep the same equatorial coordinates, now choosing a **longest equatorial side** as the unit segment. The poles have heights $u,v>0$ on opposite sides. Their perpendicular feet may lie independently anywhere in the closed triangle, including on its edges. Put $B=\max(u,v)$ and $T=u+v$.

| Sufficient condition | Lower bound for $\nu$ |
| --- | ---: |
| $B\ge3.1$ | 1.0073 |
| $B\ge4$ | 1.03 |
| $u,v\ge3$ | 1.01 |
| $T\le H/8$ | 1.008 |
| $H\le0.10$ and $0.30\le T\le0.70$ | 1.01 |

In the first two rows the shorter pole can be arbitrarily short. Projecting the moving copy onto the equatorial plane gives exactly the triangle. In the host, use the projection onto the plane through the unit edge perpendicular to the equator. The taller pole and the two endpoints give a triangle in this opening. [Take the farther endpoint as origin](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Oblique14Reach.lean) and [turn the moving edge](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Oblique14.lean) parallel to the segment from that origin to the projected pole. For $B\ge3$, this [gives $\nu\ge r$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Oblique14All.lean) whenever $r\ge1$ and

$$
 r(0.5B+0.8661B^2)\le B^2+0.3365.
$$

For the third row, label the unit edge so $c\le1/2$. [Use both poles](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Pair14Gate.lean) in the host projection. Depending on their positions along the edge, one can [place the moving triangle directly](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Pair14Aperture.lean) or [turn it](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Pair14Turn.lean). [Convexity then includes both feet](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Pair14.lean).

For the last two rows, view the moving copy along the unit edge. Its two perpendicular spans are at most $H$ and $T$. [Fitting the resulting rectangle](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Oblique14Span.lean) into the equator or into the taller pole’s projected triangle gives

$$
 \nu\ge\max\left\{\frac{1}{H+T/H},\frac{1}{T+H/B}\right\}.
$$

### Where the single triangle fails

Take $c=0.5$, $H=0.866$ and poles $(0.42,0.26,-3)$ and $(0.5,0.21,3)$. Use the upper pole’s projected triangle with vertices $(0,0),(1,0),(0.5,3)$. Send the moving point $(x,y,z)$ to

$$
 \frac{(0.5x+3y,\ 3x-0.5y)}{\sqrt{9.25}}.
$$

With this orientation fixed, [optimizing the translation and allowing boundary contact](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Oblique14Sharp.lean) gives the exact maximum scale

$$
 \frac{3\sqrt{9.25}}{9.0775}\approx1.005138397.
$$

This falls below $s$. Using both poles gives $\nu\ge1.01$ for the very same solid.

## Why testing the endpoints can fail

A finite check for each fixed pair of projection planes does not imply that the shapes accepted by those planes form a convex set. Consider the scalene example

$$
 (0,0,0),\quad(1,0,0),\quad(0.51,0.85,0),
$$

$$
 (0.49,0.28,0.65),\qquad(t,0.29,-0.68).
$$

Fix the projection planes given by the host and moving quaternions $(-15,-10,1,2)$ and $(-7,-4,-4,15)$ in scalar-first order. Optimize over **every planar rotation, translation and enlargement** separately for each relative handedness, allowing boundary contact. [Lean verifies the six exact maxima](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Search14Sharp.lean). Their rounded values are

| Last pole coordinate $t$ | Positive sign | Negative sign |
| --- | ---: | ---: |
| [0.49](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Search14Example.lean) | 1.007269474 | 0.995877094 |
| [0.50](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Search14Side50.lean) | 1.003884388 | 1.003812368 |
| [0.51](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Search14Side51.lean) | 0.999501202 | 1.011976477 |

At the two endpoints opposite choices of sign clear the conjectured scale. At the midpoint even the better choice falls below $1.004$. The [nonconvexity result](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Search14All.lean) holds for this fixed pair of planes at every requested scale from $1.004$ through $1.00726$.

**The midpoint itself passes.** A different pair of views covers a [closed eight-dimensional box](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Search14Region.lean) at $1.00722384$. The first two vertices stay fixed. The third vertex’s two horizontal coordinates and the first pole’s three coordinates can each move by $0.002$ in either direction. The final pole satisfies $0.488\le t\le0.512$, and each of its other coordinates can move by $0.002$. Throughout this region the triangle is scalene and both poles are displaced from its circumcenter axis.

### Checking the optimization

For an upper bound, [three supporting inequalities](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Search14Dual.lean) with normals summing to zero eliminate the two translation coordinates. The resulting inequalities restrict the planar rotation and scale. A [finite angular check](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Search14Fan.lean) bounds the maximum squared scale. The [matching placements](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Search14Placement.lean) are [checked in the original views](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Search14Bridge.lean).

Passage tested 7,680 distinct configurations in eight targeted populations, including sheared, unequal-height and obtuse examples. All had strict rational placements at $1.00722384$. In 1,680 follow-up trials, the two handedness choices gave 3,360 optimizations for fixed planes. An independent enumeration of 13,145,374 four-row systems matched every one of those optima. In 243 trials one sign failed at unit scale while the other exceeded the test scale.

These are external checks on selected examples. They give no frequency estimate or extra global coverage. The [version 13 remainder](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-cb26a6db3e2d) is unchanged.

## Version 14 and the four-parameter test

[The version 14 proof](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage14.lean) defines a region with seven cases, including the eight-dimensional box above. The theorem `local_result` gives $\nu\ge s$ throughout this region, with equality only for a solid similar to Hervay’s candidate. For each full-dimensional member, `disk_solution` gives a solution to the [four-parameter test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage13.lean). It consists of two points in closed disks describing the projection planes, one sign and four independent tight constraints.

For any search plan and trace, `counterexample_iff` gives an equivalent condition for failure of the conjectured comparison. A surviving box must contain a screened grid point with a nearby normalized global minimizer that meets the earlier exclusions, lies outside this region even up to similarity and has no solution to the four-parameter test. It remains to rule out such a minimizer.

## Earlier proofs and the grid correction

The following sections summarize [version 13](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage13.lean). The factor of 10,000 refers to the change in the uniform excess between versions 12 and 13. The new geometric results do not change the counts in that version’s replacement search.

### Correction to the earlier grid reports

**I withdraw the coverage and remainder counts from the second sweep in version 11 and the version 12 search that used its output.** The earlier first sweep of version 11 left 138,947,734 boxes. That is the point from which the corrected search starts.

The error was in an external program bounding a linear function on the moving copy. Normalize the endpoints of a diameter to $(0,0,0)$ and $(1,0,0)$ and write the third point as $(a,h,0)$. In direction $(x,y,z)$ its contribution is $xa+yh$. The program omitted $xa$. An underestimate can make an invalid placement appear to fit. In [one explicit example](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Correction13.lean), the incomplete rule accepts an orientation that fails even at scale one for every translation. Lean verifies a different placement for the same five-vertex input at $1.00722384$.

I rechecked the recorded orientations using all three coordinates of every moving point. For the triangle tests the audit gives the following counts.

| External test | Rechecked | Failed |
| --- | ---: | ---: |
| Version 11, second sweep | 55,206,950 | 41,610,626 |
| Version 12, quarters | 771,371,157 | 642,198,296 |
| Version 12, eighths | 702,096,385 | 599,432,880 |

The corrected rule accepted 13,596,324 tests from version 11, 129,172,861 quarter tests and 102,663,505 eighth tests. In version 12, 1,241,631,176 of 1,473,467,542 recorded triangle tests failed. A failed test means the proposed certificate did not justify dropping that box. Another orientation or a finer partition may succeed. These counts refer to tests, whose boxes differ in size. The corrected test cannot recover regions omitted earlier in the traversal.

The error does **not** affect the [version 12 uniform bound](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Uniform12.lean), the [real regions proved in Lean](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Bulk12.lean) or the [128 earlier box proofs](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Twin11.lean). Their statements and proofs do not rely on the removed counts. Historical releases retain their original wording. This correction supersedes their affected numerical claims.

## A width bound in every direction

Normalize the diameter to one. Choose the point farthest from its line, at distance $h$. The projection onto the plane of those three points contains a triangle of base one and height $h$.

Suppose a slab of thickness $kh$ contains the solid. Its normal can point **in any direction**. Use that normal as the vertical coordinate of the moving shadow. Its span is at most $kh$. A horizontal coordinate perpendicular to both the normal and the diameter has span at most $2h$.

A second choice is to project the points onto the plane perpendicular to the slab normal, [normalize a longest projected chord](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Width.lean) and apply the earlier [five-direction estimate](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Shape12Width.lean). The projected diameter is at most one. Undoing the normalization therefore gives a [horizontal span](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Frame.lean) of at most $0.9510566$.

A rectangle of height $\alpha h$ and width $1-\alpha$ fits in the original triangle for $0\le\alpha\le1$. Choosing the smaller horizontal span yields the [all-direction inequality](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Slab.lean)

$$
\nu(K)\ge \frac{1}{\min(2h,0.9510566)+k}.
$$

If $\nu(K)<1.0073$, the earlier [thickness estimate](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Shape12Slab.lean) gives $h>1/113$. Substituting in the inequality shows that **every directional span exceeds $0.0086$**. For $h\le0.3$, one checks the endpoints of the concave quadratic $h(1-2.0146h)$. For larger $h$ the second span bound suffices.

## One center with many sets of weights

Choose an affine dependence among the five points $P_i$ with coefficients $r_i$ satisfying

$$
\sum_i r_i=0,\qquad \sum_i r_iP_i=0,\qquad \sum_i |r_i|=1.
$$

Each $|r_i|\le1/2$. Take a center with weights $b_i=(1-|r_i|)/4$. Given any supporting plane, choose a furthest point $P_j$. The weights $b_i+\varepsilon r_i/4$ represent the same center for either sign $\varepsilon$. They stay nonnegative. Pick the sign giving $P_j$ weight $1/4$.

The center is therefore at least a quarter of the directional span from each supporting plane. This proves [the ball of radius $1/468$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Flex.lean). A second estimate applies to a prescribed center. If each weight is at least $117d$ for $d>0$, then $117\cdot0.0086>1$ gives a [ball of radius $d$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Ball.lean).

## A larger affine step

For three or four coplanar active points there are at most six connecting segments. Suppose the other points can move at most $1.01$ along a common transverse direction to centers of balls of radius $\delta$ in the hull. For $0<\delta\le1/500$, [seven adjustments](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Axes.lean) suffice. Each segment can rule out at most one of them. The [chord selection](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Choose.lean) and [affine map](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Map.lean) use the surviving direction.

The new step coefficient is $0.49$. The [signed energy estimate](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Energy.lean) writes the remainder as a sum of squares with nonnegative coefficients. This [expansion on a plane](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Pass.lean) gives the [passage bound](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Gain.lean)

$$
\nu(K)>1+\frac{\delta^2}{615}.
$$

A first choice of weights gives [strict passage at $1+10^{-25}$](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Uniform.lean). The [stronger argument](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Stronger.lean) uses the threshold $\rho=16/10^{10}$ and two choices of center.

- **Every $|r_i|\ge\rho$.** Choose the sign so two coefficients are positive. The segment joining their vertices crosses the opposite triangle at $O$. Move $O$ one percent toward the midpoint of the segment. Give each endpoint weight $0.005$ and each triangle vertex weight $1.98|r_i|$. The center stays on the same line, and all weights are at least $1.98\rho$. Use $\delta=1.98\rho/117$.
- **Some $|r_i|<\rho$.** Another coefficient has magnitude at least $0.2499$. Flatten one point into the plane of three others. At least $0.99/468$ of radius remains, so take $\delta=1/500$. The transfer back costs a factor of at most $1+4.02\rho$.

The [two inequalities](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Broad13Pivot.lean) both give the guaranteed excess $10^{-24}$, independently of the grid.

## Four continuous parameters for the two views

For a fixed solid, choose its two projection planes. A [closed unit disk](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Disk13.lean) describes each plane using an upper-hemisphere normal

$$
(x,y,\sqrt{1-x^2-y^2}).
$$

Once the planes are fixed, [two relative signs](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Pair13.lean) account for handedness. Let $H_i$ be the host points and $Q_j$ the moving points after selecting the sign. The remaining scale, planar rotation and translation can be combined in the map

$$
(X,Y)\longmapsto (pX+qY+u,\ pY-qX+v).
$$

Its squared scale is $p^2+q^2$. For each ordered host pair take a perpendicular $n$ to its difference. For each moving vertex the transformed point must have scalar product with $n$ at most $\max_i n\cdot H_i$. The [polygon test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Panel13.lean) shows that these inequalities suffice even when some projected points coincide or are collinear.

For five vertices the formula produces at most 125 rows, including repetitions and zero rows. The [feasible set](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sim13.lean) in $(p,q,u,v)$ is a bounded polytope. From any feasible point the [active-constraint argument](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Vertex13.lean) can reach a vertex without decreasing squared scale. At that vertex [four independent tight rows](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/FourContacts.lean) determine all four unknowns. The four contacts need not involve four different moving vertices. Solve the nonsingular systems and check each answer against every row.

The [exact criterion](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/AllViews13.lean) states that $\nu(K)>s$ for $s>0$ precisely when some two disk points, relative sign and valid four-row choice give squared scale greater than $s^2$. The [compactness proof](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/ContactLimit13.lean) shows that a placement with boundary contact exists at the supremum. So for every $s>0$ the [weak comparison](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Optimal13.lean) $\nu(K)\ge s$ also reduces to one pair of disk points, one sign and one valid four-row choice, with squared scale at least $s^2$. This includes the exact proposed scale itself.

This reduces the search over placements for one solid to four continuous coordinates and finite choices. The two disks still range continuously, and the shapes in the conjecture also vary. For earlier work on planar similarity and polygon containment see [Timothy M. Chan and Isaac M. Hair, SoCG 2024](https://doi.org/10.4230/LIPIcs.SoCG.2024.34).

## Independent pole heights

Take an equilateral triangle of circumradius one. Place the two poles on its central perpendicular on opposite sides at heights $h,b>0$. [The comparison for this family](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Shape13All.lean) allows the heights to vary independently. It gives $\nu\ge s$ at Hervay’s proposed value for the entire positive quadrant and shows that equality requires similarity to the proposed bipyramid. The [height ranges](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Shape13Range.lean) and [certified subdivisions](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Shape13Join.lean) meet without a gap. Identifying the value at the candidate also uses [Hervay’s separate upper certificate](https://github.com/bence-hervay/nopert-nieuwland-lean/blob/6e5b9fbf5f24845b10e50ae981332e99f04acc06/Polyhedra/Other/LowestNuTriangularBipyramid/Result.lean). Solids with an arbitrary equator or displaced poles still require a global argument.

After interchanging poles if needed, let $h\le b$. A projection along an edge makes one equatorial point coincide with the lower pole. A small rotation uses the extra height of the taller pole. The proof checks 105 polynomial coefficients, uses 1,042 exact camera certificates in thirteen regions and handles $b\ge15$ by fitting a rectangle into a triangle. For example, $1\le h\le1.25$ and $h+0.01\le b\le1.26$ give $\nu\ge1.0073$.

## Version 13 replacement search

The corrected search starts from all **138,947,734 boxes** left by the first version 11 sweep. It checks all coordinates of each moving vertex. The independent integer replay removed **57.98285%** of those input tuples and closed 32,911,345 whole parent boxes.

| Disposition | Share of incoming tuples |
| --- | ---: |
| Projection certificates | 57.35307% |
| Geometric exclusions | 0.62952% |
| Thin regions | 0.00026% |
| Still open | 42.01715% |

Subdivision and merging left **708,531,160 rectangles** containing **0.08610556%** of the original raw lattice. A single parent can leave several smaller rectangles. This grid contains geometrically impossible tuples. Its retained share gives no estimate of the fraction of the proof left.

A [two-apex test](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sweep13.lean) permits a three-dimensional moving frame. The [sixty sample regions](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Sweep13Samples.lean) have separate Lean proofs on continuous boxes. The large search counts require external integer verification. A complete global certificate is still missing.

## Earlier results and versions

The [attainment proof](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/GlobalFive.lean) excludes collapse to a line, flattening and loss of a vertex. The [tetrahedron comparison](https://devsingh05.github.io/math/results/tetrahedron-nieuwland/) and a [shallow cap](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/CapFamily.lean) supply the upper bound. Every [square-base pyramid](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/SlantAll.lean) has passage number at least $1.00723$.

The [rational covering criterion](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/RationalCover.lean) gives a finite certificate formulation for the sharp bound with rigidity. Later proofs allow [varying rotations](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/MovingSpin.lean), [moving sight lines](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/SheetSound.lean) and [all rolls for a triangular opening](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/RollGeometry.lean). The [version 12 geometric results](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage12.lean) include [displaced poles](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Ana12Near.lean). The revision history on [entry 74](https://devsingh05.github.io/math/results/five-vertex-nieuwland/) retains the dated releases and their archived proof downloads.

## Reproducing the proof

Download the [proof bundle](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Proof.zip) and follow the instructions in `Lean/README.md`. The [entry point](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Lean/Passage23.lean) brings together 1744 project modules. See the [verification record](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Verification.txt), [axiom audit](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Audit/Lean.txt) and [kernel replay](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/Audit/Replay.txt). The proof of the uniform bound is independent of the numerical searches. The numerical checks on the targeted populations are separate from the Lean proofs. The [version 13 archive](https://devsingh05.github.io/math/five-vertex-nieuwland/v13/Proof.zip) contains the earlier grid guide. The two withdrawn decision streams are used only to reproduce the correction. No journal peer review is recorded.

The proof uses Bence Hervay’s definitions and exact contact data, and the qualitative passage theorem of [Tom Murphy VII and the Noperts contributors](https://github.com/tom7/noperts/blob/df575cc1ba80616d9adc09bfce7f7c2aaedfc0c6/proof/Minimality/FewVertices.lean). The archive gives the full source credits and license texts. [Related work](Prior-work.md) · [Checksums](https://github.com/DevSingh05/math/blob/38f62a168866e400c1a1479803a63bee2d5abdaa/five-vertex-nieuwland/v27/SHA256SUMS)
