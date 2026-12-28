# Two ties and a change of symmetry

Dev Pratap Singh · Guide to Section 14 of the [seventh edition](Inner-Area.pdf) · 28 December 2026

Normalize the diameter to one and prescribe the circumradius $R$. Each minimizer of the Cheeger constant touches its circumcircle at exactly three points when $1/2<R\le 1/\sqrt3$. The table in Theorem 1.3 classifies these triangles up to isometry.

## Equilateral to isosceles

Compare the two inner areas at the depth where the equilateral model has area $\pi t^2$. On this curve the excess of the isosceles area over $\pi t^2$ has derivative greater than $0.006$ with respect to $R$ on the first comparison interval. The derivative estimate uses both branches of the equilateral area formula. [FirstTie.py](FirstTie.py) checks the geometry, the derivative bounds on eight radius intervals and the signs on either side. The two areas agree at just one radius $R_f$.

$$0.564232615414029642788465<R_f<0.564232615414029642788466.$$

## Isosceles to scalene

The unit chord stays fixed in length. At $R_s$ the isosceles triangle still wins alone. The other two lengths separate above it. [Switch.py](Switch.py) tests two rational pairs of radius and depth. The argument in Section 14.2 compares the movement of the three disk centers with the change in their common radius to place the switch between the two tests.

$$0.56767042347278<R_s<0.56767042347280.$$

## Scalene to two unit sides

At the optimal depth, let $D(R,x)$ be the area for the triangle with two unit sides minus that for a competitor at angular distance $x$ from it. The range of distances in this comparison shrinks with $R$. In Section 14.3 we prove

$$D(R_2,x)-D(R_1,x)>0.06x(R_2-R_1)$$

when $0.5682\le R_1<R_2\le0.5683$ and $0<x\le H(R_2)-h_0$. Every competing scalene optimum has an angle in this range at its own radius. If the two-unit triangle wins at the smaller radius it therefore beats every possible scalene winner at the larger one. This proves uniqueness of the last tie, whose existence was proved in the [third edition supplement](https://github.com/DevSingh05/math/blob/a971cc7169d5a84b1fa726adcdfb8b5a0df798f3/sharp-inner-area/v3/Transitions.md).

$$0.568263983087344326205567<R_c<0.568263983087344326205568.$$

[SingleCrossing.py](SingleCrossing.py) certifies the angular comparison, including feasibility at intermediate angles. [TieBrackets.py](TieBrackets.py) encloses both ties and the corresponding depths. At the last tie the scalene candidate moves with depth, so the certificate checks the sign over a depth interval.

For the definitions, proofs and exact arithmetic see [the paper](Inner-Area.pdf).
