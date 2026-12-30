# Perturbing every centered equilateral bipyramid

Write $s$ for the proposed contact scale, and $t>0$ for the height parameter. Set the distance between poles to one. Let $C(t)$ have poles $(0,0,0)$ and $(1,0,0)$ and a centered equilateral triangle of circumradius $1/(\sqrt2\,t)$ in the plane $x=1/2$. Compare labeled configurations using the maximum of the five Euclidean displacement lengths.

For **every** $t>0$, the lower bound $s$ holds on the closed ball of radius $1.7\cdot10^{-8}$ around $C(t)$ among full-dimensional hulls of five points. Equality forces similarity to the proposed bipyramid. The height-dependent theorem gives considerably larger radii in many regions. See [Cone9.lean](Cone9.lean). The global result for arbitrary five-point shapes is still open.

## Moving projections and transfer

A [ball about the midpoint](Cone9Ball.lean) inside $C(t)$ has radius
$$
 b(t)=\frac{1}{2\sqrt{1+2t^2}}.
$$
The proof gives five nonnegative weights for each point of the ball. For relative displacement $g$ strictly between zero and one, a perturbation of size less than $g b(t)$ traps the new hull between two copies of the original, with respective factors $1-g$ and $1+g$. A [passage comparison](Cone9Projection.lean) then gives the lower bound $1.007223825343>s$ whenever the center admits a witness at $r$ satisfying
$$
 1.007223825343(1+g)<r(1-g).
$$

The [height table](Cone9Table.lean) composes 96 interval certificates over $[0,1.58023]$ and $[1.58085,10]$. Within each piece the search interpolates quaternions and translations between the endpoints. Clearing positive denominators leaves signed areas given by homogeneous polynomials of degree ten. The kernel checks every coefficient strictly positive for the chosen triangles. The [piecewise bounds](Cone9Profile.lean) combine these data with the earlier result above height 10. For example, $1.595<t\le1.8$ gives $g=0.00027$, and $2.2<t\le4$ gives $g=0.0125$.

The inradius tends to zero as $t$ grows. For $t\ge200$, [the long-axis argument](Cone9Tail.lean) gives a stronger sufficient condition. If the three remaining vertices are each within $0.500014$ pole distances of both poles and the hull has interior, the passage number is at least $1.0073$. The argument applies to perturbations of size up to $2\cdot10^{-7}$ throughout this tail.

## Near the candidate

The [moving reference height](Cone9Pivot.lean) allows the six mixed distances to be tested at a nearby height instead of the candidate height. The first seven chart coordinates are independent of this reference shift. The actual pole distance determines the last coordinate after subtracting the contribution from the transverse tilt.

The [center estimates](Cone9Center.lean) cover displacements up to $0.000021$ whenever $|t-\theta|\le0.00043$. With poles fixed, $|t-\theta|\le0.00049$ suffices. Equivalently, a useful inner region is obtained by multiplying the ideal equatorial radius by $1+\delta$ and allowing all eight chart coordinates to vary independently by $0.000012$ for $|\delta|\le0.000309$. For arbitrary perturbations of all five vertices by $0.000021$, the stated radius multiplier range is $|\delta|\le0.00027$.

## Negative controls

Run `python3 -B Cone9Audit.py PATH_TO_LEAN_SOURCES` to check the 15,840 determinant coefficients and test the scale numerator of every retained piece independently. Lean also checks two boundary cases. On the intervals adjacent to the central region, numerators 1,007,224,039,260 and 1,007,241,039,545 succeed with denominator $10^{12}$. The next integer fails in each case with the same frames, translations and triangles. These failures concern the specified certificate and give no geometric upper bound.
