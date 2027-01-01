# A uniform excess for five points

[Uniform12.lean](Uniform12.lean) proves strict passage at $1+10^{-28}$ for every full-dimensional hull of five points in the original coordinate-matrix definition. No large search record is needed. [Passage12.lean](Passage12.lean) treats the separate question of identifying the sharp minimum.

## Width and inradius

Suppose the passage number is below $1.0073$. Use diameter one and points $(0,0,0)$, $(1,0,0)$ and $(a,h,0)$, with $h$ maximal among distances to this diameter line. The [planar width argument](Shape12Width.lean) and [orthogonal projections](Shape12Slab.lean) imply $h>1/113$ and the existence of a fourth point $(b,u,z)$ with $|z|\ge1/233$. The planar extremal width for five points is classical. See A. Bezdek and F. Fodor, *On convex polygons of maximal width* (2000), discussed in [Bingane's account of the width bounds](https://arxiv.org/pdf/2010.02490). Here five fixed rational directions suffice for the numerical inequality with the chosen diameter.

Move a point by $(p,q,r)$ of norm at most $d$. In barycentric coordinates on these four points the displacements are $-(i+j+k),i,j,k$, where
$$
 k=r/z,\quad j=(qz-ur)/(hz),\quad i=p-aj-bk.
$$
Since $u^2+z^2\le h^2$, Cauchy–Schwarz gives $|j|,|k|\le233d$. The first two weights need reserves of at most $[1+233(1-a)+233(1-b)]d$ and $[1+233a+233b]d$. All four reserves add to $934d$, and none exceeds $467d$. Choosing these weights at $d=1/934$ gives an interior ball. Any five weights summing to one and bounded below by $467d$ give a ball of radius $d$ at their barycenter. See the [calculation](Chord12Ball.lean) and [change of coordinates](Chord12Orient.lean).

## An affine contraction onto a plane

Use the planar waist construction of [Tom Murphy VII and contributors](https://github.com/tom7/noperts/blob/df575cc1ba80616d9adc09bfce7f7c2aaedfc0c6/proof/Minimality/FewVertices.lean), developed quantitatively in the earlier [affine construction](Swivel.md). In the oriented frame the active vertices have third coordinate zero. For the others a common direction $g=(p,q,1)$ lets a point on each line through those vertices lie at the center of a closed ball of radius $m$ in the hull, with movement at most $1.01$. Assume $0<m\le0.001$.

For at most four active vertices, [seven trials](Shape12Axes.lean) yield $G=(a,b,1)$ with controlled displacement. Put $X=(-b,a,0)$, $Y=(a,b,0)$, $k=a^2+b^2$, $\eta=k/(1+k)$ and $r=m/(15\sqrt{\eta})$. Each active difference has absolute $X$ and $Y$ scores each at least $r$ times the other. The new lines through the remaining vertices still cross the interior since $0.98\cdot1.01<1$.

Take a chord from $z$ to $z+w$ between extrema of the $X$ score. Write $L=X\cdot w>0$ and $H=Y\cdot w$. Choose $\gamma$ of absolute value $r$ with $\gamma H>0$. The chord endpoints remain extremal for $F(v)=(X-\gamma Y)\cdot v$ and $|H|\ge rL$. Define
$$
 t=\frac{\gamma\eta}{3H},\quad u=tL,\quad M=t(L-\gamma H).
$$
Then $0\le M\le u\le\eta/3$. First project along $G$ onto the active plane. Send a projected point $v$ to
$$
 (1-M)v + tF(v-z)w + Mz .
$$
On an active vertex the weight $tF(v-z)$ lies in $[0,M]$, giving a convex combination of that vertex and the two chord endpoints. Separation by linear functionals extends the inclusion to all vertices. See [chord selection](Chord12Choose.lean) and [the affine map](Chord12Map.lean).

## A signed estimate

On the plane perpendicular to $G$, let $x,y$ be the $X,Y$ scores after projection along $G$. The original squared norm multiplied by $k$ is $x^2+y^2/(1+k)$. Write $g_0=\gamma^2\eta/3$. The sum of squares of the output scores of the linear part is
$$
 ((1+g_0)x-u\gamma y)^2 + (\gamma\eta x/3+(1-u)y)^2.
$$
Subtract $(1+g_0)x^2+(1-2\eta/3)y^2$. The remainder is
$$
 (g_0x-u\gamma y)^2+(\gamma\eta x/3-uy)^2+
 (\eta/3-u)(\gamma x+y)^2+u(\gamma x)^2+(\eta/3-u)y^2.
$$
Every term is nonnegative. Since $\gamma^2\eta=m^2/225$ and $k\ge m^2/4$, the [comparison](Chord12Energy.lean) yields an expansion strictly larger than $1+m^2/1360$ on that plane. The [affine frame theorem](Chord12Pass.lean) gives the desired passage number. The [combined statement](Chord12Gain.lean) applies for the prescribed clearance.

## Two exhaustive cases

Normalize a nonzero affine dependence so its absolute coefficients sum to one. Write $\rho=18/10^{11}$. The four-vertex result rules out a redundant point in the low regime.

- If all absolute coefficients are at least $\rho$, two vertices span a segment crossing the opposite triangle. The absolute coefficients give the intersection point as a barycenter of all five vertices. The ball estimate allows $m=\rho/467$, giving an excess of $81/741502600000000000000000000000>10^{-28}$.
- Otherwise one coefficient has magnitude less than $\rho$. One of the other four has magnitude at least $0.2499$. Their ratio, smaller over larger, has absolute value below $4.01\rho$. The [flattening lemma](Chord12Thin.lean) puts four points into a plane while retaining at least $99/100$ of the inradius. Since $0.99/934>1/1000$, the remaining vertex can use $m=1/1000$. Transferring back costs a factor at most $1+4.02\rho$. The resulting excess exceeds $10^{-28}$ as well.

See [both estimates](Chord12Both.lean) and the [global proof](Chord12Universal.lean). The guaranteed excess remains far below the conjectured excess. The finite projection sweep is separate.
