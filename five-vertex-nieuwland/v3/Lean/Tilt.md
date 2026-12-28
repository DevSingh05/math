# An explicit gain from a planar or nearly planar waist

Let $K=\operatorname{conv}\{P_0,\ldots,P_4\}$ with $\|P_i\|\le1$ contain a ball of radius $10^{-6}$ centered at $c$. On a nonempty subset $A$ of the vertices, called the waist, let the absolute third coordinate be at most $e$. Suppose each remaining vertex can be moved along a common direction $g=(p,q,1)$ to the center of a ball of radius $m$ in $K$. The displacement is $t g$ with $|t|\le2$, and $|p|, |q|\le10^7$.

The quantitative waist estimate [TiltGain](TiltGain.lean) gives
$$
\nu(K)>1+10^{-105}
$$
for both $(m,e)=(10^{-46},0)$ and $(m,e)=(10^{-6},10^{-39})$. The first configuration arises when the segment in a Radon partition meets the interior of the opposite triangle with enough room. The second arises by moving a vertex with very small Radon coefficient to the role of the apex, leaving four vertices close to a plane.

## Choosing an oblique projection

Write $G=(a,b,1)$, $X=(-b,a,0)$, $Y=(a,b,0)$, and $k=a^2+b^2$. We choose $a,b$ close enough to $p,q$ that each outside vertex still projects along $G$ through the interior of $K$. In fact, their allowable coordinate changes are $(1+|p|+|q|)m/16$, because $|tp|,|tq|\le2$ by the diameter estimate. One of 51 perturbations suffices. For each ordered pair of vertices there is at most one failed test for each of the two components. The chosen coordinates in [TiltAxes](TiltAxes.lean) and [TiltBind](TiltBind.lean) satisfy
$$
k\ge m^2/10^4,\qquad r = \frac{m}{10^5}\sqrt{\frac{1+k}{k}}\le1,
$$
and for every vertex difference $v$,
$$
r |X\cdot v|\le |Y\cdot v|,\qquad r |Y\cdot v|\le |X\cdot v|.
$$

Any linear functional killing $G$ has a maximizer among the waist vertices. Otherwise a maximizer outside $A$ would have the same value at an interior point and would be constant. Take a chord from $z$ to $z+w$ between a minimizing and maximizing waist vertex for $X$. Put $L=X\cdot w$, $H=Y\cdot w$. The interior ball gives $L\ge10^{-6}\sqrt k>0$, and $|H|\ge rL$.

Choose $\gamma$ of magnitude $r$ with $\gamma H>0$. Define $F(v)=(X-\gamma Y)\cdot v$ and $R=L-\gamma H$. The same chord realizes both extrema of $F$ on the waist, since the inequalities for differences preserve the ordering of the $X$ scores. In particular $0\le F(P_i-z)\le R$ for $i\in A$.

## An affine self-map

Let $\eta=k/(1+k)$, $d=m^2/10^{12}$, $t=2d/(\gamma H)$ and $u=1-tR-d$. The identity $r^2\eta=100d$ is the key cancellation. Even when the initial ray is steep or close to the vertical, the factor $t$ adapts to the chord. In particular
$$
 tL\le\eta/50,\qquad tL+d\le\eta/10,\qquad
 |t\gamma L|,\ |tH|\le r\eta/50.
$$

Define the linear maps and translation
$$
 B(v)=u v+t F(v)w,\quad M(v)=B(v-v_3G),\qquad
 b_0=tRz-tF(z)w+dc,
$$
where $v_3$ denotes the third coordinate. For a waist point $v=P_i$, put $f=tF(v-z)$. Its image is
$$
 Mv+b_0 = u v+ f(z+w)+(tR-f)z+
 d\left(c-\frac{v_3}{d}B(G)\right).
$$
The four weights are nonnegative and sum to one. The final point is in $K$ because $\|B(G)\|\le10^8$ and $e\cdot10^8\le d\cdot10^{-6}$. Since $MG=0$, separation and the preceding maximizer property give $M K+b_0\subseteq K$. This is [TiltEnd](TiltEnd.lean).

## Uniform two-dimensional expansion

On the span of $X$ and $(a,b,-k)$, use coordinates $x=X\cdot v$ and $y=(a,b,-k)\cdot v$. Then
$$
 k\|v\|^2=x^2+\frac{y^2}{1+k}.
$$
The two planar components of the image are
$$
 X\cdot Mv=(1+d)x-t\gamma L y,\qquad
 Y\cdot Mv=tH x+(1-tL-d)y.
$$
Their squared sum is at most $k\|Mv\|^2$. For $D=r\eta/50$, the absolute mixed-term cost is at most $6D|xy|$, bounded by $dx^2+0.4\eta y^2$ because $18D^2\le0.8d\eta$. Thus the squared sum is at least
$$
 (1+d)x^2+(1-0.6\eta)y^2.
$$
This strictly exceeds $(1+10^{-105})^2 k\|v\|^2$ for nonzero $v$ by the comparisons in [TiltSpectral](TiltSpectral.lean). The affine frames theorem produces two orthogonal views at a scale above the bound. Convex containment and shrinking yield the claim for strict straight passage. The final argument is in [TiltExpansion](TiltExpansion.lean).
