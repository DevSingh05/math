# Quantitative passage at an exactly planar waist

The waist idea originates in Tom Murphy VII’s [five-point proof](https://github.com/tom7/noperts/blob/df575cc1ba80616d9adc09bfce7f7c2aaedfc0c6/proof/Minimality/FewVertices.lean). The argument here constructs a finite affine deformation, with a numerical gain depending on the available clearance. Near the change of combinatorial type the separate flattening lemma supplies an exactly planar waist at a controlled multiplicative cost.

Let $K$ be the full-dimensional convex hull of five points. Assume some of the points lie in the plane of third coordinate zero, and for each remaining point $P_i$ there is a ball
$$
\overline B(P_i-t_i g,m)\subseteq K,\qquad |t_i|\,\|g\|\le1.01,
$$
where $g=(p,q,1)$ and $0<m\le10^{-6}$. The same direction $g$ is used for all these points. The [waist theorem](SwivelGain.lean) gives the strict lower bound
$$
\nu(K)>1+\frac{m^2}{3240000}.
$$

## Choosing an oblique projection

Put $N=\|g\|$, $G=(a,b,1)$, $X=(-b,a,0)$, $Y=(a,b,0)$, $k=a^2+b^2$ and
$$
r=\frac{m}{90}\sqrt{\frac{1+k}{k}}.
$$
[SwivelChoice](SwivelChoice.lean) and [SwivelAxes](SwivelAxes.lean) choose the new direction $G$. Suppose $|p|\ge |q|$, exchanging coordinates if needed. Increase the magnitude of $p$ by $5Nm/8$. For $q$ try the 21 offsets $jNm/16$, $-10\le j\le10$. Each of the ten unordered vertex pairs excludes at most one offset for each of two tests. The result satisfies $k\ge(m/2)^2$, $0<r\le1$, and for every vertex difference $v$
$$
r|X\cdot v|\le|Y\cdot v|,\qquad r|Y\cdot v|\le |X\cdot v|.
$$
The displacement of the direction has norm at most $0.9Nm$, so every outside point still projects along $G$ through an interior point.

A linear functional vanishing on $G$ attains its maximum and minimum on the planar waist. If a maximizing point is outside it, moving along $G$ finds an interior maximizer and the functional is constant. Choose points $z,z+w$ on the waist minimizing and maximizing the $X$ score. Then $L=X\cdot w>0$ by full dimension and $|H|=|Y\cdot w|\ge r L$. Choose $\gamma$ with $|\gamma|=r$ and $\gamma H>0$. Put $F(v)=(X-\gamma Y)\cdot v$. Both endpoints remain extremal for $F$ on the waist, because the two tests above prevent a reversal of the ordering except for possible ties. Write $R=F(w)=L-\gamma H$.

## An affine self-map with two expanding directions

Write $\eta=k/(1+k)$ and choose
$$
d=\frac{m^2}{810000},\qquad t=\frac{2d}{\gamma H},\qquad u=1-tR-d.
$$
The identity $r^2\eta=100d$ makes the estimates independent of the angle of the projection. In particular $tL\le\eta/50$, $tL+d\le\eta/10$, and $|t\gamma L|,|tH|\le r\eta/50$.

Choose any interior point $c$ of $K$. Define
$$
B(v)=uv+tF(v)w,\qquad Mv=B(v-v_3G),\qquad b_0=tRz-tF(z)w+dc.
$$
Here $v_3$ denotes the third coordinate. On each waist vertex put $f=tF(v-z)$. Then
$$
Mv+b_0=uv+f(z+w)+(tR-f)z+dc.
$$
This is a convex combination. By separation and the extremal observation for functionals vanishing on $G$, it follows that $MK+b_0\subseteq K$. See [SwivelEnd](SwivelEnd.lean).

On the span of $X$ and $(a,b,-k)$ use coordinates $x=X\cdot v$ and $y=(a,b,-k)\cdot v$. Then $k\|v\|^2=x^2+y^2/(1+k)$, and
$$
X\cdot Mv=(1+d)x-t\gamma L y,\qquad
Y\cdot Mv=tH x+(1-tL-d)y.
$$
The sum of their squares is at most $k\|Mv\|^2$. On the other hand, with $D=r\eta/50$, the mixed terms cost at most $6D|xy|\le d x^2+0.4\eta y^2$. The latter estimate uses $18D^2\le0.8d\eta$. Thus the same squared sum is at least $(1+d)x^2+(1-0.6\eta)y^2$. This strictly exceeds $(1+d/4)^2 k\|v\|^2$ for every nonzero $v$ on that plane. See [SwivelSpectral](SwivelSpectral.lean) and [SwivelMetric](SwivelMetric.lean).

The affine frames theorem from the tetrahedron argument now supplies a pair of views with scale above $1+d/4$. Shrinking the inner shadow yields strict passage at the claimed threshold. In particular, the procedure controls all shapes satisfying the waist hypothesis, including difficult cases in which a projected edge is almost parallel to a coordinate axis.
