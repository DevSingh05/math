# First-pair ordering at the entrance to the nonlinear regime

Use the units and localized solution of [the timing proof](README.md). Put $B=\epsilon e^{\Lambda t}/\sqrt{1+t}$, $\Lambda=\sqrt{7\zeta(3)}$, and let $B(t_\delta)=\delta$ for a sufficiently small fixed positive $\delta$. At $t=t_\delta$, for small $\epsilon$, $g_0$ is strictly smaller than every other gap and $g_0'$ is strictly smaller than every other gap derivative. For even $i=2j\ne0$, both margins are bounded below by $c\delta\min(j^2/t,1)$. For odd $i$ both are at least $c\delta$. This lemma alone does not propagate the ordering to the singular time.

### Translation and reflection estimates

Write $v$ for the linear solution, $e=u-v$, $D u_i=u_{i+2}-u_i$ and $(Su)_i=-u_{1-i}$. Both the lattice flow and its linearization commute with this reflection. With the Fourier density norm of the timing proof, until $t_\delta$,
$$
 \|D^k e\|+\|D^k\dot e\|\le C B^2(1+t)^{-k/2}\quad(0\le k\le2),
$$
$$
 \|D^k(e-Se)\|+\|D^k(\dot e-S\dot e)\|
       \le C B^2(1+t)^{-(k+1)/2}\quad(0\le k\le1).
$$
Here and below the corresponding bounds for $u,\dot u$ use $B$ in place of $B^2$. To see this first for $v,\dot v$, the multiplier for $D$ is $e^{2i\theta}-1$; the initial data for $v-Sv$ have the additional factor $1+e^{\pm i\theta}$. Each vanishes linearly at the quadratic maximum $\pi$ of the growth rate, giving the indicated Gaussian moment.

For the nonlinear bounds expand the remainder $N$ in its absolutely convergent series of shifted products of degree at least two. The discrete product rule $D(fg)=(Df)(\tau g)+f Dg$, where $\tau$ shifts by two, assigns each difference to one factor up to isometric shifts. For $N(u)-N(Su)$ telescope each product, marking one factor $u-Su$ or a shift or spatial difference thereof. Its extra half-power is preserved when a $D$ lands on it. The series with up to two such product-rule differentiations converges absolutely on a smaller ball (the extra degree factors are at most quadratic). Thus assuming the $B$-bounds with a common bootstrap constant gives the corresponding $B^2$-bounds for the forcing. Duhamel integration preserves all these weights: for $0\le h\le2$,
$$
 \int_0^t e^{\Lambda(t-s)}B(s)^2(1+s)^{-h/2}\,ds
 \le C_h B(t)^2(1+t)^{-h/2}.
$$
The velocity propagator obeys the same exponential bound. Choosing a bootstrap constant above twice the linear one, then taking $\delta$ small, closes the estimates for all the indicated quantities simultaneously.

### Comparing competitors

For either the gap or its derivative, let $E_j$ denote the nonlinear error at bond $2j$. The second difference of this sequence is $O(B^2/(1+t))$. Reflection maps the bond $2j$ to $-2j$, so the first difference of $E_j-E_{-j}$ is of the same order by the mixed estimate. Telescoping (first for the even part about zero, then for the odd part) gives
$$
 |E_j-E_0|\le C B^2\min\{(j^2+|j|)/(1+t),1\}.
$$
This is the improvement over subtracting two independent $O(B^2)$ errors.

For the linear gap comparison at frequency $\theta=\pi+q$, the difference $g_{2j}-g_0$ is the integral with nonnegative weight $\epsilon\cosh(t\lambda(\pi+q))\,dq/(2\pi)$ of
$$
 (1-\cos(2jq))+(1-\cos((2j+1)q))-(1-\cos q).
$$
For $1\le |j|\le\eta\sqrt t$, Taylor expansion gives a positive term at least $c j^2 B/t$ (the quadratic numerator is $8j^2+4j$), and an error at most $C j^4 B/t^2$. Fix $\eta>0$ small. For $|j|>\eta\sqrt t$, the normalized weight rescaled by $q\sqrt t$ converges in $L^1$ to a positive Gaussian density after normalization to mass one. Its characteristic function therefore approximates that of the Gaussian uniformly in the argument; both nonconstant frequencies $2j/\sqrt t,(2j+1)/\sqrt t$ are bounded away from zero. The comparison is at least $c_\eta B$. For odd bonds the sum of the two cosines in the contraction has the opposite sign; each normalized Fourier coefficient is bounded below by $-o(1)$ uniformly by the same Gaussian approximation. This gives an order-$B$ advantage to bond zero. All comparisons hold as well with weight $\epsilon\lambda\sinh(t\lambda)$ for the velocities. At $t_\delta\to\infty$ the nonlinear error bounds are smaller than these margins for sufficiently small fixed $\delta$.

**Remaining issue.** Near collision the two-body term $-2/g_i^2$ amplifies a smaller gap, but external tidal terms differ between bonds. The estimates above rely on the small-displacement expansion and provide no uniform comparison of those differences up to collision. Simultaneous first collisions are still possible under the bounds proved here.
