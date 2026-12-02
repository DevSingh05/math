# Pointwise lower bound with exponent arbitrarily close to one

For every $\eta>0$ and all sufficiently large $n$,
$$
 \Pr(R=n)\ge n^{-1-\eta}.
$$
Here $R$ counts the distinct non-origin sites of the first planar simple-random-walk excursion. This improves the unspecified polynomial exponent in the [first construction](polynomial-floor.md). It bounds the depth of possible downward deviations at individual ranks. It does not determine the logarithmic factor or give a matching upper bound.

## Range added in a previously visited region

Put $m_L=\lfloor L^2/\log L\rfloor$. Throughout, a fixed large scale ratio $B$ is chosen before $n$ tends to infinity. If $aL^2\le t\le AL^2$ for fixed $0<a<A$, the standalone number of sites visited in $t$ steps is
$$
 \pi t/(2\log L)+o_{\Pr}(m_L)
$$
uniformly in the starting site and the indicated times. This follows from the mean and concentration estimates in the [main proof](README.md), since $\log t=2\log L+O(1)$.

For any deterministic set $V$ with $|V|\le K m_L$, uniformly in the starting site, the expected number of its sites visited by time $t$ is $o_K(m_L)$. Indeed, on hitting $y$ by time $t$ the expected number of visits to $y$ up to time $2t$ is at least $G_t(0,0)\asymp\log t$, conditional on the hitting time and the past at that time. Summing the resulting hitting-probability inequalities and using the heat-kernel upper bound gives
$$
 \mathbb E |\{S_0,\ldots,S_t\}\cap V|
 \le \frac{\sum_{j=0}^{2t}\min(1,C|V|/(j+1))}{G_t(0,0)}
 =O_K\!\left(\frac{m_L(1+\log\log L)}{\log L}\right).
$$
Thus an error tolerance equal to any fixed positive fraction of $m_L$, however small as a function of $B$, is met with probability tending to one. Conditional on any realized past, its local visited set can serve as $V$ in this estimate.

## Crossing probabilities with constants independent of the scale ratio

Write $E_L=\{L\le |x|\le2L\}$. For all sufficiently large fixed $B$ and then all sufficiently large $H$ (depending on $B$), use the annulus $H/B^2<|x|<4H$. In any deterministic time $aH^2\le t\le AH^2$, the following probabilities have lower bounds with $c=c(a,A)>0$ independent of $B$:

- From $E_H$, stay in the annulus and end in $E_{H/B}$ with probability at least $c/B^2$.
- From $E_{H/B}$, stay in the annulus and end in $E_H$ with probability at least $c$.

Here is the reason for the asymmetric factors. At unit outer scale the killed Brownian transition density between either pair of endpoints is bounded below by a fixed positive constant. From an endpoint $1/B\le |y|\le2/B$, first reach a small fixed radius $d$ before radius $B^{-2}$. The probability is $\log(|y|B^2)/\log(dB^2)$, bounded below by $1/3$ for large $B$. The expected time to leave this smaller annulus is at most the mean exit time from the radius-$d$ disk, at most $C d^2$. Choose $d$ small enough that leaving after time $a/2$ costs less than $1/6$ in probability. From the circle of radius $d$ to $1\le |x|\le2$, the heat kernel killed in the fixed annulus $d/2<|z|<4$ has a positive minimum on these compact endpoint sets for times in $[a/2,A]$. The strong Markov property and symmetry of the killed Brownian kernel prove the density bound. Integrating over the interior middle third of the target annulus gives the two volume factors. The Brownian motion has the covariance of the rescaled square-lattice walk; this only changes the time constants.

For fixed $B$, the walk estimates follow by the invariance principle, using the open event of staying strictly inside and ending strictly inside the target. Uniformity over scaled starts and times follows by compactness: on any subsequence violating the bound, extract convergent starts and times and apply the open-event lower bound in the limit. Decrease $c$ by a fixed factor for this transfer.

## The route and the range budget

Take integer $B$ large. Choose a fixed $L_0=L_0(B)$ sufficiently large for all estimates below. Three conditions are used, all met for $\log L_0$ large in terms of $B$: $\log L_0/\log\log L_0\gg B^8$ for the overlap bound, $\log L_0\gg B^2$ for the mean-range error, and $\log L_0>3B^2/c_3$ for the last-stage rectangle. Set $L_*=\sqrt{n\log n/20}$, so $n/m_{L_*}\to10$. Choose $J$ such that $L_{\min}=L_* B^{-J}\in[L_0,BL_0)$. Consecutive scales differ by $B$ and $m_{L/B}/m_L$ is between $1/(2B^2)$ and $2/B^2$ throughout by increasing $L_0$. Visiting the site $(\lceil L_{\min}\rceil,0)$ by walking straight out costs a positive probability bounded below in terms of $B,L_0$ only.

**Outward stages.** Travel from $E_{H/B}$ to $E_H$ up to $H=L_*$ in time $\lfloor H^2\rfloor$. Require annular confinement as above and at most $3m_H$ sites in this segment. The range law shows the last restriction costs $o(1)$ in probability, uniformly as $H\to\infty$. Each stage succeeds with probability at least a fixed $c_1>0$, independent of $B$ once $L_0$ is chosen. The total number counted on reaching $E_{L_*}$ is at most $\lceil L_{\min}\rceil+3\sum_H m_H<5m_{L_*}$ for large $n$. Hence the remaining deficit $D=n-\text{number counted}$ is between $m_{L_*}$ and $15m_{L_*}$.

**Inward stages.** At $E_L$ assume $m_L\le D\le15m_L$. Run a segment of length
$$
 t=\left\lfloor (D-2m_{L/B})\,2\log L/\pi\right\rfloor .
$$
This length, fixed given the past, is in $[aL^2,AL^2]$ for absolute $0<a<A$ independent of $B$. Require confinement in $L/B^2<|x|<4L$ and arrival in $E_{L/B}$, standalone range at most $20m_L$, and the number of fresh sites added to differ from $D-2m_{L/B}$ by at most $m_{L/B}/2$.

To justify these simultaneous requirements, only previously visited sites in the disk of radius $4L$ matter on confinement. There are at most $K_B m_L$ such sites for a constant depending only on $B$. Indeed a past stage of outer scale $H>4B^2 L$ stayed entirely outside this disk. All smaller stages together contributed at most $20\sum_{H\le4B^2L}2m_H=O_B(m_L)$ by geometric growth, with the initial straight path absorbed in the bound. First apply the standalone range law and the intersection estimate to the truncated past, without any conditioning on the future segment. Their failure probability is $o_B(1)$, uniformly over eligible histories. On confinement the truncated past counts every overlap. Thus at least $c_2/B^2$ probability remains for simultaneous success, with $c_2>0$ independent of $B$ after increasing $L_0(B)$. The new deficit lies between $1.5m_{L/B}$ and $2.5m_{L/B}$, as required for the next stage. All these paths avoid zero.

**Last stage.** At $E_{L_{\min}}$, write $L=L_{\min}$. Every scale stage so far avoided $|x|\le L/B$, since its outer scale was at least $BL$. Inside that disk the only prior sites were on the initial positive horizontal ray. Choose a lattice path of length $O(L)$ from the current point to zero, entering the inner disk on the positive horizontal axis and proceeding along that axis to zero. Such a path can first follow the boundary of a lattice square at the current maximum-coordinate radius to reach the positive horizontal axis. At an axis site within distance $L/(4B)$ of zero, insert a detour into a fresh lattice rectangle above the axis, wholly inside the disk and adjacent to this site. The rectangle can have at least $c_3 L^2/B^2$ cells, and admits a serpentine path visiting them one at a time. By choosing $\log L_0$ sufficiently large compared with $B^2$, it contains more than $3m_L$ cells. The base path contributes fewer than $m_L$ fresh sites. Given the history, count these sites and visit exactly the missing number of rectangle cells, then retrace and finish the base path. Thus $R=n$. The final route length is bounded in terms of $B,L_0$ only, so this costs a fixed positive factor.

The successive conditional probability bounds give
$$
 p_n\ge c(B,L_0)(c_1c_2/B^2)^J .
$$
Since $J\le\log L_*/\log B$ and $L_*^2=n\log n/20$, the resulting exponent in $n$ is at most $1+O(1/\log B)+o(1)$. The constants $c_1,c_2$ are independent of $B$. Choose $B$ first in terms of $\eta$, then let $n$ be sufficiently large. This proves the stated bound.
