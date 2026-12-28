# A displacement test on arbitrary families of neighbouring steps

This note is a finite necessary condition for a square-root colouring. It gives no new universal multiplier.

## A signed test

Fix $C\ge1$, and put $\alpha=1/(4096 C^4)$, $r=\lceil4096 C^2/\alpha\rceil$. For all sufficiently large integers $X$, put $m=\lfloor\alpha X\rfloor$. Suppose a sign word on $[0,N)$, $N\ge1000 C^2 X^2/\alpha$, satisfies the cap $|S|\le C\sqrt q$ for every internal progression of step $q\le3X$.

Before sampling choose the following data independently of the eventual base step and origin.

* Any $r$ distinct integers $h$ in $[0,X]$, with a sign $\sigma_h\in\{-1,1\}$ attached to each.
* For each $h$, a fixed integer $a_h$ with $|a_h|\le X^2$, and an interval $J_h\subset[-m,m]$ of $m$ consecutive integer indices.

For at least $cNX$ choices of $(t,d)$, $0\le t<N$ and $1\le d\le 2X-1$, all sampled indices are internal and both signs occur strongly among the scores
$$
 Y_h(t,d)=\sigma_h\sum_{j\in J_h} x_{t+a_h+j(d+h)} .
$$
More precisely, at least $cr$ of these scores exceed $c\sqrt X$ and at least $cr$ are below $-c\sqrt X$, for a constant $c>0$ depending only on $C$. The same conclusion holds with $r$ replaced by any larger number up to $X+1$.

The offsets and signs are free. For example all the progressions can share a fixed midpoint, or an endpoint, or the midpoint of one can be the endpoint of another. The displacement set can consist entirely of prescribed multiples of an integer, or be a prescribed sparse set. The assertion is for every such choice with the data fixed in advance. The good pairs need not be common to two different choices.

## A cancellation identity

Perform the estimates on the full integer line and discard two boundary strips at the end. Extend the signs by zero. Take $d=X+u-v$ for independent uniform $u,v\in[0,X)\cap\mathbb Z$. Write $E$ for expectation in $d$ followed by $N^{-1}\sum_{t\in\mathbb Z}$.

For $j\ne k$, put $q=|j-k|\le 2m$, $b=a_h-a_g+jh-kg+(j-k)X$. Then
$$
 E[x_{t+a_h+j(d+h)}x_{t+a_g+k(d+g)}]
 = \frac{1}{NX^2}\sum_{z\in\mathbb Z}
 \left(\sum_{u<X}x_{z+b+(j-k)u}\right)
 \left(\sum_{v<X}x_{z+(j-k)v}\right).
$$
This follows by shifting the dummy variable $t$ separately for each $u,v$. Each parenthesis is a possibly clipped progression of step $q$, bounded by $C\sqrt q$, and the second has support at most $N+2mX\le2N$. The absolute value is at most $2 C^2|j-k|/X^2$.

For $h\ne g$ the terms with $j=k$ sum to
$$
 \frac1N\sum_z x_z \sum_{j\in J_h\cap J_g}
                x_{z+a_h-a_g+j(h-g)},
$$
apart from the signs. Their combined absolute value is at most $C\sqrt{|h-g|}$. For $h=g$ the diagonal is exactly $m$. In particular with $V=4C^2m^3/X^2$,
$$
 |E Y_h^2-m|\le V,\qquad
 |E Y_hY_g|\le V+C\sqrt X\quad(h\ne g).
$$
This is a finite second-moment identity. The passage from it to opposite signs is scalar.

## Why both signs are forced

Take interior starts $2X^2\le t<N-2X^2$ and write $E_0$ for the same average restricted to these starts, without renormalization. All scores there are internal, and all extended scores everywhere have absolute value at most $U=2C\sqrt X$. Every nonzero score occurs for $-2X^2\le t<N+2X^2$. Passing to $E_0$ loses at most $8X^2U^2/N\le0.032\alpha X$ from the second moment of each score, giving $E_0Y_h^2\ge m/2$ for large $X$.

Put $A=r^{-1}\sum_h |Y_h|$, $B=r^{-1}\sum_hY_h$. Then
$$
 E_0 A\ge m/(2U)\ge \alpha\sqrt X/(8 C),\qquad
 E_0 |B|\le \sqrt{E B^2}\le
 \sqrt{m/r+V+C\sqrt X}\le \alpha\sqrt X/(16 C).
$$
For the last estimate the three radicand terms are at most $1,4,1$ times $\alpha^2 X/(4096 C^2)$ respectively, once $X$ is sufficiently large depending only on $C$.

The smaller of the averages of the positive and negative parts of the scores is $(A-|B|)/2$. Its interior integral is at least $\alpha\sqrt X/(32C)$. Since it is bounded by $U$, on a set of interior pairs of measure at least $\alpha/(128 C^2)$ it exceeds $\alpha\sqrt X/(64 C)$. At each such pair, more than an $\alpha/(256C^2)$ fraction of the scores exceed $\alpha\sqrt X/(128 C)$ and the same fraction are below the negative threshold. Each pair has weight at most $1/(NX)$. One may take $c=\alpha/(256C^2)$.

## Limitation

The restriction to $m\le\alpha X$ is substantial. The diagonal $m$ in the energy estimate must dominate errors of order $C^2m^3/X^2$. At $m\gg X$ this argument breaks down. A tempting conjecture that the same signed covariance estimates continue to hold with errors $o(m)$ throughout the superlinear range would itself contradict the cap by taking $h=g$. Thus proving such a conjecture would require fundamentally stronger input.

The point of arbitrary $\sigma_h$ is that no predetermined assignment of directions can align almost all the large scores at every origin and base step. It does not follow that every target sign pattern can be prescribed at one fixed origin.

## A fourth-order consequence

In the same notation, with $E_0$ as above, the negative part of the cross-products satisfies
$$
 \frac1{r^2}\sum_{h\ne g} E_0\big[\max(0,-Y_hY_g)^2\big]
        \ge 2 c^7 X^2 .
$$
Indeed on the event of measure at least $c$ there are at least $2 c^2 r^2$ ordered pairs of opposite signs with each magnitude exceeding $c\sqrt X$. Likewise the ordinary products have both large positive and large negative values on average over the prescribed offsets, since there are at least $cr(cr-1)$ ordered same-sign pairs in each sign group. This uses the ordering of real scores. The identity bounding their signed correlations alone extends to Hilbert vectors.

For instance take consecutive offsets starting at zero, $\sigma_h=1$, $a_h=0$ and $J_h=[0,m)$. Pigeonholing one opposite pair gives a single gap $1\le h_0<r$ and many pairs of progressions on the steps $q,q+h_0$, starting at the identical position and of exactly the prescribed length $m$. More precisely there is one ordered pair of offsets with opposite-score event of measure at least $c^3$, by counting only the orientation positive then negative. Its steps share a common divisor at most $r-1$, while the cap forces both steps to be at least $(c/C)^2 X$.
