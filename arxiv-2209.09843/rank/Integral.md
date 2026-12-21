# An integral slope for three weights of rational rank two

Use the notation and orientation of [ThreeFour.md](../quintic/ThreeFour.md), with $A$ the die having three distinct positive weights. Suppose those three weights have rational span of dimension two. Thus
$$
 A=F+aP+uR,\qquad u=c+ka,\qquad c,k\in\mathbb Q,
$$
where $F,P,R$ are the unit and lighter indicators and $P,R$ start at $f,p$ with $f<p$. The common field must be cubic by the reduction. The partner $B$ has four distinct positive weights.

**Proposed lemma.** Both $k$ and $c$ are integers. This imposes no bound on the number of labels on either die. The square used below is related to the coordinate method of [twinheterodox, §2](https://hexagonmath.org/pdf/2612.03877v1).

## The quadratic coordinate

Put $U=F+cR$, $V=P+kR$, and let $G$ be the monic gcd of $U,V$. Since $G$ divides the monic integer polynomial $C=AB$, it is integral with constant term one. Indeed the constant term is a unit and a negative constant term would force a positive real root. Write $U=G U_0$, $V=G V_0$. The three conjugates of $A/G$ are pairwise coprime by the gcd condition and each divides $C/G$. Thus their product $M$ divides $C/G$, and $H=C/(G M)$ is a monic integer polynomial with constant term one.

Write the minimal polynomial of $a$ as $X^3-TX^2+L X-N$. In the rational basis $1,a,a^2$, the polynomial of the quadratic coordinates of $B$ is
$$
 D=H V_0^2=\frac{H}{G^2}(P+kR)^2 . \tag{1}
$$
This follows by expanding $H$ times the product of the two other conjugates. In particular $D$ starts at $2f$ with coefficient one. The weight $\beta=B_{2f}$ is nonzero and distinct from $1,b=1-a$. Name the remaining weight $\eta$ and write $q$ for its first position, $\gamma$ for its quadratic coordinate. Thus $D$ takes just the possible values $0,1,\gamma$ on the labels of $B$.

Suppose $k$ has reduced denominator $r>1$. Then $D$ has reduced common denominator exactly $r^2$. Indeed $r^2D$ is integral by (1) as a formal series. For any prime dividing $r$, the reduction of $r^2D$ modulo that prime is $(rk)^2 R^2 H/G^2$, nonzero. Thus $\gamma$ has reduced denominator $r^2$. But below $2p$ equation (1) permits denominators dividing $r$ only. At $2p$ the denominator is exactly $r^2$, since the coefficient is an integer plus an integer multiple of $2k$ plus $k^2$. Consequently
$$
 q=2p .
$$
The coefficient at $p+f<2p$ is an integer plus $2k$, which must be integral. Hence $r=2$.

If $p<2f$, the equation for $C_p$ expresses $u$ in $\mathbb Z[a]$: all earlier labels use $1,a$ and $1,b$, and $B_p$ cannot be $\eta$ or $\beta$. For $p>2f$ the same conclusion holds, since $\beta$ itself is in $\mathbb Z[a]$ by division through $2f$. In either case $k$ would be integral because the minimal polynomial is monic of degree three. We are left with $p=2f$, $q=4f$.

## The third multiple

Let $J,Q$ be the unit and $b$ indicators of $B$. By expansion of $M$,
$$
 D=H_1 (V/U)^2,\qquad
 H_1=\frac{C}{U(1+T V/U+L(V/U)^2+N(V/U)^3)} .
$$
Below $f$ we have $H_1=J$. If $V/(x^f U)$ first departed from one at $0<i<f$, the coefficient of $D$ at $2f+i$ would be $J_i$ plus twice a nonzero integer. This is impossible since $\eta$ starts at $4f$. Thus $V/U=x^f$ below $2f$. In particular $P=x^f F$ in this range. Similarly $Q=x^f J$ there by comparing linear coordinates of $B$.

We have $F_f=J_f=0$, and $[x^f]FJ=0$ since $a+b$ fills $f$. Hence $[x^f]H_1=1-T$. Also $[x^{2f}]V/U=k$ because $P_{2f}=0$ and $R_{2f}=1$. Consequently
$$
 [x^{3f}]D=1-T+2k\in\{0,1\}.
$$
By [Trace.md](../cubic/Trace.md), $0\le T\le3$, so the nonintegral possibilities for $k$ are $-1/2,1/2,3/2$.

## A norm contradiction

Write $2u=t+ma$ where $m=2k$ is odd. Here $t$ is an integer, being a rational algebraic integer. Since $0<t+ma<2$ we have
$$
 \begin{array}{c|c|c}
 m & T & \text{possible }t\text{ after }3t+mT\equiv0\pmod2\\\hline
 -1&0&2\\
 1&1&1\\
 1&2&0\\
 3&3&-1,\ 1
 \end{array}
$$
In particular $\operatorname{Tr}(u)=(3t+mT)/2$ is nonnegative.

Let $B^*$ denote the reversal. Through $2f$ its only possible positive weights are $1,b$. Indeed $A^*$ has its first lighter index strictly beyond $f$, so division of $C^*$ by $A^*$ gives coefficients in the span of $1,a$ through $2f$. Both $\beta$ and $\eta$ have nonzero quadratic coordinates. Thus at $2f$ the mixed product $A B^*$ has nonnegative trace: no two lighter labels can occur together, and the possible single weights are $1,a,u,b$. The second trace bound of [Trace.md](../cubic/Trace.md) now gives
$$
 L\le 3+\binom T2.
$$
As the cubic has only one real root, in $(0,1)$, its signs at zero and one give $1\le N\le L-T$ and $1\le\operatorname{Norm}(b)=1-T+L-N\le L-T$. Both norms are therefore at most three.

But $2u=t+ma$ with $m$ odd implies that either $a$ or $1-a$ is twice an algebraic integer, according to the parity of $t$. Its cubic norm is then divisible by eight, impossible. Thus $k$ is integral, and $c=u-ka$ is a rational algebraic integer as well.
