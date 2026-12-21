# Simultaneous new weights at the second multiple

Continue from [the three-against-four reduction](../quintic/ThreeFour.md) in its independent quartic case. Write
$$
 A=F+aP+uR,\qquad B=J+bQ+cS+wW,\qquad AB=C,\qquad a+b=1 ,
$$
with weights on each die in order of their first appearance. Assume $P,Q$ start at $f$ in the earlier orientation and $R,S$ both start at $2f$. Use $E=[x^{2f}]PJ$, $G=[x^{2f}]FQ$. Thus
$$
                     u+c=1-ab-Ea-Gb. \tag{1}
$$

**Proposed exclusion.** In this simultaneous case $u$ cannot belong to the rational span of $1,a,a^2$. The other possibility, with $1,a,u,a^2$ independent, has further restrictions in §4.

## 1. The first departure

Let
$$
 t=P/F,\quad y=R/F,\qquad t'=Q/J,\quad y'=S/J,\quad z=W/J.
$$
All are integral formal series. By [Smooth.md, §§1–3](../quintic/Smooth.md), $a$ generates the quartic field. There must be a first index $n$ off the multiples of $f$ with a nonzero coefficient in one of the five ratios, and $f<n<11f$. Indeed, as long as there is no such index, every occupied nonzero residue class begins with a unit, so the interior-pair induction and the grid check there apply. As in [Departure.md, §1](../rank/Departure.md), the first $m=\lfloor n/f\rfloor$ multiples have weight one, with no unit pair, using only multiples. Each positive residue class contains at most one unit across the two dice together below $n$. If units at $r<s<n$ differed by $jf$, a contributing pair of the filled row $jf$ would transfer from $r$ and overfill $s$.

We will use the following digit observation. Suppose a ratio $H/D$ of a lighter indicator to its unit indicator starts at $hf$, and has no nonmultiple terms before the index $r$ under examination, where $f\nmid r$ and $r-hf<n$. The coefficient at $r$ is a difference of bits. In fact the earlier contributions in $H=D(H/D)$ can use at most one unit at an index congruent to $r$ and at most $r-hf<n$. The corresponding grid digits of the ratio equal those of $H$, since all needed positive unit positions on the grid are among the first $m$ multiples and vanish. This reasoning also holds if the order is at least $hf$. A negative difference requires an earlier unit of that die in the residue class.

## 2. The quadratic case

Suppose $u=A_0+B_0a+\theta a^2$. By independence and (1), $\theta\ne0,1$ and $c$ has quadratic coordinate $1-\theta$. Let $\omega$ be the cubic coordinate of $w$ in $1,a,a^2,a^3$; it is nonzero. Since $a,b$ first occur at $f$ and $u,c$ at $2f$, no product with a cubic coordinate occurs before $3f$, so $W$ starts at or after $3f$.

Take the cubic coordinate of $(1+at+uy)^{-1}=FB/C$. If $H$ is the first coordinate of this inverse in the basis $1,b,c,w$, then $H=FJ/C$ has constant term one and
$$
                   \omega Hz=2\theta ty-t^3+\text{terms of weight at least four}. \tag{2}
$$
Here monomials in $t,y$ have weights one and two respectively. The series $H$ itself is a rational formal power series in $t,y$ with constant one.

Suppose first that some $y$ or $y'$ has a nonzero term off the grid before $n+f$, and take the first such index $r$. The cubic expansion gives no off-grid term of $z$ before $r+f$, since the first such term involving a change of $t$ has order at least $n+2f>r+f$. At $r$ in the integral series
$$
 C/(FJ)=(1+at+uy)(1+bt'+cy'+wz)
$$
the quadratic coordinate therefore gives $\theta y_r+(1-\theta)y'_r=0$. By the digit observation, both changes must be nonzero, of magnitude one. They must be opposite, forcing $\theta=1/2$. The whole coefficient equation also gives $u-c\in\mathbb Z+\mathbb Z a$. Thus
$$
                       2u=a^2+B a+D_0,\qquad B,D_0\in\mathbb Z.
$$
At $r+f$ in (2), after dividing by $H$, the off-grid change satisfies $\omega z_{r+f}=y_r$. Again $z_{r+f}$ is a difference of bits by §1. Hence $\omega=\pm1$.

Let $T=\operatorname{Tr}a$. We have $1\le T<4$ by [Shares.md](../cubic/Shares.md). In the coefficient at $4f$ on the left of (2) the cubic coordinate is integral. The contributions on the right from monomials of weight below four are integral too, since $2au$ and $a^3$ have integral coordinates. The weight-four contribution is the cubic coordinate of
$$
                       a^4-3a^2u+u^2 .
$$
Using that the cubic coordinate of $a^4$ is $T$, this gives
$$
                   T-3(T+B)/2+(T+2B)/4=-T/4-B,
$$
which is not integral. This excludes every such $r$.

## 3. A discrepancy of five thirds

Now $y,y'$ have no off-grid terms below $n+f$. Equation (2) gives the same conclusion for $z$ below $n+2f$. The equation at $n$ in $C/(FJ)$ forces $t_n=t'_n$ by irrationality. Both changes are nonzero and positive since two negative changes would need two earlier units in that residue. They equal one. There is no earlier unit on either die in the residue of $n$: the direct pair $a,b$ fills $n$, whereas any earlier unit would transfer a positive contribution from a previous grid row.

At $n+f$ the coefficients $y_{n+f},y'_{n+f}$ are therefore bits, by §1. In the quadratic coordinate of $C/(FJ)$ the two changed primary contributions give $2ab$, so
$$
                \theta y_{n+f}+(1-\theta)y'_{n+f}=2.
$$
The only options are $(\theta,y_{n+f},y'_{n+f})=(2,1,0),(-1,0,1)$.

At $3f$ the cubic coordinate (2) forces $W_{3f}=1$, $\omega=2\theta-1$. At $n+2f$ the same equation, after division by $H$, gives
$$
             z_{n+2f}=\frac{2\theta(1+y_{n+f})-3}{2\theta-1}=\frac53.
$$
Indeed higher-weight terms cannot reach this off-grid coefficient, since a change in $t$ or $y$ costs at least $n-f$ beyond the leading order, and a second change costs strictly more. This contradicts integrality of the ratio $W/J$, completing the proposed exclusion.

## 4. A restriction in the nonquadratic case

Now $1,a,u,c$ are independent by (1). Write
$$
 w=A_1+B_1a+h u+l c,\qquad A_1,B_1,h,l\in\mathbb Q.
$$
Then $h\ne0$ by independence on $B$. At the first off-grid change among $y,y',z$ before $n+f$, say at $r$, the two last coordinates give
$$
                y_r+h z_r=0,\qquad y'_r+l z_r=0 .
$$
They require $z_r\ne0$. All three changes are differences of bits, giving $h=\pm1$ and $l=0,1$, since $S$ and $W$ are disjoint both at the position and at the possible earlier copy. If there is no such change, the same primary argument as in §3 gives $t_n=t'_n=1$, with no earlier unit in that residue. Reading the two coordinates at $n+f$ gives
$$
              y_{n+f}+h z_{n+f}=2,\qquad y'_{n+f}+l z_{n+f}=2.
$$
Here all three coefficients are bits. Thus $z_{n+f}=1$, $y'_{n+f}=0$, $l=2$ and $h=1$ or $2$. These necessary conditions leave the nonquadratic case open.
