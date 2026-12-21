# The remaining formal branches in degree five

Continue from [the plane-curve reduction](Plane.md). We suppose that the common field $K$ has degree five. Use the notation
$$
 A=F+aP+uR,\qquad B=J+bQ+vS+wW,\qquad AB=C,
$$
where $F,J$ mark the unit weights. The other indicators on each side are ordered by the first appearances of their weights, $a+b=1$, and $a,b$ start at $f$ in the orientation of [the integral-power argument](Smooth.md). Put
$$
 T=P/F,\qquad Y=R/F,\qquad p=\operatorname{ord}_x Y>f.
$$
By the reduction, $1,a,u$ are rationally independent, as are $1,b,v,w$. Since the irrational $a$ belongs to a field of prime degree, it generates that field. In this note we show that either $Y$ is a rational formal power series in $T$ (the case of [Smooth.md](Smooth.md)) or there is a contradiction. We use the shifted-copy idea of [twinheterodox, §3](https://hexagonmath.org/pdf/2612.03877v1).

## 1. Tangents at the endpoint

Choose a nonzero rational linear functional $\ell:K\to\mathbb Q$ annihilating $1,b,v,w$. Extend it to formal series coefficient by coefficient. Put
$$
 \mathcal G(t,y)=\ell\big((1+at+uy)^{-1}\big).
$$
Then $\mathcal G(T,Y)=0$ since $(1+aT+uY)^{-1}=FB/C$. We have $\ell(1)=\ell(a)=0$. When $\ell(u)\ne0$, the formal implicit function theorem solves for $Y$ in $\mathbb Q[[T]]$. Assume $\ell(u)=0$. Comparison at order $2f$ gives $\ell(a^2)=0$. If $\ell(au)\ne0$, then
$$
 t^{-2}\mathcal G(t,tz)=2\ell(au)z+\ell(u^2)z^2+O(t)
$$
gives $Y/T\in\mathbb Q[[T]]$ by the same argument at $z=0$.

It remains to consider $\ell(au)=0$. Then $\ell(u^2)\ne0$. Indeed, otherwise the three-dimensional span of $1,a,u$ would be orthogonal to itself for the form $(c,d)\mapsto\ell(cd)$, which is nondegenerate since every nonzero element of $K$ is invertible. This is impossible in dimension five.

Suppose first that $\ell(a^3)=0$. The kernel of $\ell$ is spanned by $1,a,a^2,a^3$. Since it contains both $u$ and $au$, we have $u=c_0+c_1a+c_2a^2$ with $c_2\ne0$ rational. Assign $t,y$ weights one and two. The lowest weighted part of $\mathcal G$ is
$$
 \ell(a^4)(t^4-3c_2 t^2 y+c_2^2 y^2).
$$
For $p<2f$ the unique first term after substitution would come from $y^2$, and for $p>2f$ from $t^4$. Hence $p=2f$, and the two leading coefficients of $T,Y$ being one gives $1-3c_2+c_2^2=0$. There is no rational solution.

We now have $\ell(a^3)\ne0$. The elements $1,a,a^2,u$ are then independent, since a quadratic expression for $u$ would contradict $\ell(au)=0$. The first terms to balance are
$$
 \ell(u^2)Y^2-\ell(a^3)T^3 .
$$
Indeed all other terms of degree at least three have order strictly above $3f$. Thus $f=2g$, $p=3g$ for an integer $g>0$, and $\ell(u^2)=\ell(a^3)$.

## 2. The four starting positions

Below $4g$ no product of two lighter weights occurs. For $i<3g$ the equation at $i$ forces $B_i$ into the span of $1,a$ by induction. At $3g$ the new $u$ forces the new $v$. From there until $4g$ the same argument puts $B_i$ in the span of $1,a,u$. At $4g$ the term $ab=a-a^2$ lies outside this span, so $w$ starts there. This uses the independence of the four weights of $B$.

Write $z=\sqrt T=x^g L(x)$ with $L(0)=1$, taking the formal square root with rational coefficients. The equation
$$
 z^{-6}\mathcal G(z^2,z^3 Z)=\ell(u^2) Z^2-\ell(a^3)+O(z)
$$
has a simple root at $z=0,Z=1$. Consequently $Y$ is a series in $z$ starting with $z^3$. Also $Q/J,S/J,W/J$ are series in $z$ starting with $z^2,z^3,z^4$, respectively. To see this, express $(1+az^2+uY)^{-1}$ in a rational basis of $K$ beginning with $1,b,v,w$. After substitution its first four coordinates are $F/C$ times $J,Q,S,W$, so divide by the first coordinate, a unit series. The claimed orders and leading coefficients follow from the starting positions.

## 3. No contribution from pairs off the progression

We show $L_i=0$ for $0<i<4g$ with $g\nmid i$. Choose a die whose unit indicator $D$ has $D_g=0$. At most one of $F_g,J_g$ can equal one. For $h=2,3$ let $H_h$ be the indicator beginning at $hg$ on this die. We have $D_{2g}=D_{3g}=0$. If $i$ were the first exception, then
$$
 (H_h)_{hg+i}=hL_i+
 \sum_{j=0}^{\lfloor i/g\rfloor}(H_h)_{(h+j)g}\,D_{i-jg}. \tag{1}
$$
In fact $H_h/D$ is a series in $z$ beginning with $z^h$. After removing $x^{hg}$, its only contribution off the progression through $i$ is $hL_i$ at $i$. Its earlier coefficients on the progression equal those of $H_h/x^{hg}$ since $D_g,D_{2g},D_{3g}$ vanish. This proves (1).

Both $2L_i$ and $3L_i$ are integers. Hence $L_i$ is an integer. If $i<2g$, the sum has at most two terms and (1) for $h=3$ forces $L_i=0$. We therefore know the vanishing below $2g$. Since $(H_2)_{3g}=0$, the series $H_2/(x^{2g}D)$ agrees with one through all degrees less than $2g$. A unit at $r<2g$ thus places a light at $2g+r$. Among the up to four indices $i-jg$ of the sum in (1), no two at distance $2g$ can both have a unit. At most two terms contribute, so (1) with $h=3$ again rules out nonzero $L_i$.

Every indicator ratio on either die is now supported on multiples of $g$ below $6g$, since all of them start at order at least $2g$. Each supported positive nonmultiple below $6g$ therefore shifts down by a nonnegative multiple of $g$ to a positive unit index on its own die.

There cannot be two positive unit indices $r,s$ on opposite dice with $r+s=g$. For then the first lighter labels have copies at $2g+r$ and $2g+s$, respectively, since the first ratios on both sides begin with $x^{2g}$ and their next possible term is at $3g$. At $3g$ these copies paired with the units give $a+b=1$ in addition to $u,v$. At $2g,3g,4g,5g,6g$ a unit pair is excluded by the positive contributions $a,u,ab,ub,uv$, respectively. It follows by shifting down that **every representation** of each positive multiple of $g$ through $6g$ uses two multiples of $g$.

## 4. A parity check

Use $A_j,B_j$ in this section for entries at $jg$. Set $l=F_g$, $h=J_g$. The pair $(l,h)$ is one of $(0,0),(0,1),(1,0)$. We have
$$
 (A_2,B_2)=(a,b),\quad (A_3,B_3)=(u,v),\quad B_4=w .
$$
For $4\le i\le6$ choose $A_i\in\{0,a,u\}$, and for $5\le i\le6$ choose $B_i\in\{0,b,v,w\}$. Units are excluded by the positive contributions already listed. At $3g,4g,5g$ we get
$$
 \begin{aligned}
 v&=1-ha-lb-u,\\
 w&=1-ab-A_4-hu-lv,\\
 0&=ub+av+h A_4+l w+A_5+B_5-1.
 \end{aligned}
$$
Substitute the first two identities into the third, with $a$ replaced by the indeterminate $x$ and $b=1-x$. This gives $D(x)u=N(x)$ where $D$ is linear with leading coefficient $-2$ and $\deg N\le2$. In particular $D(a)\ne0$. If $D$ divides $N$ over the rationals, $u$ is affine in $a$, impossible. Otherwise substitute $u=N/D$ into
$$
 uv+A_4 b+a w+h A_5+l B_5+A_6+B_6-1=0
$$
and clear $D^2$. For each possibility the resulting integer polynomial has degree five, leading coefficient four, and at least one odd coefficient. This is impossible since the minimal polynomial of $a$ is a monic integral quintic and would divide it.

The [exact check](singular.py) uses Python and SymPy. It enumerates all $3\cdot 3^3\cdot 4^2=1296$ choices. There are 648 affine exclusions and 648 parity exclusions. The computation requires no height cutoff or floating point arithmetic. This finishes the branch with exponents two and three.
