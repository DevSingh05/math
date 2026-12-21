# Simultaneous second weights and a single copy of the fourth class

Continue [Simultaneous.md, §4](Simultaneous.md), using its ordering of the weights and the notation $A=F+aP+uR,\ B=J+bQ+cS+wW$. Thus $R,S$ start at $2f$ and $1,a,u,a^2$ are independent. We exclude $l=0,1$ in that note. This leaves $l=2$ only.

We track the first off-progression change in a new basis. With simultaneous onsets the weight-four term of the inverse is needed.

## 1. Identifying the first change

Write $w=A_1+B_1a+\nu u+l c$ where $\nu=\pm1$ and $l=0,1$. Let $n$ be the first off-progression change of the five ratios in Simultaneous §1. Use the coordinate $\ell$ of $a^2$ on $1,a,u,a^2$. The ratio $(S+l W)/J$ begins with $t^2+2\ell(au)t y$ up to terms in $y^2$ and terms of total degree at least three, where $t=P/F$ and $y=R/F$. This follows by applying $\ell$ to the inverse $(1+at+uy)^{-1}$ and dividing by the unit coordinate on the second die. The mask $S+l W$ is binary.

At $n$ the indicators $R,S,W$ must already be involved. Indeed if not, the two primary changes are $t_n=[Q/J]_n=1$. A first secondary change strictly after $n$ cannot affect the ratio above at $n+f$, where its first off-grid coefficient would be two, contrary to the digit observation in Simultaneous §1. Thus $n>2f$, and the two changes in $R/F,W/J$ at $n$ are both nonzero by the last two coordinates of the sum equation. There are no off-grid changes below $2f$. Consequently
$$
                           u+c=1-ab .
$$

By the unit comparison in [Departure.md, §1](../rank/Departure.md), a first change can add a complementary pair or replace a single earlier grid weight by one or two weights of the same total. Here it must involve $u,w$. If both are added, their sum is one, $a,b$ or $c$. If one is removed, then $u=w$, $u=w+a$, $w=u+b$ or $w=u+c$. Equivalently
$$
 v=u-Ha,\qquad w=\nu v+\delta+K b+l c,
$$
where $H,K,l,\delta$ are bits with sum at most one, $\delta=1$ requires $\nu=-1$, and if every bit is zero then $\nu=1$. In the list with $u+w=a$ take $H=1$, and in that with $u=a+w$ take $H=1$ as well.

Put
$$
 \bar P=P+H R,\quad \bar Q=Q+K W,\quad \bar S=S+l W,\quad
 t=\bar P/F,\quad y=R/F .
$$
The masks are binary, and the last two barred masks are disjoint. The new weights satisfy
$$
 A=F+a\bar P+vR,\quad
 B=J+b\bar Q+c\bar S+(\nu v+\delta)W,\qquad
 c=1-(1+H)a+a^2-v.
$$
In these coordinates the change at $n$ has $t_n=0$ and $y_n=\epsilon=\pm1$. For example, when an $a$ is replaced by $u,w$, the change in $P/F$ is minus one and the change in $R/F$ is one, so $\bar P/F$ does not change. The other transfers give the same conclusion directly.

## 2. An even mixed coordinate

Write the minimal polynomial as
$$
 m(X)=X^4-TX^3+L X^2-MX+N,\qquad T\in\{1,2\},
$$
using [QuarticEarly.md, §1](QuarticEarly.md) for the trace. The functional $\ell$ is unchanged in the basis $1,a,v,a^2$. Put
$$
                   \mu=2\ell(av),\qquad \gamma=\ell(v^2).
$$
The first off-grid coefficient of $\bar S/J$ that can occur is at $n+f$, with value $\mu\epsilon$. Therefore $\mu\in\{-1,0,1\}$.

The integer spans of $1,a,v,a^2$ and $1,b,c,\nu v+\delta$ are equal. Call this lattice $\mathcal L$. All coefficients of
$$
                         (1+at+v y)^{-1}=FB/(AB)
$$
lie in $\mathcal L$ since $F/(AB)$ is an integral series. At $n+f$ we obtain $2av\in\mathcal L$: the coefficient of $ty$ there is $\epsilon$ and no term of weight at least three can have an off-grid change there. As before, the weights of $t,y$ are one and two. At $3f$ it follows that $a^3\in\mathcal L$, so all pure powers belong to it. Write
$$
           2av=\mu a^2+I a+2s v+D_0,\qquad C=\ell(a^3).
$$
Here $I,D_0,C$ are integers, and $s=T-C$ is integral by taking the trace of multiplication by $a$.

At $4f$ the weights of order four give $v^2-3a^2v\in\mathcal L$. At $n+2f$ their off-grid parts give $2v^2-3a^2v\in\mathcal L$ after dividing by $\epsilon$. Indeed $y^2$ contributes $2\epsilon$, $t^2 y$ contributes $\epsilon$, and a monomial of weight at least five would need at least $n-2f$ beyond its initial order, which is too late. Hence $v^2$ and $3a^2v$ belong to $\mathcal L$. Multiplication by $2a$ preserves $\mathcal L$, so $4a^2v$ and therefore $a^2 v$ also belong to it. At $5f$ the only new mixed terms are $4a^3v$ and $-3av^2$. The first is already integral in this basis, giving $3av^2\in\mathcal L$.

Multiplying the relation for $2av$ by $a$ and $v$ gives
$$
 2\ell(a^2v)=\mu T+I,\qquad
 4\ell(av^2)=\mu^2T+2\mu I+4s\gamma .
$$
The right sides are divisible by two and four respectively. An odd $\mu$ is impossible: $T=1$ violates the second congruence and $T=2$ would require opposite parities of $I$. Hence $\mu=0$ and $I$ is even. Then $D_0$ is even as well, since $D_0/2$ is a rational algebraic integer. Write
$$
                (a-s)v=t_0 a+D,\qquad z=t_0s+D,\qquad
                v=t_0+\frac z{a-s}. \tag{1}
$$
Here $t_0,D,z$ are integers and $z\ne0$ by independence.

## 3. Two binary restrictions at weight four

Up to terms of weight at least five, the normalized ratio is
$$
 \bar S/J
 =t^2+(1-C)t^3+\gamma y^2+(-3t_0-\nu\delta)t^2 y
          +(TC-L+1-H+\nu\delta-C)t^4 . \tag{2}
$$
For verification, take $\ell$ of the inverse in §2, using $\ell(a^2v)=t_0$ and $\ell(a^4)=TC-L$. Its unit coordinate on the second basis through weight two is $1-t+\nu\delta y+(H-\nu\delta)t^2$. Divide by this coordinate.

The first nonmultiple term of $t$ must be at or after $n+f$. Indeed a first earlier change at $r$ would give twice that change at $r+f$ in (2), impossible by the digit observation. A weight-four term with a change of $y$ cannot enter until $n+2f$. Likewise $\bar S/J$ has no nonmultiple term below $n+2f$ and $\bar Q/J$ has none below $n+f$, since the linear term of the latter is just $t$ with no $y$.

At $n+2f$ the first possible change of (2) is
$$
                 2 t_{n+f}+(2\gamma-3t_0-\nu\delta)\epsilon .
$$
Both this value and $t_{n+f}$ are differences of bits. In the digit argument the upper bound on the earlier unit index is now $n$ itself, but there is no unit at $n$ since the change involves lighter weights. Therefore
$$
                     |2\gamma-3t_0-\nu\delta|\le3 . \tag{3}
$$

Use subscripts on actual masks as ordinary coefficient indices. Put
$$
 i=[\bar P J]_{3f},\quad j=[F\bar Q]_{3f},\quad
 S_0=[F\bar S]_{3f},\quad r=[RJ]_{3f},\quad w_0=[FW]_{3f}.
$$
The first three counts are $\bar P_{3f},\bar Q_{3f},\bar S_{3f}$ and hence bits. Indeed the corresponding ratios have no earlier nonmultiple terms and $FJ$ vanishes at $f,2f$. Thus $j+S_0\le1$. Also $Hr\le i$, $K w_0\le j$, $l w_0\le S_0$. In the complementary case $\delta=1$ we have $r w_0=0$ since $u+w=1$ cannot fit alongside $ac$. Similarly $(i-Hr)(j-Kw_0)=0$.

The coefficients of $t$ at $f,2f,3f$ are $1,H,i$. Reading (2) at $3f,4f$ and putting $e=\bar S_{4f}$ gives
$$
 C=1+2H-S_0,\qquad
 e=2i+3H(1-C)+\gamma-3t_0+C(T-1)-L+1 . \tag{4}
$$
There are no additional terms from multiplying by $J$ since $J_f=J_{2f}=0$ and the first possible off-grid coefficient of (2) occurs after $4f$.

## 4. Finite determination

At $3f$ the only double-light contributions are $ac+bu$. This follows from the first copies below $2f$, the vanishing $[FJ]_f=0$ and $P_{2f}=Q_{2f}=0$. Thus
$$
  i a+j b+r v+S_0 c+w_0(\nu v+\delta)+ac+bu=1.
$$
Using (1), expand
$$
 a^3=A_0+B_0 a+C a^2+d v,
$$
where
$$
 \begin{aligned}
 A_0 &=1-S_0-j-\delta w_0+2D,\\
 B_0 &=2t_0+j-i-(1+H)(1-S_0),\\
 d &=2s-1-r+S_0-\nu w_0 .
 \end{aligned}\tag{5}
$$
In particular $d\ne0$ since $a$ has degree four. Multiply by $a$ and substitute $d v$ from this same equation to obtain
$$
                 L=sC-B_0,\quad M=A_0-sB_0+dt_0,\quad N=sA_0-dD.
$$
Also $d=-m(s)/z$ and $\gamma=-z^2/m(s)$, by dividing $m(a)=0$ by $a-s$ and $(a-s)^2$, respectively. Thus $z=d\gamma$ with $\gamma$ a nonzero integer. The trace of $v$ is
$$
 U=4t_0+m'(s)/d.
$$
At $2f$ the first share is $u$ and the other is $c$. The adjusted trace of $u$ is $Q=1$ or $2$ by [the share comparison](../cubic/Shares.md) and the multiplicity bound in [QuarticEarly.md](QuarticEarly.md). Thus $U=Q-HT-L+T-1$.

Here is why these equations give a finite list. Once the flags, $T,Q$ and $e,i,j,S_0$ have been chosen, $C,s$ are known. The formula for $L$ has the shape $L=L_0-2t_0$ for known $L_0$. Hence (4) fixes $\gamma-t_0$. Now (3) gives at most seven possible $t_0$. Finally
$$
                  0<|d\gamma|<\max(|s|,|1-s|)(1+|t_0|)
$$
by (1) and $|v|<1$. The trace formula determines $M$, then $m(s)=-\gamma d^2$ determines $N$. In (5), $\delta w_0$ and $r+\nu w_0$ are known. If $\delta=1$ this gives both counts. Otherwise one is bounded by a flag, or both occur with positive sign in a fixed sum.

The [exact verifier](sim_one.py) leaves 125 candidates with 34 distinct quartic polynomials. It rejects three candidates by an integer root, six by four real roots (the [totally real obstruction](https://hexagonmath.org/pdf/2612.00827v1)), and the remaining 116 by rational intervals. For the last test it divides $[0,1]$ into 4096 equal closed intervals and encloses each polynomial term separately. When zero remains possible, the denominator in (1) is bounded away from zero and the resulting interval for at least one of $u,c,w$ misses $(0,1)$. All assertions are checked using only the Python standard library.

The case $l=2$ is not excluded by this argument.
