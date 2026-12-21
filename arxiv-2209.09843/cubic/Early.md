# Excluding the simultaneous first new weights

Assume the cubic setup of [Shares.md](Shares.md), with $f$ the smaller first fractional index, $a,b=1-a$ the two weights there and $u,v$ their respective remaining light weights. As in [TP](https://hexagonmath.org/pdf/2612.03877v1), $p,q$ are the first positions of $u,v$. We permit **any** number of representations of any sum. The claim of this note is $p\ne q$.

Write
$$
 m(X)=X^3-TX^2+LX-N,\qquad w=ab,\qquad \lambda=-\Lambda=L-\binom T2 .
$$
We have $T=1,2$ by the strict trace bound, $1\le N\le L-T$ by the signs at zero and one, and hence $\lambda\ge2$. These conclusions hold with the dice interchanged. In formulas for a single row we retain the notation of TP (12), in the order
$$
 (a,b,u,v,w,ub,av,uv)\longleftrightarrow(i,j,r,y,k,\ell,g,z).
$$
By independence the first two light weights $a,u$ on the first die and $b,v$ on the second are distinct.

## Before twice the first light index

If the earlier of $p,q$ is strictly below $2f$, then $p=q$: a first occurrence of $u$ or $v$ cannot be completed to one by terms in $\langle1,a\rangle$. If both were above $2f$, the term $w$ could not be completed at $2f$ for the same reason. Thus the only simultaneous cases to consider are $p=q<2f$ and $p=q=2f$.

At $p=q<2f$, the row has $u,v$ once each, and possibly copies of $a$ or copies of $b$, but not both. At least one of $u,v$ occurs by itself as a share and has **strictly positive** trace, since the bound from [Shares.md](Shares.md) before $2f$ is strict at nonzero shares of occupied rows. At $2f$ that die, if contributing again via its one-light share, would have strictly positive trace. This is impossible since $3-\lambda\le1$ and both shares when nonzero have traces at most $2-\lambda\le0$. Thus one share vanishes. We must have $\lambda=2$.

The cubic for $a$ is now $X^3-X^2+2X-1$ or $X^3-2X^2+3X-1$, interchanged by $a\mapsto 1-a$. Equivalently $\{a,b\}=\{t^2,t^3\}$, where $t^3+t^2=1$, $0<t<1$. In particular $1-w=t$, $t-a=b^2$, $t-b=a^2$, and all these numbers are algebraic units. Orient so that $ia+ru=t$ at $2f$. Both $2t^3>t$ and $2t^2>t$ (since $t>3/4$), so $i\in\{0,1\}$. Then $r\ge1$ and $ru$ is an algebraic unit, forcing $r=1$.

If $u=t$ then $\operatorname{Tr}u=-1$ and the row at $p$ needs copies of $a$. But $t+a>1$. If $u=b^2$, then $\operatorname{Tr}u=\operatorname{Tr}b-4$. Even two copies of $a$ are impossible since $b^2+2a=1+a^2$. With at most one copy the trace is at most $\operatorname{Tr}b-4+\operatorname{Tr}a=-1$. Both options are impossible.

## Simultaneous appearance at $2f$

Suppose now $p=q=2f$. Write $E=i_{2f}$ and $G=j_{2f}$, so
$$
 u+v=1-w-Ea-Gb,\qquad EG=0.
$$
The adjusted share
$$
 Q=\operatorname{Tr}(u+Ea)+\lambda
$$
is in $\{1,2\}$, as is the share for the other side. Write $\theta$ for the quadratic coefficient of $u$ in the basis $1,a,a^2$. That of $v$ is $1-\theta$, and neither is zero. We will use [Band.md](Band.md) since $u+v$ has quadratic coefficient one.

### The first possible change of the copies

Let $F,P,R$ and $J,Q_1,S$ be the indicators of the two unit and light classes in the order $1,a,u$ and $1,b,v$. Put $D=FJ$. Compare
$$
 x^{-f}P,\quad x^{-f}Q_1,\quad x^{-2f}R,\quad x^{-2f}S
 \qquad\text{with}\qquad
 F,\quad J,\quad F,\quad J
$$
through degrees less than $f$. At zero the copies agree. If they first differ at $d$ in $0<d<f$, the changes in the first two are equal by $PJ=FQ_1$ below $2f$. Their common value $\delta$ is zero or one: two negative changes would require $F_d=J_d=1$, violating unique unit pairs. If $\delta=1$, then $D_d=0$, since $i_{f+d}=j_{f+d}=D_d+1$.

At $2f+d$, one has
$$
 k=D_d+2\delta,\quad r=D_d+R_{2f+d}-F_d,\quad y=D_d+S_{2f+d}-J_d.
$$
Here $\theta r+(1-\theta)y=k$ since no $ub,av,uv$ can contribute yet. If $\delta=1$, the possibilities are $(r,y)=(1,0),(0,1)$, and interchanging the two dice if necessary gives the first situation and $\theta=2$. If $\delta=0$, the two changes in $r,y$ must be opposite as both are in $\{-1,0,1\}$ and at least one is nonzero. Thus $\theta=1/2$ and the counts are $k=1$ and $\{r,y\}=\{0,2\}$.

**Case $\delta=1$.** We have $u=1-2w-ia-jb$. Thus
$$
 Q=3-3\lambda+(E-i)T-j(3-T)\ge1.
$$
It follows that $E-i\ge2$, so $a<1/2$. Now $2w+b>1$, forcing $j=0$. This gives $v=w+(i-E)a-Gb<0$, absurd.

**Case $\delta=0$.** Orient the dice with $T=1$. Let $Z$ be the doubled weight among $u,v$. Then $2Z=1-w-ia-jb$. Because $2\operatorname{Tr}Z=3-2\lambda-i-2j$ is even, $i$ is odd, at least one, and $j=0$. If $Z=v$, both shares are nonzero at this row and the adjusted share of $ia$ is $i+\lambda\ge3$, contradicting [Band.md, (1)](Band.md). Hence $Z=u$.

We claim $E=0$. Otherwise $G=0$, so both $u,v$ have constant coefficient $1/2$ in the cubic basis. At any nonunit row below $3f$, the quadratic coordinate gives $r+y=2k$ and the constant coordinate gives $j+k=1$. Hence $k\le1$. The first two copies then agree throughout the block below $f$: at a first discrepancy of these two alone, $\delta=1$ forces $k=2$ as before. In particular $E=0$ since $P_{2f}=0$ and $D_f=0$. This proves the claim.

Now $Q=(3-i)/2\ge1$ gives $i=1$. Hence $u=b^2/2$, $v=1-(1+G)b+b^2/2$. The norm of $b$ is a multiple of four since $u$ is an algebraic integer and $N(b)^2=8N(u)$, where $N(\cdot)$ denotes the absolute norm. At $3f+d$, the products $RQ_1$ and $PS$ give $\ell=2$, $g=0$ by the four copies up to $d$ and the changes already computed. There is no $uv$ yet. Thus $2ub=b^3$ occurs and all extra terms are $a,b,u,v,w$. In the basis $1,b,b^2$ these extra terms have nonnegative constant coordinates, whereas $b^3$ has constant coordinate $N(b)\ge4$. Impossible.

### Reading the first two complete rows

The copies therefore agree through all degrees below $f$. At $2f$ this gives $E=G=0$, since $P_{2f}=(Q_1)_{2f}=0$ and $D_f=0$. At $3f$, $k=0$ and $r=R_{3f}$, $y=S_{3f}$ are bits. At $4f$ we have
$$
 k_{4f}=i_{3f}+j_{3f},\quad \ell_{4f}=r_{3f},\quad g_{4f}=y_{3f},\quad z_{4f}=1.
$$
For instance
$$
 P Q_1=x^f(PJ+FQ_1)-x^{2f}D+(P-x^fF)(Q_1-x^fJ).
$$
The error product starts after $4f$, and $D_f=D_{2f}=0$. The same calculation with shifts $2f,f$ yields the two other mixed counts.

At $3f$ the equation is
$$
 ru+yv+ub+av+ia+jb=1. \tag{2}
$$
Both bits cannot be one since $ub+av\ge(1-w)\min(a,b)>w$.

**Exactly one bit.** Orient with $r=1$. Equation (2) gives
$$
 2u=1+a^2-j-i a/b.
$$
In particular $j\le1$. If $j=1$ we have $i=0$, $u=a^2/2$, $Q=T/2$, and hence $T=2$. At $4f$ the known terms are $w+ub+uv=a-a^3+a^4/4$. If $i',j',r',y'$ are its remaining counts, the constant and linear coordinates give
$$
 j'+y'=1+N/2,\qquad
 i'-j'-y'+1+L/2+N/4=0.
$$
This forces $i'=N/4-L/2<0$. If $i=j=0$, then $u=(1+a^2)/2$, $Q=(3+T)/2$, so $T=1$ and $v=b^2/2$. At $4f$ the known terms are $ub+uv=b-b^2/2+b^4/4$. Their constant in the basis $1,b,b^2$ is $N(b)/2\ge2$, since $\operatorname{Tr}b=2$ and $N(b)$ is divisible by four. Again the extras have nonnegative constants.

Suppose $i>0,j=0$. Write $M=N(b)=1-T+L-N$. Using $\operatorname{Tr}(1/b)=(3-2T+L)/M$ we obtain
$$
 M=\frac{i(3-2T+L)}{3+T+3i-2Q}\le\frac{3-2T+L}{3}.
$$
If $a\le1/2$, then $m(1/2)\ge0$, so $M\ge 7/8-3T/4+L/2$, which exceeds the displayed upper bound because $L\ge T+1$. Thus $a>1/2$ and $i=1$. Since $b$ divides $i$ in the ring of algebraic integers by the equation for $2u$, $M=1$. The trace formula gives $L=3+3T-2Q$. In all four choices of $(T,Q)$ we have $a\ge t^2$ where $t^3+t^2=1$: indeed $m(t^2)\le0$ by $N=1-T+L-1$, $L\ge2$ when $T=1$ and $L\ge5$ when $T=2$. Thus $b(1+a^2)\le a$, contrary to positivity of $u$.

**Both bits zero.** Orient so $a<1/2$. Now
$$
 u=\frac{b(1+a^2)-ia-jb}{1-2a}.
$$
If $j=1$ we have $i=0$, and otherwise $i\ge2$, because $v>0$ implies $ia+jb>a(1+b^2)$. Put $D_0=N(1-2a)=1-2T+4L-8N>0$. Long division gives
$$
 8u=4a^2-2a+3+4(i-j)+\frac{5-4i-4j}{1-2a}.
$$
Thus $D_0$ divides $(5-4i-4j)^3$. Taking traces gives
$$
 (8Q-2T-9-12(i-j))D_0=(5-4i-4j)(3-4T+4L).
$$
If $i\ge2$, the ratio $D_0/(3-4T+4L)$ is strictly less than $1/3$, so $N>(4L-T)/12$. Since $T\le2$ and $N$ is integral this yields $N\ge L/3$. But $N=a(L-Ta+a^2)<a L$, hence $a>1/3$ and $i=2$. The two choices $(i,j)=(2,0),(0,1)$ now leave only nine possibilities for $(T,L,N,Q,D_0,i,j)$, by $D_0\mid 27$ or $D_0\mid 1$. The [integer verifier](early.py) checks that each has $u\le0$ or $v\le0$. This proves that $p=q=2f$ is impossible.
