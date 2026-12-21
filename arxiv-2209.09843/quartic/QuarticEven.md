# The even mixed coefficient in the early quartic splits

Use the hypotheses and notation of [QuarticEarly.md](QuarticEarly.md). In particular $p=f+d<2f$, the weights $1,a,u,a^2$ are independent, and we suppose $u+c=1-ha-gb$ with $h+g=1$. Assume $\mu=2\ell(au)$ is even. This note and [QuarticSplit.md](QuarticSplit.md) together leave only
$$
                     2p<3f,\qquad \ell((u-ga)^2)=-1.
$$
All representation counts below are unrestricted unless bounded by a proved inequality.

## 1. Common coordinates

Put
$$
 P'=P+gR,\quad Q'=Q+hS,\quad v=u-ga,\quad
 t=P'/F,\quad y=R/F,\quad \gamma=\ell(v^2).
$$
The two primed indicators are binary and
$$
 A=F+aP'+vR,\qquad B=J+bQ'-vS+wW.
$$
We have $v=u\in(0,b)$ if $h=1$ and $v=-c\in(-a,0)$ if $g=1$. The trace is denoted by $U=\operatorname{Tr}v$ in this note. Both $T=\operatorname{Tr}a$ and $T+U$ are in $\{1,2\}$ by the first shares at $f,p$. The parity result (7) of QuarticEarly and (3) there give $\ell(av)=0$ and
$$
             (a-s)v=m_1a+m_2 b
$$
with $s,m_1,m_2$ integers. For explicit formulas use the counts
$$
 (E,G,H,K)=[(P'J,FQ',RJ,FS)]_{2f},\qquad
 (i,j,r,l)=[(P'J,FQ',RJ,FS)]_{f+p}.
$$
At $2f$ we have
$$
       w=1-ab-Ea-Gb-(H-K)v .
$$
At $f+p$ the products involving two lighter classes in these coordinates are $ab,vb,-av$ once each, and $[FW]_{f+p}=1$. Indeed from the original counts $[PQ]_{f+p}=0$, $[RQ]_{f+p}=[PS]_{f+p}=1$. Hence
$$
   m_1=(i-E)/2,\qquad m_2=(j-G)/2,\qquad
   s=(1+r-l-H+K)/2.
 \tag{1}
$$
The adjusted first share at $2f$ has trace
$$
 Q=TE+UH+L-(T-1)\ \in\ \{0,1,2\},
 \tag{2}
$$
which is positive if $E+H>0$. The other adjusted trace is at least two by the multiplicity bound, since it includes $w$.

Write $t_0=m_1-m_2,\ z=t_0s+m_2$. Equations (16)–(17) in QuarticSplit involve only multiplication in this basis, so give
$$
 z\ne0,\quad \gamma\ne0,\quad
 m(s)=-z^2/\gamma,\quad \gamma\mid z,\quad
 m'(s)=(4t_0-U)m(s)/z,
 \tag{3}
$$
$$
 L=-a^2+(T-2s)a-3s^2+2Ts+
              (v-t_0)(3t_0-U+v)/\gamma .
 \tag{4}
$$
Here $m(X)=X^4-TX^3+LX^2-MX+N$. In fact $v=t_0+z/(a-s)$, so $z=0$ is impossible by independence.

We also have
$$
 Q'/J=t+O(x^{2f}),\quad S/J=y+O(x^{2f}),\quad
 W/J=t^2+\gamma y^2+\tau t^3-3t_0t^2y+O(x^{2f+p+1}),\qquad
 \tau=1-T+s .
 \tag{5}
$$
For this last term note that $-v$ is either $c-b$ or $c$, whose coordinate on the unit in the second basis is zero. Also $\ell(a^2v)=t_0$. The expansions follow from (2) of QuarticEarly.

## 2. The first split, except a short spacing with negative $\gamma$

Assume $g=1$ so $v=-c$. Take either $2p\ge3f$ or $2p<3f,\gamma>0$. We give the details affected by the sign change from QuarticSplit.

The primary copies give $t=x^f+O(x^{2f})$ and $E=P'_{2f}\le1,\ G=0,\ H\le E$. For $2p\ge3f$ the first change before offset $f$ would give $W_{2f+i}=J_i+2t_{f+i}$, impossible. If $2p<3f$ and $\gamma>0$, this comparison works for offsets below $2d$. At $2d$ the common change $\delta=t_{f+2d}$ in the two copies of $P',Q'$ is nonnegative, and $J_{2d}+2\delta+\gamma$ is binary. Thus $\delta=0,\gamma=1$. At a first change $\delta=t_{f+2d+j}$ or $\epsilon=y_{p+j}$ for $0<j<f-2d$ we have $\delta,\epsilon\ge0$ from the two pairs of copies, while $W_{2p+j}=J_{2d+j}+J_j+2\delta+2\epsilon$. This proves the claim.

Consequently $m_1,m_2\ge0$ and
$$
 0<c=(m_1 a+m_2 b)/(s-a)<a.
$$
The two integers cannot both vanish. Therefore $s\ge2$ and $0\le m_1<s$. For $s=1$ a positive $m_1$ gives $c\ge a/b$ and a positive $m_2$ gives $c\ge1$. Put $e=W_{3f}$. In this branch
$$
 e=2E+1-T+s+
 \begin{cases}
   0 & 2p>3f,\\
   \gamma & 2p=3f,\\
   J_{f-2d}+2y_{p+f-2d} & 2p<3f,\ \gamma>0.
 \end{cases}
$$
The last line is nonnegative by the accompanying copies of $R,S$. In the first line $|\gamma|\le3$ by the same first change comparison as in §2 of QuarticSplit. Indeed at offsets between $f$ and $2d$ the baseline $J_i+eJ_{i-f}$ is binary since the copies of $Q'$ exclude units differing by $f$. The change in $t$ at offset $2d$ has absolute value at most one by the corresponding copies of $P'$.

If $2p=3f$ and $|\gamma|\ge2$, repeat the comparison through the next block. For $0<j<d$ the first changes $\delta=t_{4d+j},\epsilon=y_{3d+j}$ have $0\le\delta,\epsilon\le1$. The baselines for $P',Q'$ are $F_{2d+j}+E F_j,J_{2d+j}$, which cannot both be positive as $F_j$ forces $P'_{2d+j}=1$. The baselines for $R,S$ are $F_j,J_j$. Now
$$
                 W_{6d+j}=J_{2d+j}+eJ_j+2\delta+2\gamma\epsilon.
$$
The two indicated unit digits cannot coexist. Thus both changes vanish. It follows that $i=P'_{5d}\le1$ and $j=Q'_{5d}\le1$, since $F_d=1,J_d=0,Q'_{4d}=0$ and $[FJ]_{3d}=0$. This makes $m_1=m_2=0$, impossible.

We are left with $2\le s\le T+1,\ E=H=0,\ 1\le|\gamma|\le3$, and $\gamma=-1$ if $s>T$. Thus $T-1\le L\le T+1$. Equation (4) bounds $|t_0|\le6$. Indeed $|(v-t_0)(3t_0-U+v)|\le 3(3+1+6+27)=111$, whereas $|t_0|\ge7$ would require a value greater than $6\cdot19$.

The check $first_split$ in [quartic_even.py](quartic_even.py) uses (3) to determine $M,N$. It encloses the quartic on each of the 128 closed subintervals of equal length of $[0,1]$ by bounding terms separately, discarding intervals where it cannot vanish. On each of the twelve candidate intervals the lower bound on $c$ from its displayed expression violates $c<a$ or
$$
             (2s-1-2m_1)c\le Kc<1-ab .
$$
This follows because $K=2s-1-r+l\ge2s-1-i$ and $i=2m_1$.

## 3. Either split with $2p<3f$ and negative $\gamma$

Here the first copy comparison works through offsets strictly below $2d$. At offset $2d$ the common change $\delta=t_{f+2d}$ belongs to $\{0,1\}$. If it is one, $F_{2d}=J_{2d}=0$. Thus $J_{2d}+2\delta+\gamma$ binary gives $\gamma=-1,-2$. We shall exclude $-2$. In this case $\delta=1$.

### The next copies

Write $D=FJ$ in this section. We claim
$$
 t=x^f(1+x^{2d})+O(x^{2f}),\qquad
 y=x^p+O(x^{2f-d}).
 \tag{6}
$$
At a first change $\delta=t_{f+2d+i}$ or $\epsilon=y_{p+i}$ with $0<i<f-2d$ we have $\epsilon\ge0$ by the two copies of $R,S$, and
$$
 W_{2p+i}=J_{2d+i}+J_{i-2d}+2\delta-4\epsilon .
$$
Use zero for negative indices. Also
$$
   P'_{f+2d+i}=F_{2d+i}+F_i+\delta,\qquad
   Q'_{f+2d+i}=J_{2d+i}+J_i+\delta .
$$
If $\epsilon>0$ then $\delta=1$ and both unit terms in $W$ must be one, contradicting the formula for $Q'$. If $\delta<0$, both unit terms in $W$ must again be one, and $F_i=1$ by the formula for $P'$. But then $[FQ']_{f+i}=D_i+D_{i-2d}\ge2$. This is impossible. Every early row involving any lighter class consists of the primary pair or the split, so $FQ'$ counts at most one below $2f$. This proves (6).

It follows that $E\le2,\ G\le1$, since
$$
 E=P'_{2f}+D_{f-2d}-F_{f-2d},\qquad
 G=D_{f-2d}-J_{f-2d}.
$$
At $3f$ put $\delta=t_{2f}=P'_{2f}-F_{f-2d}$ and $\epsilon=y_{2f-d}$. The latter is zero or one by the two copies. Equation (5) gives
$$
          W_{3f}=J_{f-4d}+2\delta-4\epsilon+1-T+s,
$$
so $-3\le s\le8$.

### A count that need not be a bit

In the first split $H\le E$. For $h=1$ we also need an upper bound on $H$, which could include many representations. At $n=2f+p=3f+d$ one has by (6)
$$
 [Dt^2]_n=2i+D_{f-3d},\qquad
 [Dt^3]_n=1,\qquad [Dt^2 y]_n=1 .
$$
For the first equality, expand the square about $x^f(1+x^{2d})$. The error has square starting at $4f$, while $[Dt]_{f+p}=i$ and $D_{f+d}=0$. Further, in this split $S/J=y+(K-H)t^2+O(x^{2f+1})$ by expanding in the second basis at $2f$. Therefore
$$
               [D y^2]_n=[RS]_n+H-K\ge H-K .
$$
Inserting the four comparisons in (5), multiplied by $D$, yields
$$
 0\le [FW]_n\le 2i+1-2(H-K)+1-T+s-3t_0 .
$$
Since $K\le G$ in this split, we obtain
$$
                  2H\le 2E+1+2G+1-T+s+m_1+3m_2 .
 \tag{7}
$$

### Arithmetic check

In both splits $m_1\ge-1,m_2\ge0$ by (1). Since $m_2=(a-s)v-t_0a$ we have $m_2\le |s|+|t_0|$. Together with (7) or $H\le E$ this implies $H\le26+3|t_0|$. By (2), $|L|\le35+3|t_0|$. If $|t_0|\ge16$, equation (4) would require
$$
 (|t_0|-1)(3|t_0|-2)\le 2(35+1+18+192+32)+6|t_0|,
$$
which fails already at sixteen and thereafter. Thus $|t_0|\le15$.

The check $minus_two$ tests these ranges and (3). It also uses the immediate necessary conditions
$$
 \min(m_1,m_2)<\max(|s|,|1-s|),\qquad
 |2(L+3s^2-2Ts)+3t_0^2-Ut_0|
       \le2(1+|T-2s|)+2|t_0|+2
$$
from (1) and (4), respectively. For each of the 232 candidate intervals surviving the quartic comparison it bounds both sides of
$$
                  m_1 a+m_2(1-a)=(a-s)v
$$
using the endpoints of the interval and $0<v<1-a$, or $-a<v<0$ with $H\le E$. Since $a,v$ are strictly interior, touching bounds also exclude a solution. There are no survivors. This leaves only the case $\gamma=-1$ as claimed.

