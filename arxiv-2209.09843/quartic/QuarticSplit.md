# More early quartic exclusions

Keep the assumptions and notation of [QuarticEarly.md](QuarticEarly.md), especially equations (1)–(9). Thus $p=f+d<2f$ and $1,a,u,a^2$ are independent. This note concerns the two possible splits $u+c=a$ and $u+c=b$. It proves the following additional exclusions.

* In the first split, $\mu=3$ is impossible.
* In the second split, $\mu=0$ is impossible when $2p\ge3f$. For $2p<3f$ the same conclusion holds if $\gamma=\ell(u^2)>0$.

See [the guide](EarlyGuide.md) for the other branches. The two arithmetic checks use [quartic_split.py](quartic_split.py) with the Python standard library.

## 1. The first split with odd $\mu$

Assume $g=1,h=0,\mu=3$. We are in (9), so $f=2d,p=3d,T=1$ and $U=\operatorname{Tr}u=1,2$. Indeed the first share at $p$ is $u$. Replace the primary indicator by $P'=P+R$ and $u$ by $v=u-a=-c$, so
$$
 A=F+aP'+vR,\qquad B=J+bQ-vS+wW.
$$
This is only a change of coordinates. The new primary indicator is still binary. In this section $t=P'/F$ and $y=R/F$. The normal coordinate $\ell$ is unchanged, and $2\ell(av)=1$. Use $I,B_0,D,\gamma$ in (5)–(8) for this new basis with $v$ in place of $u$, so the new $\mu$ is one and $B_0$ is still odd.

Here $F_d=1,J_d=0$. Since $P'_{3d}=1$, we have $t=x^{2d}+O(x^{3d+1})$. The proof of the primary copies and the characteristic-two congruence in §3 of QuarticEarly applies without change to these coordinates. Indeed $Q/J=t+O(x^{4d})$, $S/J=y+O(x^{4d})$, $W/J=t^2+ty+O(x^{6d})$, and the only use of $R$ in that argument is its binarity. Thus $I$ is odd, $t=x^{2d}+O(x^{4d})$ and $y=x^{3d}+O(x^{4d})$.

Write $E=P'_{4d}$ and $H=R_{4d}$, so $0\le H\le E\le1$. We have $[P'J]_{4d}=E$, $[RJ]_{4d}=H$, $[FQ]_{4d}=0$, $[FS]_{4d}=1$ using $F_d=1$. Consequently
$$
 w=1-ab-Ea-(H-1)v,\qquad t_{4d}=E,\qquad y_{4d}=H-1.
$$
The proof in QuarticEarly of $t_{4d+k}=0$ for $0<k<d$ still applies. In detail $[Q/J]_{4d}=[S/J]_{4d}=0$ since $J_{2d}=J_d=0$. At a first change $\delta=t_{4d+k}$ the two baselines $F_{2d+k}+E F_k,J_{2d+k}$ cannot both be positive, so $\delta\ge0$. The coefficient of $W$ at $6d+k$ is again $J_{2d+k}+W_{6d}J_k+2\delta+S_{4d+k}$. The expansion proving that formula is unchanged through degrees less than $7d$.

Thus $i=[P'J]_{5d}=P'_{5d}$ is a bit, $[FQ]_{5d}=0$ since $W_{5d}=1$, and $[FW]_{5d}=2$. The products of two lighter classes in the new coordinates are $ab,vb,-av$ once each. Their sum is the original $ub+ac$. Substituting the formula for $w$ gives
$$
                 I=i-1-2E,\qquad D=1 .
$$
Hence $i=0$. At $6d$ the expansion of $W/J$ gives
$$
 e=W_{6d}=2E+H-1+\gamma+B_0/2 .
$$
Now $\chi(v^2)=U-1-I-1/2$ by taking the trace of multiplication by $v$. Equation (2) gives $a^3-v^2\in\mathcal L$. Therefore $2\chi(a^3)$ is integral and (8) gives
$$
 q=1-4\gamma=h_0+2B_0,\quad h_0=8E+4H-3-4e,\quad
 q\mid R_0=B_0^2+2IB_0+4,\quad N_z=R_0^2/q .
$$
It follows that $q$ divides $h_0^2-4Ih_0+16$, nonzero for both possibilities $I=-1,-3$. By the adjusted trace at $4d$ we have $L\in\{0,1,2\}$ if $E=0$, $L\in\{0,1\}$ if $(E,H)=(1,0)$ and $L\in\{1-U,2-U\}$ if $E=H=1$. In fact the opposite adjusted trace is at least two by the multiplicity bound, and the two adjusted traces add to four even when a share vanishes.

For $x_0=B_0/2$ we have
$$
        m(x_0)=N_z/16,\qquad
        4(U-1)=2+8I+4B_0-8R_0\,m'(x_0)/N_z.
$$
The check $odd_split$ determines $M,N$ exactly. After excluding nonintegral values and roots at zero or one, seven cases remain. Each satisfies $N>1+\max(0,M)+\max(0,-L)$, impossible for a root in $(0,1)$.

## 2. The second split with even $\mu$

Assume $h=1,g=0,\mu=0$. Now $c=b-u$ and $J_d=1,F_d=0$. Let $Q'=Q+S$ and $T=\operatorname{Tr}a,\ U=\operatorname{Tr}u$. As at the start of QuarticEarly, both $T$ and $T+U$ belong to $\{1,2\}$ by the first shares at $f,p$. Write $\lambda=L-\binom T2$. For $t=P/F,y=R/F$,
$$
 Q'/J=t+O(x^{2f}),\qquad S/J=y+O(x^{2f}),
 \qquad W/J=t^2+\gamma y^2+\tau t^3+O(x^{2f+p}),
 \quad \tau=1-T+B_0/2.
 \tag{10}
$$
The last expansion follows from (2) and (6). Its coefficient at $t^3$ includes one from dividing by the first coordinate on $1,b,c,w$.

### Copies and bounds on the normal coordinates

We first show that in each of the ranges under consideration
$$
 t=x^f+O(x^{2f}),\qquad E=P_{2f}\le1,\qquad G=K=0.
 \tag{11}
$$
For $2p\ge3f$ the first assertion follows at once from (10) by a first change below offset $f$. If $2p<3f$ and $\gamma>0$, the same argument gives the copies below offset $2d$. At offset $2d$, $\delta=t_{f+2d}$ is nonnegative since $P_{f+2d}=F_{2d}+\delta$ and $Q'_{f+2d}=J_{2d}+\delta$. Thus $W_{2p}=J_{2d}+2\delta+\gamma$ forces $\gamma=1,\delta=0$. In this branch $\gamma$ is an integer by §2 of QuarticEarly.

Continue to compare $t$ with $x^f$ and $y$ with $x^p$. For $0<j<f-2d$ suppose either $\delta=t_{f+2d+j}$ or $\epsilon=y_{p+j}$ first differs from zero. Both are nonnegative from the two pairs of binary copies $P,Q'$ and $R,S$. But
$$
                W_{2p+j}=J_{2d+j}+J_j+2\delta+2\epsilon
$$
is binary. This proves the primary copies and the accompanying copies of $y$ in this range. Now $[FJ]_f=0$ and $W_{2f}=1$ give the remaining assertions of (11).

Set $s=B_0/2$, integral by the parity proof. Write $e=W_{3f}$. For $2p>3f$ equation (10) gives
$$
                 e=2E+1-T+s .
$$
Also $|\gamma|\le3$. Indeed below offsets $2d$ the only terms of $t/x^f$ are one and $E x^f$. At a first change at offset $i$ with $f<i<2d$ we would have $W_{2f+i}=J_i+e J_{i-f}+2t_{f+i}$. The two units cannot coexist by the first copies of $Q'$. At offset $2d$,
$$
 W_{2p}=J_{2d}+e J_{2d-f}+2t_{f+2d}+\gamma ,
 \quad
 t_{f+2d}=P_{f+2d}-F_{2d}-E F_{2d-f}.
$$
The same unit exclusion applies on either side, proving the bound.

For $2p<3f$ and $\gamma>0$ we have instead
$$
                 e=2E+1-T+s+J_{f-2d}+2 y_{p+f-2d}.
$$
The last two terms together are in $\{0,1,2\}$, by the accompanying copies of $R,S$ up to that last change. For $2p=3f$ the corresponding expression is
$$
                  e=2E+1-T+s+\gamma .
$$

### Positivity and the two integer parameters

Use $j,r$ from (4), and call the count denoted there by $s$ now $l$. In this branch $Z=1$. Subtract the row at $2f$ from the row at $f+p$. Equation (5) and even $I,B_0,D$ give
$$
     (a-s)u=m_1 a+m_2 b,\qquad
     m_1=(i-E)/2,\quad m_2=(j+l)/2,\quad
     s=(1+r-l-H)/2 .
 \tag{12}
$$
Here $m_1,m_2$ are nonnegative integers, since $E\le1$. They cannot both vanish. Thus $s\le-1$ by $0<u<b$. Put $k=-s$.

If $m_1>0$ then $i\ge2$, so $j=0$. Also $l=0$ since
$$
           ub+ac=b^2+(2a-1)c,\qquad
           2a+b^2+(2a-1+l)c>1\quad(l\ge1).
$$
Thus $m_2=0$. If $m_2>0$ then $m_1=0$, $i=E$,
$$
      u=m_2 b/(a+k),\qquad 1\le m_2\le k,\qquad
      H=1+r+2k-l\ge 1+2k-2m_2.
$$
The case $E=1$ is impossible here. Then $w=b^2-Hu>0$ would require
$$
             k\le(1+2k-2m_2)m_2\le Hm_2<b(a+k)<k .
$$

We can settle the coincidence $2p=3f$ with $\gamma>0$ directly. For $0<j<d$ take a first change $\delta=t_{4d+j}$ or $\epsilon=y_{3d+j}$ away from zero. Both changes are nonnegative. For $\epsilon$ this follows from the copies of $R,S$. For $\delta$ the two baselines are $F_{2d+j}+E F_j$ and $J_{2d+j}$ as $Q'_{4d}=J_{2d}=0$, and cannot both be positive. But
$$
            W_{6d+j}=J_{2d+j}+e J_j+2\delta+2\gamma\epsilon .
$$
Thus neither change occurs. Since $W_{5d}=1$ we get $j+l=[FQ']_{5d}=0$, while $i=P_{5d}+E$, making both $m_1,m_2$ zero. In the coincidence $\gamma$ cannot be zero by (8) and independence, so now $\gamma<0$ there.

The formulas for $e$ above therefore leave the following bounds in all branches still under consideration.
$$
 1\le k\le 2+2E,\qquad
 1\le|\gamma|\le3,\qquad
 \gamma=1\ \text{if } E=0\text{ or }k>2.
 \tag{13}
$$
In particular, when $2p=3f$ and $\gamma<0$ we must have $E=T=k=1,e=0,\gamma=-1$.

### An adjusted share

We only need this step when $m_1>0$. The first share at $2f$ has adjusted trace
$$
           q_0=TE+UH+\lambda\in\{1,2\}.
$$
In fact $H=1+r+2k\ge3$ and the opposite share includes $w$. At $n=f+p$ both shares are again positive. We claim that
$$
 q_1=q_0+T m_1-U(k+1)+\min(0,U)
 \ \le2,\qquad q_1\ge1\ \text{if }U\ge0.
 \tag{14}
$$

Here are the details of this extension of [the second trace band](../cubic/Band.md). In this subsection use $\widehat A,\widehat B$ for the dice obtained by reversing the primitive parts as there, and hats for their indicators. Put $\widehat C=\widehat A\widehat B$. Below $2f$ all nonunit rows in either orientation consist of a pair $a,b$ or a split $a+u,c$. Indeed $w$ is outside the span of the other weights, and independence of $1,a,u$ gives exactly these choices. In the reverse orientation the first light pair must be $a,b$. In particular each early nonunit row has two strictly positive shares.

The unit indicators agree with their hatted versions below $2f$. To verify this, let $J_j$ for $j=1,2$ be the binary product obtained by flipping all active rational factors of multiplicity $j$ on the $A$ side. The first-order norm comparison gives
$$
 J_1+J_2=C+\widehat C,\qquad
 \operatorname{Tr}(A\widehat B)=C+2\widehat C+J_1,\qquad
 \operatorname{Tr}(\widehat A B)=2C+\widehat C+J_2
 \pmod{x^{2f}}.
$$
A nonunit row transfers its two parts separately into the crossed products, so there are no unit pairs in either product or either orientation there, by crossing as in Band. If neither orientation has a nonunit row, both crossed products have digits zero or one. The displayed formulas force all four digits to agree. Thus all four products of unit indicators agree below $2f$, giving the assertion by division.

Let $X=aPJ+uRJ$ and set $Z=PJ$. Below $2f$ these give the weight of the first share and the indicator of a nonunit row. Write $D_X=\widehat X-X,\ D_Z=\widehat Z-Z$, truncated below $2f$. Through degrees below $3f$ we have
$$
 \operatorname{Tr}(A\widehat B)
 = C+2\widehat C+J_1+
    (D_Z\operatorname{Tr}D_X-D_Z^2-e_2(D_X))/C,
 \tag{15}
$$
where $e_2$ denotes the second elementary symmetric function on the four conjugates. To check this write $Z_j=J_j-C$. Then $Z_1+Z_2=D_Z$ and $Z_1+2Z_2=\operatorname{Tr}D_X$ below $2f$. Expand the norm of $A\widehat B/C$, which equals $(J_1/C)^3(J_2/C)^2$. Its second-order comparison for the trace contributes
$$
 [3Z_1^2+6 Z_1 Z_2+Z_2^2-e_2(D_Z-D_X)]/C.
$$
The linear part is $3J_1+2J_2-C$. Substituting $J_1+J_2=C+\widehat C-Z_1 Z_2/C$ gives (15).

At $n$ the two positive shares exclude all unit and one-light contributions to $\widehat C_n$ by crossing. No two-light combination alone can give one either. In fact in $1,a,u,a^2$ the $u$ coordinates of $ub,ac,uc$ are $1+k,k,1+k-U+2m_1$, all positive. This uses (12) and $\chi(u^2)=U-2m_1$ by the trace of multiplication by $u$. The remaining weight $ab$ is irrational and $w$ cannot participate in a double product below $3f$, since its first reverse occurrence is at least $2f$ by independence. Thus $\widehat C_n=0$.

For precision, the quadratic form in (15) assigns two early first-share weights $v,z\in\{a,a+u\}$ the bilinear coefficient
$$
       q(v,z)=(\operatorname{Tr}(vz)-\min(\operatorname{Tr}v,\operatorname{Tr}z))/2 .
$$
This follows by polarization since their traces are one or two. To read its convolution divide by $FJ$ in place of $C$, which agrees below $f$. The two row indicators are $(P-R)J=FQ$ and $RJ=FS$ below $2f$, and similarly with hats. Here $P-R$ is a signed polynomial. Thus same-orientation terms are evaluated on products of the two class polynomials $P-R,R$ with $Q,S$. The unhatted contribution at $n$ is
$$
  -\lambda+\operatorname{Tr}(au)-\min(0,U)
$$
since $[P(Q+S)]_n=[PS]_n=[R(Q+S)]_n=1$ and $[RS]_n=0$. The hatted contribution is zero by $\widehat C_n=0$. In the crossed part only $P$ can occur on the first die since pairing $R$ with either hatted class is too late. More explicitly the crossed terms are $-2q(a,a)[P\widehat Q]_n-2q(a,a+u)[P\widehat S]_n$. On the left of (15) the corresponding trace contributions are $\operatorname{Tr}(ab)[P\widehat Q]_n+\operatorname{Tr}(ac)[P\widehat S]_n$. After subtraction the remaining crossed correction is $\min(0,U)[P\widehat S]_n$, nonpositive and zero for $U\ge0$.

Consequently
$$
 \operatorname{Tr}(ia+ru)+\lambda-\operatorname{Tr}(au)+\min(0,U)
     = 1+[J_1]_n+\min(0,U)[P\widehat S]_n .
$$
By (12) this is exactly (14).

### Finite arithmetic

Write $t_0=m_1-m_2,\ z=t_0s+m_2$. Then $u=t_0+z/(a-s)$ with $z\ne0$, and
$$
 m(s)=-z^2/\gamma,\qquad
 \gamma\mid z,\qquad
 m'(s)=(4t_0-U)m(s)/z.
 \tag{16}
$$
The first identity follows from (8). For divisibility note $\chi(a^3)=-m(s)/z$ is integral by (2), or by $a^3-u^2\in\mathcal L$ and $\chi(u^2)=U-2t_0$ in the coincident case. The derivative formula follows by taking the trace of $u$. Taylor expansion at $s$ in $m(a)=0$ gives
$$
 L=-a^2+(2k+T)a-3k^2-2Tk+
              (u-t_0)(3t_0-U+u)/\gamma.
 \tag{17}
$$

If $m_1>0$ then $U=-1$ is impossible by (14). If $U=0$, (14) forces $T=m_1=1$, and $L=q_0-E\ge0$. But the first four terms on the right of (17) have sum at most $-3$, and the final term has absolute value less than three, a contradiction. If $m_2>0$ then $E=0,\gamma=1$. Here $U\le0$ gives $L\ge0$ since $H>0$, again impossible by (17), whose last term is now negative.

Thus $T=U=1$. For $m_1>0$, (14) gives $k\le t_0\le k+2$. For $m_2>0$, $-k\le t_0\le-1$. In either case $L=q_0-E-H$ with $q_0=1,2$. Equations (13), (17), $k\le4$ and $|t_0|\le6$ give $H\le200$. For example $|(u-t_0)(3t_0-1+u)|<7\cdot19$ and the first four terms in (17) are greater than $-57$.

For each choice the check $even_split$ uses (16) to determine $M,N$. For $t_0>0$, positivity of $w=1-ab-Ea-Hu$ implies $a<(k+1-E)/(Ht_0)$. When $E=1$ use $b^2(a+k)<k$. For $t_0<0$ we have $1-a<(k+1)/(-Ht_0)$ from $Hu<1$. On each resulting interval intersected with $[0,1]$ the checker bounds $N-Mx+Lx^2-x^3(1-x)$ away from zero by bounding its terms separately. This finishes the stated cases.

