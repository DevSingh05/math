# An early complementary pair in the independent quartic case

Consider a putative unfair pair in [the three-against-four reduction](../quintic/ThreeFour.md), with quartic coefficient field and linearly independent weights on each die. Normalize and reflect as there, so the first lighter label $f$ comes earlier than the first lighter label from the opposite end. Write
$$
 A=F+aP+uR,\quad B=J+bQ+cS+wW,\quad AB=C,
 \qquad a+b=1,
$$
using disjoint binary indicators in order of first appearance. Assume $p=\min\operatorname{supp}R<2f$ and
$$
                   1,a,u,a^2\quad\text{are independent}.
$$

**Proposed exclusion.** Under these assumptions $u+c=1$ is impossible. More generally, $u+c=1-ha-gb$, where $(h,g)\in\{(0,0),(1,0),(0,1)\}$. In the two cases not covered by the exclusion we also obtain restrictions on the multiplication table. All sum multiplicities are allowed.

## 1. The first three labels

Use [the independent trace bounds](../cubic/Shares.md). For this quartic problem the multiplicity of an active rational factor on the first die is at most two. Indeed divide $A$ by its largest monic rational divisor, also the gcd of its three indicators. At a root of an active factor, at most two conjugates of this reduced polynomial can vanish. Otherwise three conjugate lines
$$
                      X+a_iY+u_i Z=0
$$
are concurrent, using the reduced indicator values, not all zero by the gcd. The four lines are distinct because $a,u$ generate the field. By Galois transitivity every triple would be concurrent, impossible by the independent columns of the embedding matrix. Nonreciprocal factors in a binary polynomial are simple by [the reversal argument](../cubic/Trace.md). This proves the bound.

Consequently $T=\operatorname{Tr} a$ is 1 or 2. The same holds for $U=\operatorname{Tr}u$ if $u+c=1$. In fact at either index having just a complementary pair the crossed product for reversing the primitive part of $A$ has coefficient the second weight, by the argument in Shares. The gap between its trace and four equals the first weight's trace, strictly positive. It is the multiplicity of a single active factor by the reversal argument below $2f$. Also $a$ has degree four, as shown in [the reduction](../quintic/Smooth.md). Write its minimal polynomial as
$$
              m(X)=X^4-TX^3+LX^2-MX+N .
$$

At the first occurrence below $2f$ of any weight other than $1,a,b$ the other die must introduce another weight, by independence. This is $p$, with $R_p=S_p=1$. There are no products of two lighter weights there. Hence
$$
 u+c=1-ha-gb,\qquad h=[PJ]_p,\quad g=[FQ]_p .
$$
Here $[H]_n$ means the coefficient of $x^n$. At $2f$, the term $ab$ lies outside the rational span of $1,a,u$. Thus $W$ starts exactly at $2f$, and
$$
 w=1-ab-Ea-Gb-Hu-Kc,\qquad (E,G,H,K)=[(PJ,FQ,RJ,FS)]_{2f}.
 \tag{1}
$$
In particular $1,b,c,w$ and $1,a,u,a^2$ generate the same additive lattice $\mathcal L$.

Put $t=P/F,\ y=R/F$. Let $\ell$ be the coordinate of $a^2$ on $1,a,u,a^2$, also the coordinate of $w$ on $1,b,c,w$. The series
$$
              V=(1+at+uy)^{-1}=FB/C
              \ \in\ \mathcal L[[x]]
 \tag{2}
$$
is integral in either basis because the rational factor $F/C$ has integer series coefficients. Dividing its last three coordinates in the second basis by the first gives $Q/J,S/J,W/J$. We obtain
$$
 Q/J=t-(h-g)y+O(x^{2f}),\quad S/J=y+O(x^{2f}),\quad
 W/J=t^2+O(x^{f+p}).
$$
Write $d=p-f$. Through degrees less than $p$ we have $t=x^f$. At a first discrepancy $t_{f+i}$ for $0<i<d$ the coefficient of $W$ at $2f+i$ would be $J_i+2t_{f+i}$, impossible.

Thus $h=[FJ]_d-F_d$, $g=[FJ]_d-J_d$ as $P_p=Q_p=0$. The unit products are unique and a full total excludes every additional term. In particular $[FJ]_d$ is binary, $F_d,J_d$ cannot both be one and neither can $h,g$. It follows that
$$
           h=J_d,\qquad g=F_d,\qquad [FJ]_d=h+g.
$$
At $f+p$ the number $[PQ]_{f+p}=[FJ]_d-F_d-J_d$ is zero. The only products of two lighter weights there are $ub,ac$, once each. Put
$$
 \mu=2\ell(au),\qquad (i,j,r,s)=[(PJ,FQ,RJ,FS)]_{f+p}.
$$
The formula for $W/J$ through this index now includes the term $\mu ty$. Since $t_p=-F_d$ we have
$$
 W_{f+p}=h-2g+\mu\in\{0,1\},\qquad Z=[FW]_{f+p}=h-g+\mu .
 \tag{3}
$$
The full row reads
$$
          ia+jb+ru+sc+Zw+ub+ac=1.
 \tag{4}
$$
Expanding gives integers $A_1,B_1,D_1$ such that
$$
                    2au=\mu a^2+A_1 a+B_1 u+D_1 .
 \tag{5}
$$

## 2. Integral coordinates of products

Abbreviate $A_1,B_1,D_1$ to $I,B_0,D$ in the rest of the calculation. Write $\gamma=\ell(u^2)$. Taking the trace of multiplication by $a$ in the first basis and then multiplying (5) by $a$ and $u$ gives
$$
 \ell(a^3)=T-B_0/2,\qquad
 2\ell(a^2u)=\mu T+I,\qquad
 4\ell(au^2)=\mu^2T+2\mu I+2B_0\gamma .
 \tag{6}
$$
If $2p\ne3f$ then both $\ell(a^3)$ and $\gamma$ are integers. Indeed the next two terms in (2) after the known linear terms and $a^2t^2+2auty$ appear at $3f,2p$ in either order. They are $-a^3 t^3$ and $u^2 y^2$, and all earlier terms have integer coordinates. The same reasoning applies whenever the two displayed coordinates are known to be integral, even in the coincident case, yielding
$$
                    3\ell(a^2u),\quad 3\ell(au^2)\in\mathbb Z.
$$
These two terms enter at $2f+p,f+2p$. The only other power possibly required is $a^4$, whose $\ell$ coordinate is integral by $m$. In particular $B_0$ is even and
$$
           \mu T+I\equiv0\pmod2,\qquad
           \mu^2T+2\mu I\equiv0\pmod4.
 \tag{7}
$$
For odd $\mu$ this is impossible, since $T=1$ violates the second congruence and $T=2$ would require $I$ both even and odd. For even $\mu$ we get $I$ even, hence also $D$ even by (5) and algebraic integrality of $a,u$.

We record two identities for the coincidence $2p=3f$. Denote the coordinate of $u$ on $1,a,u,a^2$ by $\chi$. Put
$$
 z=2a-B_0,\quad R_0=\mu B_0^2+2IB_0+4D,\quad
 N_z=\mathrm{Norm}(z).
$$
Equation (5) gives
$$
        4u=2\mu a+2I+\mu B_0+R_0/z .
$$
Thus $R_0\ne0$ by independence. In $1,z,1/z,z^2$ the relation of degree four for $z$ gives $z^3$ with coefficient $-N_z$ at $1/z$ and $1/z^2$ with coefficient $-1/N_z$ at $z^2$. Therefore
$$
       \gamma=\frac{\mu^2-R_0^2/N_z}{4},\qquad
       \chi(a^3)=-\frac{N_z}{2R_0}.
 \tag{8}
$$
When $2p=3f$ we know $a^3-u^2\in\mathcal L$ by (2). If $B_0$ is even, both $\ell(a^3),\gamma$ are integral and (7) applies. For odd $B_0$, $N_z$ is odd. If $\mu$ is even then $R_0$ is even and $\gamma$ has odd denominator, impossible as $\ell(a^3)$ is half-integral. For odd $\mu$ we have $R_0^2\equiv1\pmod4$ and $N_z\equiv1-2T\pmod4$. Thus $T=2$ again gives an odd denominator. The only exception to (7) left is
$$
          2p=3f,\quad T=1,\quad B_0,\mu\ \text{odd}.
 \tag{9}
$$

## 3. Exact complementary weights

From here assume $h=g=0$, so $c=1-u$. By (3), $\mu=0$ or $1$. For $\mu=0$, (4) gives
$$
 I=1+i-j,\qquad B_0=1+r-s,\qquad D=j+s-1.
$$
All three are even by §2. Thus one of $i,j$ and one of $r,s$ is positive, since both positive in either pair would overfill the sum. The residual weight $1-ub-ac=au+bc$ is strictly smaller than either $a+c$ or $b+u$. Hence only $i,r$ or $j,s$ can be positive. This makes $j+s$ even, contradicting even $D$.

It remains to exclude (9) with $\mu=1$. We now have $f=2d,p=3d$. Recall
$$
      F_d=J_d=[FJ]_d=0,\qquad t=x^{2d}+O(x^{3d+1}).
$$

### Extending the primary copies

In fact $t=x^{2d}+O(x^{4d})$. At a first nonzero $t_{3d+j}$ for $0<j<d$ we would have
$$
 P_{3d+j}=F_{d+j}+t_{3d+j},\qquad Q_{3d+j}=J_{d+j}+t_{3d+j}.
$$
Thus $t_{3d+j}\ge0$ since $F,J$ have no common positive unit. Expanding $W/J=t^2+ty+O(x^{6d})$ gives
$$
 W_{5d+j}=J_{d+j}+2t_{3d+j}+S_{3d+j},
$$
using $S/J=y+O(x^{4d})$. This proves the claim by binarity.

### A congruence in characteristic two

Reduction modulo two is taken in the power basis of $a$ over the integers localized at 2. This is valid for $u$ since the norm of $2a-B_0$ is odd. Equation (5) gives $u=a^2+Ia+D$ modulo two. Each coefficient of $V$ has zero cubic coordinate modulo two by (2). In this paragraph only, reuse $H,K$ for auxiliary series. Thus
$$
 H+K a+y a^2,\qquad H=1+D y,\qquad K=t+I y,
$$
has an inverse with no cubic term. The three nonconstant coefficients of the product with this inverse give a homogeneous system with matrix
$$
 \begin{pmatrix}
 K&H&M y\\
 y&K&H+Ly\\
 0&y&K+y
 \end{pmatrix}.
$$
Its determinant $K^3+K^2y+L K y^2+H y^2+M y^3$ vanishes. Put $\rho=y/x^{3d}$. Dividing by $x^{6d}$ and using the primary copies gives
$$
        \rho^2+1+(I+1)x^d\rho=0 \pmod{2,x^{2d}}.
$$
If $I$ were even, the coefficient one at zero in $\rho$ would force a coefficient one at $d/2$, then at $d-d/4$ and so on. At the first nonintegral index this is impossible, since a square has zero coefficients at odd degrees in characteristic two. Thus $I$ is odd and $\rho$ agrees with one modulo two below degree $d$. A first actual change in that range could only be $\pm1$ by $R=Fy$. Hence
$$
                            y=x^{3d}+O(x^{4d}).
$$

### The rows at $4d,5d,6d$

The copies just proved give $G=K=0$ in (1), $E=P_{4d}$ and $H=R_{4d}$, with $E+H\le1$. Indeed $[FJ]_{2d}=[FJ]_{3d}=0$ and the same holds at $d$. We also have $W_{4d}=W_{5d}=1$.

We need $i=P_{5d}$ and $j=0$ in (4). For this it suffices to show $t_{4d+k}=0$ for $0<k<d$. At a first exception write $\delta=t_{4d+k}$. We have
$$
 P_{4d+k}=F_{2d+k}+E F_k+\delta,\qquad
 Q_{4d+k}=J_{2d+k}+\delta .
$$
Here $[Q/J]_{4d}=[S/J]_{4d}=0$ follows from the known copies, $J_d=J_{2d}=0$ and $W_{4d}=1$. The two baselines in this display cannot both be positive. In particular $F_k=J_{2d+k}=1$ would give $P_{2d+k}=1$ at a total filled by a unit. Hence $\delta\ge0$.

Writing $e=W_{6d}$ gives
$$
             W_{6d+k}=J_{2d+k}+e J_k+2\delta+S_{4d+k}.
$$
To see this, expand $W/J=t^2+ty+y^2\gamma+(1-\ell(a^3))t^3+O(x^{7d})$. The possible changes in $y$ at $4d+l$ with $0<l\le k$ contribute linearly from $ty$. After multiplication by $J$ these changes together with $J_{d+k}$ give $S_{4d+k}$, since $S/J=y+\mathrm{const}\cdot t^2+O(x^{5d})$. Thus $\delta=0$ by binarity. The desired counts now follow since $[FJ]_d=[FJ]_{3d}=0$ and $Q_{5d}=0$.

If $E=H=0$ then $w=1-ab$, while $ub+ac$ is a convex combination of $a,b$ and exceeds $ab$. So $E+H=1$. From (4) we have
$$
 I=i-E,\qquad B_0=1+r-s-H,\qquad D=s.
$$
If $H=1$ then $i=1$ by odd $I$ and $r-s$ is odd. Equation (4) gives
$$
                     ru+sc=a(2u-a-1)<u.
$$
The strict inequality follows from $(2a-1)u<a(1+a)$. Thus $r=0$ and $s\ge1$, forcing $c=ab/(s+2a)<ab$ and $w=c-ab<0$. This leaves $E=1,H=0,i=0$. In this case $w=b^2$ and
$$
            I=-1,\qquad B_0=1+n,\qquad R_0=n^2-1+4\max(0,-n),
            \qquad n=r-s\ \text{even}.
$$
For the last identity use $D=s$ and either $r=0$ or $s=0$. The trace bound for the first share at $2f$ gives $1+L\in\{1,2\}$, as both shares are positive and the opposite share has adjusted trace at least two. Indeed its adjusted trace in Shares is four minus the multiplicity of an active factor on $A$, or four if there is no change. So $L=0,1$.

At $6d$ the expansion above gives $e=2+\gamma+B_0/2$. Taking the trace of multiplication by $u$ in our basis gives $\chi(u^2)=U-I-T/2=U+1/2$. Therefore $2\chi(a^3)$ is integral, as $a^3-u^2\in\mathcal L$. By (8),
$$
       q=1-4\gamma=11+2n-4e,\qquad
       N_z=R_0^2/q,\qquad q\mid R_0 .
$$
Writing $h_0=11-4e$, we find $q$ divides $h_0^2-4$ if $n$ is nonnegative and $h_0^2+8h_0-4$ otherwise.

This leaves an exact short arithmetic check. Set $x_0=B_0/2$. From (8) and the displayed formula for $4u$ just before it we get
$$
  m(x_0)=N_z/16,\qquad
  4U=-6+4B_0-8R_0\,m'(x_0)/N_z.
$$
They determine $M,N$ for each divisor and $L,U$. The [standard-library checker](quartic_resonance.py) tests both digits $e$ and both signs of the divisors. It leaves five possibilities with integral $M,N$ and $m(0)m(1)\ne0$. Each has $N>1+\max(0,M)$, so $m$ has no root between zero and one.

This proves the stated exclusion. The coincident case uses the finite check just specified. The other arguments are written proofs, pending independent review.
