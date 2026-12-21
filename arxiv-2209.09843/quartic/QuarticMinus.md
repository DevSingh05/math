# The remaining negative normal coefficient

Continue [QuarticEven.md](QuarticEven.md), with $2p<3f$ and $\gamma=-1$. This note excludes both splits. In particular every even mixed coefficient in the two early quartic splits is now excluded under the assumptions of [QuarticEarly.md](QuarticEarly.md). This argument is entirely mathematical and needs no finite arithmetic search.

## 1. Three weights summing to one

Change notation in this note. The letters $x,y,z$ denote weights and $X$ denotes the polynomial variable. Use the following order, chosen to keep the same products in both cases.
$$
 \begin{array}{c|ccc|c}
 & x&y&z&\text{weights on the two dice besides one}\\ \hline
 u+c=b&a&c&u& (x,z),\ (1-x,y,w)\\
 u+c=a&b&u&c& (1-x,y),\ (x,z,w)
 \end{array}
$$
Thus $x+y+z=1$. Refer to these as cases I and II. Write
$$
 T=\operatorname{Tr}x,\quad U=\operatorname{Tr}z,\quad V=T+U,\quad
 X^4-TX^3+LX^2-\cdots
$$
for the traces and the beginning of the degree-four minimal polynomial of $x$. In case I, $T,V\in\{1,2\}$. In case II, $T,V\in\{2,3\}$ by complementation. Put $\lambda=L-\binom T2$, unchanged by replacing $x$ with $1-x$. The coordinate of $x^2$ on $1,x,z,x^2$ vanishes on $xz$ and has value $-1$ on $z^2$. Indeed the change of basis in case II uses $x=1-a,z=-v$ from QuarticEven.

In counting a one-light share, write each copy of $1-x$ as one $y$ and one $z$. Let $A,B,C$ denote the resulting counts of $x,y,z$ at $2f$, and $A',B',C'$ at $f+p$. In particular $B,C$ each include the raw number $G$ of copies of $1-x$ at $2f$. In this notation the two row equations are
$$
 \begin{aligned}
 A x+B y+C z+w+x(1-x)&=1,\\
 A'x+B'y+C'z+w+z(1-x)+xy&=1 .
 \end{aligned}
 \tag{1}
$$
The differences have the form
$$
 (A'-A,B'-B,C'-C)=(2e,2k,2l-1),\qquad
                     xz=e x+k y+l z
 \tag{2}
$$
with $e,k,l$ integers. This follows from (1) of QuarticEven. In its notation the three differences are $2m_1,2m_2,2(s+m_2)-1$ in case I. In case II they are $2m_2,2m_1,2(1-s+m_1)-1$. Subtracting (1) above gives the weight identity.

By the adjusted trace at $2f$ and the multiplicity bound of QuarticEarly,
$$
 \begin{array}{ll}
 \text{I:}& Q=T A+U(C-G)+\lambda,\\
 \text{II:}& Q=(4-V)B+U G+\lambda ,
 \end{array}
 \qquad Q\in\{0,1,2\}.
 \tag{3}
$$
The adjusted trace is positive if the first share is nonempty, in particular if $B>0$ in case II. The two formulas use the first die in the displayed order. The second die contributes $w$.

## 2. A third row

Let $\delta=t_{f+2d}\in\{0,1\}$ in the notation of QuarticEven, where $d=p-f$. That note gives the primary copies at lower offsets. At $f+2d<2f$ we have a split, since the unit at $d$ is paired with the opposite secondary label at $p$. In the indicator notation of QuarticEven, this gives
$$
  [FJ]_{2d}+\delta=1,\qquad
  [RJ]_{f+2d}=[FS]_{f+2d}=1.
$$
At $2p$ we therefore have
$$
 [P'Q']_{2p}=1+\delta,\qquad
 [P'S]_{2p}=[RQ']_{2p}=[RS]_{2p}=1,\qquad
 [FW]_{2p}=\delta .
$$
Indeed the primary product has count $[FJ]_{2d}+2\delta$. The two mixed products use the primary copies below offset $2d$. The last equality follows from $W/J=t^2-y_{\rm ser}^2+O(X^{3f})$, where $y_{\rm ser}=R/F$. On undoing the combined indicators, the products of two lighter weights at $2p$ contribute precisely $\delta x(1-x)+y(1-y)$.

Put $\alpha=x+z=1-y$. As $\alpha^2$ has zero normal coordinate we may write
$$
        \alpha^2=J_0+h x+(V-h)z,\qquad
        h=T+2(e-l),\qquad D=J_0+h-1 .
 \tag{4}
$$
Here $J_0,h,D$ are integers. To verify the formulas, write $s=l-k,\ t_0=e-k$, so $(x-s)z=t_0 x+k$. Exactly as in (3) of QuarticEven, the norm and derivative calculation at $s$ gives
$$
 z^2=(U-2t_0)z+3t_0^2-Ut_0
             -[x^2+(2s-T)x+3s^2-2Ts+L].
$$
For instance put $w_0=t_0s+k$, so $z=t_0+w_0/(x-s)$. The norm of $x-s$ is $w_0^2$, since the normal coordinate of $z^2$ is $-1$. Divide the polynomial equation of $x-s$ by $(x-s)^2$, using that the linear coefficient is $(4t_0-U)w_0$ by the trace of $z$. This gives the display. Combining with (2) yields (4) and
$$
             J_0=3t_0^2-Ut_0-3s^2+2Ts-L+2k .
 \tag{5}
$$

Let $A_2,B_2,C_2$ be the one-light counts of $x,y,z$ at $2p$, excluding $w$ and again splitting $1-x$. Their values follow by substituting (1) and (4) into the third row, since $x,y,z$ are independent.
$$
 \begin{aligned}
 A_2&=\delta A+D+1-\delta,\\
 B_2&=\delta B+D+2-h-\delta,\\
 C_2&=\delta C+D+1+V-2h-\delta.
 \end{aligned}
 \tag{6}
$$
In fact the residual for these counts is $1-\alpha+\alpha^2-\delta(1-Ax-By-Cz)$. All counts are nonnegative and $A_2x+B_2y+C_2z<1$.

## 3. Positivity forces a zero parameter

We show that exactly one of $e,k$ is zero. Both zero would give $x=l$.

Suppose $e>0$. By the second row of (1),
$$
           x^2+B'y+C'z < (1-2x)y .
$$
Thus $B'=0$ and $k\le0$. If $l\ge1$ then $C'\ge1$ and the same inequality gives $2(1-x)y>1-x+x^2$. This forces $y>1/2$, hence $k=0$, incompatible with (2) for $e,l\ge1$. So $l\le0$. If $k<0$, the first row gives $2y+z<1-x+x^2$, or $y<x^2$, a contradiction. Thus $k=0$.

Suppose $e<0$. The first row gives $2x<1-x+x^2$ and hence $1-3x+x^2>0$. If also $k<0$, then $2z>1+x-x^2$ and (2) needs $l\ge1$. But
$$
 z+z(1-x)+xy=(1-x)(2z+x)>1+x(1-3x+x^2)>1,
$$
contradicting the second row. If $k>0$, the second row gives $(1+2x)y<2x-x^2$. For $l\le0$ the first row would give $2x+z<1-x+x^2$, or $y>2x-x^2$. For $l\ge1$ the second row would give $1-3x+x^2+2xy<0$. Neither is possible. Again $k=0$.

### Excluding $e\ne0$

Suppose first $e=m>0$ and write $l=-n$. Then $z=mx/(x+n)$, so $n\ge1$. We have $B=B'=0$, $h=T+2(m+n)$. By (6),
$$
                       A_2=B_2+h-1 .
$$
If $B_2>0$ then $A_2 x+B_2 y\ge (h-1)x+1-z>1$, impossible since $z<mx$. Hence $B_2=0$. Nonnegativity of $C_2=\delta C+V-h-1$ forces $\delta=1$ and then $J_0=0$.

If $e=-m<0$, (2) gives $l=n\ge1$ and $z=mx/(n-x)$. Here $B=B'=0$ too. Otherwise the second row, with $C'\ge2n-1$, would give $(2n-1-2x)z<x^2$. Yet
$$
             2n-1-2x-x(n-x)=1-3x+x^2+(n-1)(2-x)>0 .
$$
Now $h=T-2(m+n)$ and $C_2-B_2\ge V-h-1\ge2n$. If $B_2>0$ then $B_2 y+C_2z\ge 1-x+2nz>1$. Thus $B_2=0$, and $A_2=\delta A+h-1\ge0$ gives $\delta=1,J_0=0$ again.

In both signs substituting $z=e x/(x-l)$ into (4) and clearing the denominator gives a monic quartic with zero constant term, contradicting degree four.

## 4. The remaining parameter

We now have $e=0,\ k\ne0$. Thus $z=k(1-x)/(x-s)$ with $s=l-k$. If $D=0$, clearing this denominator in (4) gives a monic quartic with a root at one, impossible. We use
$$
        D=y^2+(h-2)y+(2h-V)z .
 \tag{7}
$$

In both signs $A=A'=0$. Indeed if $k=m>0$ then $l=-n\le0$ by (2), and $z=m(1-x)/(x+n+m)$. We have $B'\ge2m$ and $C\ge2n+1$. If $A\ge1$ then $(2n+1)z<(1-x)^2$ by (1). This would imply
$$
             (2n+1)m<(1-x)(x+n+m)<n+m,
$$
impossible. If $k=-m<0$ then $l=n\ge1$ and $y=(1-x)(n-x)/(n+m-x)$. Now $B\ge2m$, so $A\ge1$ would give $2my<(1-x)^2$. The harmonic mean $2m(n-x)/(m+n-x)$ is greater than $1-x$, contradicting that inequality.

### Positive $k=m$ and $l=-n<0$

In this case $h=T+2n$ and $D\ge1$ by (7). By (5)
$$
 L=-3n^2-6mn+(2-2T+U)m+(2-2T)n+T-1-D .
 \tag{8}
$$
In case I, if $U\le0$ then $L\ge0$ by (3), impossible by (8). Thus $T=1,U=1$, and (3) gives $C\ge-L\ge3n^2+6mn-m+1$. But $Cz<1$ and (7) give
$$
 C<1/z\le(h-1)(n+1)/m+2h-V\le2n^2+6n ,
$$
a contradiction.

In case II we have $B<h-1+2m/n$. For $\delta=1$, (6) gives $A_2=D\ge1$ and $B_2=B+D+1-h$. Thus $B_2<(1-x)/y=1+m/(x+n)$. For $\delta=0$ we have $D\ge2h-V-1$ by $C_2\ge0$, so (7) gives
$$
        B<1/y<\frac{h-1+(2h-V)m/n}{2h-V-1}
                        \le 1+2m/n .
$$
Now the first share has trace at most $2B$. Combining (3) with (8) would require
$$
       -1-4n-4m/n<L\le -3n^2-6mn-m-2n+1,
$$
impossible for positive integers $n,m$.

### Positive $k=m$ and $l=0$

Here $h=T$ and $xz=my$, so $y<z$ and $y\le1/4$. If $T=1$ then (7) lies strictly between minus one and one, contradicting $D\ne0$. For $T\ge2$ we have $D\ge1$ and
$$
                     L=(2-2T+U)m-D+T-1 .
$$
This excludes case I by $U\le0$ and (3). In case II we have $C\ge1$.

If $T=2$ then $D=y^2+(2-U)z$ forces $U=0,D=1$. By (3), $Q=2B-2m-1$, so $B\ge m+1$. But then (1) gives $w\le x^2-my=x(x-z)$, while $2z=1-y^2$ implies $x<z$.

If $T=3,U=0$ then $Q=B-4m-1-D$, so $B\ge4m+2$. This gives $w<x(x-4z)$. But $1\le D=y^2+y+3z<5z$, impossible.

Finally let $T=3,U=-1$. Here $Q=2B-G-5m-1-D$ and $B\ge(5m+1+D)/2$, so
$$
                0<w\le x(x-5z/2)-(C-1)z-(D-1)y/2 .
$$
If $D\ge2$ then $2\le D=4z+y+y^2<6z$, impossible. Thus $D=1$ and $x=3z+y^2$. Nonnegativity of $C_2$ in (6) gives $\delta=1,C\ge3$. But $x(x-5z/2)<z/2+y^2<2z$, again impossible.

## 5. Negative $k=-m$ and $l=n\ge1$

Here $h=T-2n\le1$ and $2h-V\le0$. By (7) we have $D<0$, so $A_2\ge0$ forces $D=-1,\delta=0$. Equation (5) gives
$$
               L=-3n^2-6mn+(2T-U-2)m+(2T-2)n+T.
 \tag{9}
$$
In case I this is negative, forcing $T=U=1$ by (3). But then $C\ge -L=3n^2+6mn+m-1$. Since $C'=C+2n-1$ and $y/z=(n-x)/m$, (7) gives
$$
       C<1/z-2n+1<(2n+1)n/m+2n+1,
$$
a contradiction.

Consider case II. If $T=3,n=1$ then $h=1$ and (7) is greater than minus one. In the remaining cases (3) gives
$$
             2B\ge 1+\binom T2-L,\qquad B\ge2m+1-h .
 \tag{10}
$$
Indeed $B\ge2m$ ensures $Q\ge1$. To check the second inequality for $T=2$, subtract $2(2m+1-h)$ from the first lower bound and use (9). The result is at least $3(n-1)^2-1+6(n-1)m$, which is at least minus one, and $B$ is integral. For $T=3,n\ge2$ the result is at least $3n^2-8n+5+(6n-9)m>0$. Thus equality in the second bound requires $T=2,n=1$.

### Using a later product without limiting multiplicities

Use the linear functional $\pi$ taking values $1,0,0,0$ on the basis $x,y,z,w$, respectively. This is a basis since $1=x+y+z$ and the $x^2$ coordinate of $w$ is one. Hence $\pi(1)=1$. We have
$$
 \pi(x^2)=\pi(xz)=\pi(z^2)=0
$$
by (1), (2), (4) and $D=-1$. The only products of two lighter weights in case II are listed below.
$$
 \begin{array}{c|rrrrrr}
 & (1-x)x & (1-x)z & yx & yz & (1-x)w & yw\\ \hline
 \pi &1&0&1&0&B+h-2m-1&B+h-m-1
 \end{array}
$$
For example multiplying (2) by $x,z$ gives $\pi(x^2z)=-m,\pi(xz^2)=0$. Multiplying (4) by $x$ gives $\pi(x^3)=2m-h$. Then use $w=1-x(1-x)-By-Cz$.

By (10) every projection is nonnegative. Since a representation using $yw$ must occur, its projection is at most one. Thus $m=1$ and $B=2m+1-h$. This requires $T=2,n=1,h=0,B=3$.

If $U=1$ then (9) gives $L=-4$ and (3) requires $G=3$, whence $C\ge3$. But $1=2y+3z-y^2<3(y+z)$, contradicting (1). Hence $U=0$, $1=2(y+z)-y^2$ and $y=(1-x)^2/(2-x)$. If $C\ge1$ then
$$
        3y+z+x(1-x)=2(1-x)+(1-x)^2 x/(2-x)>1 ,
$$
impossible. Therefore $C=0$.

The coordinate on $y$ in the same basis for the six products in order is now
$$
                         (-2,1,-1,1,0,2).
$$
These values follow by expanding $xz=-y+z$, $(x+z)^2=2z$ and $w=1-x(1-x)-3y$. At a total containing $yw$, its $\pi$ value of one rules out any of the other terms with positive $\pi$. In particular it rules out both products with negative $y$ coordinate. All the one-light weights also have nonnegative $y$ coordinates. Thus the sum has $y$ coordinate at least two, contradicting that the coordinate of one is one.

This eliminates the final sign of $k$, hence the remaining even branch.

