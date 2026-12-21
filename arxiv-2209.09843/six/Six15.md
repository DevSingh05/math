# Six transpositions and the first changes at one and five

**Candidate theorem.** Let $C$ be a squarefree monic binary polynomial with constant term one. If its absolute discriminant is seventh-power-free, every monic nonnegative real factorization $C=AB$ is binary.

In fact the only extra hypothesis here beyond [Six23.md](Six23.md) is that the generating set is closed under conjugation and every generator exchanging six roots acts on the roots as six disjoint transpositions, fixing all other roots. We always assume $C$ squarefree. The case with first changes at one and five is proved below. [six15.py](six15.py) checks the polynomial inequalities and exchange calculations over the rationals.

## 1. Reduction

By [Inertia.md](../Inertia.md), finite inertia groups generate the Galois group $G$ of the splitting field. Their union is conjugation-invariant. Each element exchanges at most six roots between the factors, since the total of $\lfloor n/2\rfloor$ over the reduced root multiplicities $n$ is bounded by the degree of the reduced derivative gcd, in turn bounded by the discriminant valuation. Equality at six requires all $n\le2$, since $n-1>\lfloor n/2\rfloor$ for $n\ge3$. Thus an exchange of six must transpose six disjoint pairs, fixing every other root.

Use the notation of [FiveExchange.md](../FiveExchange.md). For an active generator $s$, meaning one with $sA\ne A$, write
$$
 A=PR,\quad sA=PS,\quad B=QS,\quad sB=QR
$$
with all constants one and coprime $R,S$ of degree $d\le6$, with common leading coefficient $c$. The two first changed indices $f,g$ of $A,A^*$ are also those of $B,B^*$. Both coefficients at each first change are fractional, both coefficients at the corresponding index from the other end vanish, and $f\ne g$, $f+g\le d$.

An active generator exists in any counterexample. The arguments of [FiveExchange.md, §1](../FiveExchange.md) and [Six23.md](Six23.md) leave only $(1,5)$ and $(2,4)$, up to reflection. If any generator has $(1,5)$, orient it in that order. The first four low rows each have at least one positive coefficient by the low-row inequalities of FiveExchange. Hence every active generator has $g\ge5$, so $(f,g)=(1,5)$ for all.

Otherwise all active generators have $(2,4)$ in some orientation. In particular the first coefficients at both ends are integers. Orient one such generator with $f=2$. Put $a=A_2,b=B_2$, so $a+b=1$, and $A_4=B_4=0$. If $A_1=B_1=0$ the total at four is $ab\in(0,1)$, impossible. Otherwise assume $A_1=1,B_1=0$. Then $A_3+B_3=1-b=a$, so the total at four is positive and at most $a+ab<1$, again impossible.

From here on every active generator is a product of six transpositions with first changes $(1,5)$. Call $j$ a **hole** if $A_j=B_j=0$. In particular five is a hole.

## 2. The first nine rows

After interchanging factors put
$$
 a=A_1<b=B_1=1-a,\quad x=A_2,\quad y=B_2,\quad
 z=A_3,\quad w=B_3,\quad h=A_4,\quad k=B_4.
$$
Equality $a=b$ is impossible by algebraic integrality. Write $D=b-a$. We have
$$
 x+y=t=1-ab,\quad z+w=r=1-ay-bx,\quad h+k=s_4=1-aw-bz-xy.
$$
Each sum is positive by the same low-row inequalities as before. Thus $ak+bh+xw+yz=1$, giving
$$
 E=Dk=b s_4+xw+yz-1\ge0.
$$
As a function of $z$ this is affine with $E(r)=-a+(y-b^2)r-bxy<0$, since $y-b^2\le a$ and $r<1$. Consequently it decreases and
$$
 E(0)=a\left(y^2-2(2a^2-3a+2)y+b(1-5a+4a^2-2a^3)\right)\ge0.
$$
The expression decreases in $y\in[0,t]$ and the cubic in parentheses multiplying $b$ decreases through zero before $a=1/4$. Therefore $a<1/4$. The [checker](six15.py) gives $E(0)<0$ at $y=1/3$ and $E(a/2)<0$ throughout $0\le y<1/3$, whence
$$
 y<1/3,\qquad z<a/2.
$$
Put
$$
 m=1-xk-yh-zw,\quad n=1-am-zk-hw,\quad H=n/D.
$$
The remaining sign checks give
$$
\begin{gathered}
 w>z,\quad h>3/5,\quad 2x-a^2>1,\quad x-y>a,\quad z+w<1/2,\quad 0<H<m,\\
 x(m-H)+yH+hk<1,\qquad xn+wm<1,\\
 b(1-an-xm-hk)+xn+zm<1,\\
 bn+xm+hk>1\quad\text{if }y=z=0.
\end{gathered} \tag{1}
$$
For reproducibility, first discard $a\ge1/8,y\ge1/6$ by $E<0$, then use the two boxes $0<a<1/8,0\le y<1/3$ and $1/8<a<1/4,0\le y<1/6$, each with $0\le z<a/2$. The missing boundary $a=1/8$ is impossible. After rescaling to unit intervals and replacing each coordinate by $T/(1+T)$, the checker clears positive denominators and verifies nonnegative coefficients with a positive term using just the first coordinate. This proves strict positivity even when $y$ or $z$ vanishes.

In fact $m<1$. Otherwise $y=z=k=0$, forcing $1-5a+4a^2-2a^3=0$ with primitive irreducible nonmonic left side, impossible for an algebraic integer. Consequently
$$
 A_6+B_6=m,\quad A_7+B_7=n-D A_6,\qquad A_6\le H<m,\quad B_6>0.
$$
The seventh total is one since $hw>0$.

* Seven and eight cannot both be holes. In that event $A_6=H$ and the eighth total is $x(m-H)+yH+hk\in(0,1)$.
* Eight and nine cannot both be holes. Then the ninth total is $xB_7+yA_7+zB_6+wA_6\le xn+wm<1$. Vanishing forces $A_6=B_7=z=0$, hence $A_7=n>0$ and $y=0$. The eighth total would be $bn+xm+hk>1$.
* If nine is a hole then $A_6>0$. Otherwise $A_7+B_7=n$, $A_8+B_8\le 1-an-xm-hk$ and the ninth total is at most $b(1-an-xm-hk)+xn+zm<1$. It is positive since eight is not a hole.

## 3. The form of a single exchange

The first four coefficients of $A^*,B^*$ are integers, since all generators fix them. In fact they vanish. If $A_j^*=1$ for $1\le j\le4$, fullness forces $B_j=B_{5-j}=0$, the latter by the contribution of $A^*_5B_{5-j}$ at $\deg A-j$. This is impossible since $B_1,B_3>0$. The analogous argument uses $A_1,A_2>0$.

For polynomial variables use $X$ to distinguish them from the coefficient $x$. Each active exchange has
$$
 R=1+\xi X+pX^2+qX^3+\omega X^4+u_5 X^5+cX^6,
 \qquad S=R+(\eta-\xi)X.
$$
The changes at distance $5+j$ from the top, for $j\le4$, are nonzero multiples of $[X^j](R^*/c)^{-1}$ on both sides. Indeed $cP^*=A^*/(R^*/c)$ and the first four high coefficients of $A,B$ vanish, as do the corresponding ones of $sA,sB$. Thus if this inverse coefficient is nonzero then $5+j$ is a hole. Since $B_6>0$ we have $u_5=0$, and
$$
 \omega\ne0\Rightarrow7\text{ a hole},\quad
 q\ne0\Rightarrow8\text{ a hole},\quad
 \omega^2\ne cp\Rightarrow9\text{ a hole}.
 \tag{2}
$$
Hence if any $q\ne0$ then $p=\omega=0$ for every active generator. Also $p,q,\omega$ cannot all vanish for every active generator. Otherwise in $B=QS$ the vanishing of $B_5$ and its change gives $Q_4=Q_5=0$, making $B_6$ invariant and thus integral, contrary to $0<B_6<1$.

## 4. How exchanges can overlap

Index the coordinates of a Euclidean space by roots of $C$, and let $e$ be the indicator of the roots assigned to $A$. For an active generator $s$ put $v_s=e-se$. There are six entries of each sign, so $\lVert v_s\rVert^2=12$.

For any $g\in G$, $ge-sge$ is either zero or $\pm v_s$. Indeed, if nonzero, $g^{-1}sg$ is active and all six pairs of $s$ must be exchanged. The two lists of six roots have matching power sums of degrees one through four by Newton's identities, since the normalized reversed exchange polynomials agree there. This is true both for $e$ and for $ge$ by conjugation. If the orientations differed on a proper nonempty subset of pairs, subtraction would give matching sums just on that subset, and hence on its complement as well. The smaller size is at most three, forcing equal root lists by Newton's identities, impossible.

Therefore $s$ acts as the orthogonal reflection with normal $v_s$ on the span of all $ge$. In particular
$$
 s v_t=v_t-\tfrac16(v_s\cdot v_t)v_s.
$$
The dot product is the number of common positions, since signs agree on the overlap. It is a multiple of six by integrality of the vectors. Distinct directions are thus either disjoint or **adjacent**, with six common positions. In the adjacent case $s v_t=v_t-v_s$ shows that each transposition of $s$ has exactly one endpoint in the overlap, and similarly for $t$.

We also use this observation for an inactive generator $r$. If it acts nontrivially on the span, it is conjugate to an active one and hence acts as a reflection with a normal having twelve nonzero entries, each $\pm1$. Since $re=e$, $r v_s=v_{rsr^{-1}}$ is either $v_s$ or adjacent to it. Indeed the difference is a multiple of that normal, and each nonzero coordinate of the difference has absolute value one, so if nonzero its squared norm is twelve.

For adjacent $s,t$, partition the six common roots into those in $A$ and those in $B$, represented by constant-one polynomials $X_0,Y_0$ of degrees $j,6-j$. Denote their images by $s$ and $t$ by $X_i,Y_i$ for $i=1,2$ respectively. These three blocks are disjoint. On the indices $0,1,2$ the two generators act as $(01)$ and $(02)$ simultaneously on both lists. In particular
$$
 X_i Y_l\quad\text{and}\quad X_l Y_i\qquad (i\ne l)
$$
are exchange products differing only in degree one, by conjugation of their identities. This applies even to the pair $(1,2)$, although the corresponding generator need not be active on $e$.

Let $P_i,Q_i$ denote the reversals of $X_i,Y_i$ divided by their leading coefficients. The products $P_iQ_l$ and $P_lQ_i$ agree except in degree five. They have zero linear coefficient, so the coefficients of $X$ in $P_i,Q_i$ are $\rho,-\rho$ independent of $i$. In the first alternative of (2), where some $q\ne0$, the second and fourth coefficients vanish in all these products. Otherwise the third coefficients vanish throughout. These assertions for the third pair follow by conjugating the other two.

Interchange the two lists so $j\le3$.

* If $j=0$, the adjacent directions share an entire six-root factor. If $j=1$, the $P_i$ coincide, impossible by disjointness.
* If $j=2$, write $P_i=1+\rho X+u_iX^2$ with $u_i$ distinct. The second and third coefficients of $Q_i$ are $u_i+\gamma,r_i$ for a constant $\gamma$ and some $r_i$, by symmetry at degree two. Vanishing of all product coefficients at degree two is impossible. Thus the third coefficients vanish, giving $r_l+\rho(u_l+\gamma)-\rho u_i=0$ for $i\ne l$. This forces $\rho=r_l=0$, contradicting the difference at degree five.
* If $j=3$, symmetry at degrees two and six gives
$$
 P_i=1+\rho X+u_iX^2+t_iX^3,\qquad
 Q_i=1-\rho X+(u_i+\gamma)X^2+\kappa t_iX^3.
$$
If the second and fourth product coefficients vanish, $u_i=u$ is constant and the $t_i$ are distinct. Symmetry at three gives $\kappa=1$. Vanishing at four forces $\rho=0$ and $u(u+\gamma)=0$, then vanishing at two gives $u=\gamma=0$, impossible at five. Thus the third coefficients vanish, so
$$
 (t_i-\rho u_i)+(\kappa t_l+\rho(u_l+\gamma))=0\qquad(i\ne l).
$$
Both parenthesized quantities are constant. If $\rho\ne0$ the $u_i$ are distinct, so $\kappa=-1$ and $\gamma=0$. If $\rho=0$ the $t_i$ are constant, $\kappa=-1$ and symmetry at four gives $\gamma=0$. In either case $Q_i(X)=P_i(-X)$, i.e. $Y_i(X)=X_i(-X)$.

Call a direction arising in the last case **odd**. Its exchanged products satisfy $S(X)=R(-X)$, so every changed root is accompanied by its negative with the opposite allocation. It cannot share a whole factor with a distinct adjacent direction. That generator would fix the negatives of all the roots it moves in this factor. Thus every neighbor of an odd direction is odd. Odd directions require $q=0$ everywhere and at least one active $\omega\ne0$. Indeed otherwise the second coefficients in all three products would vanish, giving constant $u_i$ and then constant $t_i$, impossible. In particular seven is a hole whenever odd directions occur.

## 5. Independent permutations of six-root factors

Call the other directions **pure**. Their six-root factors, called packets below, are disjoint or identical. Draw an edge for each exchange between its packet in $A$ and its packet in $B$. In a connected component the packets have the form
$$
 U+\xi_j X,\qquad U=1+pX^2+qX^3+\omega X^4+cX^6,
 \tag{3}
$$
with a common $U$ and distinct $\xi_j$. The active generators of the edges realize the full symmetric group of the component, fixing all roots outside it. Every component has at least one packet on each side.

Every generator preserves each component setwise. For active ones this follows from the edge action or disjointness. For inactive ones it follows because conjugation sends each direction to itself or an adjacent one, as shown above, and the positive and negative parts of each vector determine its two packets. Consequently $U$ is rational with algebraic-integer coefficients and $c$ a unit, so $p,q,\omega\in\mathbb Z$, $c=\pm1$. Each component product is rational integral. Likewise the union of the odd supports is invariant. On it the two factors are $O(X)$ and $O(-X)$ with constant terms one, and $O(X)O(-X)$ is integral. The remaining factors $F,G_0$ on the two sides are individually rational since all active generators fix their roots and inactive ones preserve the allocations and both unions. They have integer coefficients. The factors just described are real since complex conjugation preserves $A,B$ and every component.

Recall that any rational divisor of $C$ with constant coefficient one has leading coefficient one, by the monic root formulas, the unit property and absence of positive real zeros. Reversing such a divisor preserves binarity of the product by the middle-coefficient argument in [Trace.md](../cubic/Trace.md). In particular the sum $T$ of the $\xi_j$ in a component is in $\{0,1\}$, since reversal of that component replaces the coefficient $C_1=1$ by $1-T$. Reversing all components gives $\sum T\le1$.

If there are no pure packets, $A(X)A(-X)$ is integral. This is impossible since $1<2x-a^2<2$. On either side with $N$ packets write
$$
 A=\Gamma\prod_{i=1}^N(1+\xi_i X/U_i),\qquad
 \Gamma=F O\prod_{i=1}^N U_i,\qquad g_j=[X^j]\Gamma,
 \tag{4}
$$
using $B,G_0,O(-X)$ instead on the other side. Index the packets with repetitions of their common $U_i$ as necessary.

If $\ell$ is a hole then for **every** subset $I$ of the packets on that side,
$$
 [X^{\ell-|I|}]\frac{\Gamma}{\prod_{i\in I} U_i}=0.
 \tag{5}
$$
Indeed the coefficient at $\ell$ in (4) is a multilinear polynomial in the selected $\xi_i$, symmetric within each component. It vanishes on every choice of the prescribed number of packets per component by the independent permutations. The elementary symmetric functions of $r$ variables, including the constant, are linearly independent on all $r$-subsets of $m\ge r+1$ distinct values. To see this, compare two subsets differing by one value and divide by the nonzero difference. This gives a relation of one smaller order on every $(r-1)$-subset, so induction eliminates all nonconstant coefficients and then the constant. Apply this one component at a time to obtain (5).

At $\ell=5$ this gives $1\le N\le4$ on each side, and
$$
\begin{aligned}
 g_5&=0,\qquad g_4=p_i(g_2-p_i)+q_i g_1+\omega_i,\\
 g_3&=(p_i+p_j)g_1+q_i+q_j,\\
 g_2&=p_i+p_j+p_k,\qquad g_1=0\text{ if }N=4,
\end{aligned} \tag{6}
$$
where each identity applies whenever the indicated distinct packet indices are available.

## 6. The odd part cannot occur

Suppose odd directions exist. Then $q_i=0$ for all packets, and seven is a hole. On either side $g_1$ has at least three distinct conjugates. In fact take adjacent odd generators $s,t$. Both move $g_1$ because they move the first coefficient and fix the pure packets. Moreover $s t e=t e$ by the reflection formula, giving $s(t g_1)=t g_1$. Thus $g_1,s g_1,t g_1$ are pairwise distinct. Since $\Gamma(X)\Gamma(-X)$ is integral, $2g_2-g_1^2$ is an integer, so $g_2$ is irrational. This excludes $N\ge3$ by (6).

If $N=2$, (6) implies common $p,\omega$ by irrationality of $g_2$. Equation (5) at seven, with one packet and with both, gives
$$
 g_6=c_i+(g_2-p)\omega,\qquad g_1(p^2+2\omega)=0.
 \tag{7}
$$
Thus $c_i=c$ and $p^2+2\omega=0$. If $p\ne0$, then $\omega^2\ne cp$ since $p^3\ne4c$. Thus nine is a hole, and (5) with both packets gives $2g_1(p^3+p\omega-c)=0$, forcing $p^3=2c$, impossible. If $p=0$ then $\omega=g_3=g_4=0$. The fourth coefficient of $\Gamma(X)\Gamma(-X)$ gives $g_2^2\in\mathbb Z$. For adjacent odd $s,t$ as above, $s(tg_2)=tg_2$ because $s$ fixes $tA$ and the pure packets. Since $tg_2=\pm g_2$, this implies $s g_2=g_2$. Every odd generator has such a neighbor, while all pure and inactive generators fix $\Gamma$. This contradicts irrationality of $g_2$.

There is therefore one packet on each side, from the same component. Denote the two linear parameters by $\xi,\eta$, with $T=\xi+\eta\in\{0,1\}$. Use $u=g_1$ on the $A$ side and $V=g_2$. Write
$$
 \Gamma_B(X)=\Gamma_A(-X)R_0(X),\qquad
 R_0(X)=G_0(X)/F(-X)=1+LX+MX^2+R_3 X^3+R_4 X^4+\cdots
$$
in $\mathbb Z[[X]]$ for the ratio, since $U$ is even. Then $L=1-T$, and expansion at two gives
$$
 x-y=u-M-\eta L.
$$
If $T=0$, this is $a-M$, impossible since $a<x-y<1$. Thus $T=1$, $L=0$. At degree four, (6) for the two sides gives $M V-R_3 u+R_4=pM$. Since $2V-u^2$ is integral and $u$ has at least three conjugates, $M=R_3=R_4=0$.

We have $u=x-y$ and $-1<\xi=a-u<0$. The product $\xi\eta=\xi(1-\xi)$ is a rational algebraic integer in $(-2,0)$, so $\xi=(1-\sqrt5)/2$. From $x+y=1-ab$ we obtain $V=1+u^2/2$. Now $z+w=V-p\in(0,1/2)$, so $p=1$. Expanding (4) with $g_3=z-\xi u^2/2$, $g_4=\omega+u^2/2$ yields
$$
 h+k=2\omega+\sqrt5(u-z)+\frac{\sqrt5-1}{4}u^2.
$$
The part after $2\omega$ lies strictly between $1$ and $51/20$, since $(\sqrt5-1)/2<u<1$ and $0\le z<1/8$. This contradicts $3/5<h+k\le1$.

## 7. Pure packets alone

Here $O=1$ and every $g_j$ is integral. On each side $g_1$ is in $\{0,1\}$ by reversing $F$ or $G_0$ as appropriate, since their high linear terms vanish. Moreover $g_1^A+g_1^B+\sum T=1$.

We will repeatedly exclude the case where each component consists of one packet on each side. Indeed each selected packet is real since complex conjugation fixes the sides and the components. Its linear coefficient has at most two conjugates, both real. All coefficients would then lie in a totally real field, impossible by the [totally real case of Letac's conjecture](https://hexagonmath.org/pdf/2612.00827v1).

The $A$ side cannot have just one packet. Then $x=g_2+\xi g_1$ and $a=g_1+\xi$, contradicting $a<x<1$. If the $B$ side has just one, $y<b$ similarly gives $g_1=g_2=0$, $y=0$ and $\eta=b$. This single packet then has $c=1$, since leading coefficient $-1$ would force a positive real root.

### Some $q_i\ne0$

By (2), all $p_i=\omega_i=0$ and eight is a hole. If the components have different $q_i$, both sides have at least two packets and at most two by the pair identity in (6). Thus there are two components of two packets each, already excluded. Hence all $q_i$ have the same nonzero value $q$.

For $N\ge2$ on either side, (5) at eight with two packets gives $g_6=q^2+c_i+c_j$. Expanding (4) using (6), the sixth coefficient on that side equals
$$
 3q^2+c_i+c_j-q\cdot(\text{third coefficient}).
$$
Indeed $g_3=2q,g_4=qg_1$, and $g_2=0$ when $N\ge3$. Since the sixth coefficient is in $[0,1)$ and the third in $[0,1/2)$, necessarily $q=1$ and $c_i=c_j=-1$. Applying this on the $A$ side covers all components, excluding a singleton on the $B$ side. But then $m=2-z-w>1$, impossible.

### All $q_i=0$ and some $\omega_i\ne0$

Here seven is a hole. For every applicable single index or pair, (5) gives
$$
 g_6=c_i+(g_2-p_i)\omega_i,\qquad
 g_1(p_i p_j+\omega_i+\omega_j)=0.
 \tag{8}
$$
If $N\ge3$ then for every pair we in fact have
$$
 p_i p_j+\omega_i+\omega_j=0,\qquad
 p_i\omega_j+p_j\omega_i+c_i+c_j=0\quad\text{if nine is a hole}.
 \tag{9}
$$
To see this, on any triple compare $\Gamma$ with the product of the three even $U_i$. By (5) they agree in even degrees through four and, when nine is a hole, through six. Subtract the formulas for $g_4,g_6$ from (6) and (8) using the third index. The remaining equations are (9), using the first in the second.

No $p$ can repeat when $N\ge3$. For a repeated $p$, (6) and (8) give equal $\omega,c$ on the two packets, with $p^2+2\omega=0$. If $p=0$, (9) with every other packet forces all $\omega_i=0$, impossible. Otherwise $\omega^2\ne cp$, so nine is a hole, and the second equation of (9) gives $p^3=2c$, impossible. Also $N=4$ would force all $p_i$ equal by (6). Thus if either side has three packets they come from three components, forcing the other side to have three as well. This is the excluded totally real case. Similarly two components when both sides have two packets are excluded. Consequently there is just one component, with $N_A=2$ and $N_B\le2$.

On any side with two packets, (8) forces $g_1=0$. Indeed if $p^2+2\omega=0$, then $p\ne0$ since $\omega\ne0$. As in (7), nine is a hole and (5) with both packets gives $2g_1(p^3+p\omega-c)=0$, forcing $g_1=0$. If $N_B=2$ this makes $w=(g_2-p)b$, impossible since $0<w<b$. Thus $N_B=1$.

On the $A$ side $z=(g_2-p)a<a/2$, so $z=0$ and $g_2=p$. Hence $h=p^2+\omega-px$. On the $B$ side, with $J=g_3$ integral,
$$
 w=1-b(1-b+b^2)=J-pb,\qquad k=\omega-p^2+bJ.
$$
The three distinct packet parameters are all conjugates of $b$ by the component permutations. They are exactly the roots of $Z^3-Z^2+(1-p)Z+J-1$. If all were real the coefficient field would again be totally real. Thus the unique real root is $b\in(0,1)$, and evaluation at zero and one gives $J-1<0<J-p$. Consequently $p<0$, and $h\le1$ forces $\omega<0$. Now $k<0$, impossible.

### All $q_i=\omega_i=0$

Some $p_i\ne0$ by §3, so nine is a hole. Both sixth coefficients are in $(0,1)$ by §2. Suppose $N\ge3$ on one side. If distinct $p_i$ occur, $N=3$ by (6). For a triple $p_1,p_2,p_3$ comparing the $g_4$ formulas gives $(p_1-p_2)p_3=0$ and its permutations. Thus just one $p_i$ is nonzero. Then (6) gives $g_1=g_3=g_4=g_5=0$ and $g_2$ equal to that nonzero $p_i$. In (4) the sixth coefficient is now $g_6$, impossible.

Otherwise the $p_i$ have a common nonzero value $p$. From (6), $g_2=3p$ and $g_4=2p^2$. At nine, (5) for one packet gives $g_8=pg_6+pc_i$, so $c_i=c$ is common. Equations (5) for three, two and one packet respectively now give
$$
 g_6=3c-2p^3,\qquad g_7=2g_1(c-p^3),\qquad g_8=2p(2c-p^3).
$$
By (4) the sixth and eighth coefficients on the chosen side are
$$
 L_6=3c-p L_4,\qquad L_8=cp+p^4+(c-p^3)L_2,
$$
where $L_i$ denotes the actual coefficient there. For $|p|\ge2$ the eighth exceeds one since $p^4-|p|^3-|p|-1>1$. For $|p|=1$ the sixth lies outside $[0,1]$.

Thus $N_A=2,N_B\le2$. As before, two components would have two packets each, so there is one component. If $N_B=1$, then $w=J-pb$, $k=-p^2+bJ$ with integer $J$, and $k=-p^2+pb^2+bw<0$ unless $p=1$. In that case $J=b+w=1$ gives $k=b-1<0$.

Finally $N_B=2$ forces $g_1^B=1$, since otherwise $w=(g_2^B-p)b$ is impossible. Hence $g_1^A=0$, whence again $z=0,g_2^A=p$. Thus $h=p^2-px$, which is in $[0,1]$ only for $p=1$. This gives $h=1-x<1/2$, contradicting (1). This exhausts the possibilities.
