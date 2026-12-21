# A two-weight die needs at least two extra weights on its partner

**Proposed theorem.** Suppose a normalized die $A=U+aP$ has just two weights $1,a$ with $0<a<1$, where $U,P$ are disjoint nonempty binary indicators and the two endpoint labels are units. If its product with a monic nonnegative die $B$ of constant coefficient one is binary, then $B$ uses at least $d+2$ distinct positive weights, where $d=[\mathbb Q(a):\mathbb Q]$.

The proof uses [Basis.md](../cubic/Basis.md) to exclude $d$ weights, the totally real criterion there to get $d\ge3$, and [TwoFour.md](../cubic/TwoFour.md) for the $d=3$ case. The argument below excludes $d+1$ weights in every degree $d\ge4$. It uses the reversal and trace comparisons from [Projection.md](../cubic/Projection.md) and [Trace.md](../cubic/Trace.md) only in §3. It places no bound on the supports or sum multiplicities.

## 1. The basis grid and the first extra label

Suppose the contrary and put $C=AB$. Write $f$ for the first position of $P$. For now either orientation is allowed. As usual compare the coefficients of $C$ up to $f$ to get $B_f=1-a$ and both $B_i,[x^i]U$ binary below $f$. Write
$$
 y=x^f,\quad V=P/U=yW,\qquad W(0)=1.
$$
For $D=d-1$ and $0\le i\le D$, let $\beta_i=B_{if}$. By division,
$$
 B=\sum_{i\ge0}(-a)^i (C/U)V^i.
$$
Consequently $\beta_i$ is $(-a)^i$ plus lower powers with integer coefficients. Each $\beta_i$ is nonzero and first occurs at $if$, since all earlier coefficients have lower degree in $a$. They give a rational basis of $\mathbb Q(a)$. Write $\eta=\sum_{i=0}^D c_i\beta_i$ for the one remaining weight. All $c_i$ are integers since $a$ is an algebraic integer, $B$ has coefficients in $\mathbb Z[a]$, and the triangular basis change is unimodular.

Let $H_i$ be the indicator of positions of $\beta_i$, and $S$ the indicator of positions of $\eta$. Put $q=\operatorname{ord} S$, $U_i=H_i+c_i S$. In this note $U_i$ is a coordinate polynomial, and we use $[x^i]U$ for a coefficient of $U$. Define
$$
 G_a(z)=\prod_\sigma(1+\sigma(a)z)=\sum_{j=0}^d e_j z^j,\qquad
 Q_j=[z^j]\frac{G_a(z)}{1+az},\qquad
 H=\frac C{U G_a(V)},\qquad K_i=HV^i.
$$
Thus $B=\sum_{i=0}^D \beta_i U_i=\sum_{i=0}^D Q_i K_i$. Each $Q_i$ is $(-a)^i$ plus lower powers, so
$$
 U_i=H V^i L_i(V),\qquad L_i\in\mathbb Z[z],\quad L_i(0)=1,\quad \deg L_i\le D-i. \tag{1}
$$
We first prove
$$
                           q\ge df. \tag{2}
$$

Put $R_i=x^{-if}U_i/U_0=W^i L_i(V)/L_0(V)$. On the $f$-grid, the numerator and denominator of $x^{-if}U_i/U_0$ have constant term one and zero coefficients at the next $D-i$ grid points in their respective normalized coordinates, since the positions $jf$ belong to $\beta_j$. Here is the precise comparison at the first nongrid term. If $W$ has no nongrid terms below $w=hf+e$, with $0<e<f$, then $R_i$ has only grid terms below $w$ and its coefficient at $w$ is $i[x^w]W$ by (1). Its positive grid coefficients below $w$ through index $D-i$ vanish by comparing $x^{-if}U_i=U_0 R_i$ on the grid. If $h+i=d$ with $i\ge2$, the one additional grid coefficient is $\xi_i=[x^{df}]U_i$, since $[x^{hf}]U_0=0$. In particular
$$
 [x^{if+w}]U_i=[x^w]U_0+i[x^w]W+
 \begin{cases}
 0 & h+i\le D,\\
 \xi_i[x^e]U_0 & h+i=d,\ i\ge2 .
 \end{cases} \tag{3}
$$

Suppose $q=pf+h_0<df$ with $1\le p\le D$ and $0<h_0<f$. All $c_i$ above $p$ vanish by the degree bound. We show for $h=0,\ldots,p-1$ in succession that $W$ has no nongrid terms through that block and
$$
 c_{p-h}=[x^{hf+h_0}]H_0\in\{0,1\}.
$$
For $h=0$ choose $i=D$ if $p<D$, and $i=D-1$ if $p=D$. At $w=e$, $0<e<f$, the left side of (3) is binary, in the first case since $c_D=0$, and in the second since $if+w<q$. The $U_0$ term is binary and $i\ge2$, so no first nongrid change of $W$ can occur. Using (3) with $i=p$ and $w=h_0$ gives the desired bit.

For $h>0$ take $i=p-h+1\ge2$. The preceding step gives $c_i\in\{0,1\}$, so $U_i$ is binary everywhere. In (3), $[x^w]U_0=[x^w]H_0$ and $[x^e]U_0=[x^e]H_0$ cannot both be one. Indeed (3) at offset $e$ with index $h$ gives $[x^{hf+e}]H_h=[x^e]H_0$ below $q$. Thus even with the extra bit $\xi_i$ the right side before $i[x^w]W$ is binary. This again excludes a first nongrid change, and (3) with $i=p-h$ at $w=hf+h_0$ gives the next bit.

At most one of $c_1,\dots,c_p$ is one. Otherwise two unit positions below $q$ differ by $j f$ with $1\le j<p$. Apply (3) at the smaller offset $w$ with $i=j$ to copy that unit to $H_j$ at the larger position, contradicting disjointness. Hence $\eta$ is an integer or an integer plus a single $\beta_j$. Neither gives a new number strictly between zero and one. This proves (2).

Using (3) again with $i=D-1\ge2$, up to $w<2f$, the left side is binary since $if+w<df$. It follows that
$$
 V=y+p_2 y^2+p_3 y^3\pmod{x^{3f+1}},\qquad p_j=[x^{jf}]P\in\{0,1\}. \tag{4}
$$
Indeed $[x^{f}]U=[x^{2f}]U=0$ by the positive partner weights $\beta_1,\beta_2$.

## 2. The first grid weights

By (1), (2) and (4), $H_i=x^{if}H_0$ through degree $3f$ for $1\le i\le3$. For clarity, the quotient $R_i$ has no nongrid terms up to $3f-if$, and all its relevant positive grid coefficients vanish. Also $[x^{jf}]U H_0=0$ for $j=1,2,3$, since $B_{jf}=\beta_j$ is strictly fractional there. Comparing $C=U H_0(1+aV)\sum_{i=0}^3\beta_i y^i$ through $3f$ gives
$$
 \beta_1=1-a,\qquad
 \beta_2=1-a\beta_1-p_2a,\qquad
 \beta_3=1-a\beta_2-p_2a\beta_1-p_3a. \tag{5}
$$
Moreover $[x^{jf}](C/U)=1$ for $j=0,1,2,3$ by the same comparison, since the other $[x^{jf}]H_0$ vanish.

## 3. Trace comparison

Now orient so $f$ is earlier than the opposite first fractional index $g$. We use $T=e_1=\operatorname{Tr}(a)\in\{0,1\}$ from [Projection.md](../cubic/Projection.md). At $2f$ the mixed share of the lighter labels on $B$ paired with units on $A$ is precisely $\beta_2$ by §2. Write $G=\gcd(U,P)$ monic, $U=G U_0^{\rm prim}$ and $P=G P_0^{\rm prim}$. Denote the reversals of the two primitive masks padded to the primitive unit degree by a prime. Then $U'=G(U_0^{\rm prim})'$ and $P'=G(P_0^{\rm prim})'$ are disjoint binary masks, and $(U'+aP')B^*$ is binary: this is the reflection of the genuine dice pair described in [Projection.md](../cubic/Projection.md). Define $V'=P'/U'$.

We can also obtain the second trace comparison directly. As the primitive conjugates are pairwise coprime,
$$
 J=C(U'/U)^d G_a(V')/G_a(V)
$$
is binary by reversal of a monic integer divisor. As in Projection.md, $U,U'$ agree through $f$. They in fact agree through $2f$. If a first difference occurs at $i<2f$, the coefficient $J_i$ equals a nonzero multiple $\pm d$ plus
$$
 C_i-T C_{i-f}+T C_{i-g}
$$
(where absent indices are zero): by (4) applied in both orientations $V,V'$ start with just $x^f,x^g$ in this range. The displayed part is in $[-1,2]$, too small to permit a binary answer. At $2f$ both unit coefficients vanish by $B_{2f}>0$, using the full opposite endpoint in the transformed die for $U'$.

At degree $2f$ this gives
$$
 J_{2f}=1-T + T C_{2f-g} + T^2-Tp_2-e_2.
$$
Here $C_{2f-g}=0$ because $[x^{2f}]P' B=0$. Indeed if $P'_j B_{2f-j}>0$ it would cross the pair of weights $1,\beta_2$ in $(U'+aP')B$ to an overfull unit pair in $(U'+aP')^*B$, whose product is binary. To spell out the crossing at any $i$ with $B_i>0$, positions $j,i-j$ use weights $(a,B_{i-j})$ and positions $0,i$ use $(1,B_i)$. After reflecting the first die of span $m$, the pairs $(m,i-j)$ and $(m-j,i)$ have common sum $m+i-j$. The first is a unit pair when $B_{i-j}=1$. Here $i=2f$ and $i-j<f$, so this is exactly the case. Since $P'=x^gU'$ below $2g$, this shows $[x^{2f-g}]U B=0$ and so $C_{2f-g}=0$. Consequently
$$
 u=1-T\in\{0,1\},\quad v=1-e_2-Tp_2\in\{0,1\},
 \qquad [x^f]H=u,\quad [x^{2f}]H=v. \tag{6}
$$
The last two identities follow from §2 and $G_a(V)=1+T y+(Tp_2+e_2)y^2+\cdots$ through $2f$.

## 4. The top three coordinates

The coordinate polynomials $K_i=HV^i$ in the basis $Q_i$ have coefficient one at $if$ and zero below it. Since $[x^{jf}]B=\beta_j$ for $j\le D$, computing $K_i$ at these positions gives its whole table of values on the basis weights. In particular $K_D=U_D$ is binary except possibly on the mask $S$, where its value is $c_D$.

By (4) and (6),
$$
 [x^{df}]K_D=u+D p_2,\qquad
 [x^{(d+1)f}]K_D=v+D(u p_2+p_3)+\binom D2 p_2. \tag{7}
$$
If $p_2=1$, the first coefficient exceeds one and must be the value on $S$. Therefore $q=df$ and the second coefficient is at most the first, giving
$$
 v+(D-1)u+D p_3+ D(D-3)/2\le0.
$$
This leaves only $D=3$, $T=1$, $e_2=p_3=0$. We return to it in §6.

Now assume $p_2=0$. If $p_3=1$ the second coefficient in (7) is at least $D$, so $c_D\ge D$ and $q>df$. At $df$ we then have $K_D=u$ and $K_{D-1}=v+D-1$. But $K_{D-1}=U_{D-1}+uU_D$ by its values on the basis weights, so it is binary before $q$, impossible. Hence $p_3=0$.

Thus $W$ agrees with one through $2f$. Computing on the basis weights gives
$$
 K_D=U_D,\qquad
 K_{D-1}=U_{D-1}+u U_D,\qquad
 K_{D-2}=U_{D-2}+u U_{D-1}+v U_D . \tag{8}
$$
All three polynomials are binary except possibly on $S$, where each has one constant integral value.

## 5. A single exceptional mask forces a third-order departure

There is a first positive index $w$ with $[x^w]W=\varepsilon\ne0$, since otherwise $P=x^f U$ contradicts the degree of $A$. We know $w>2f$. Before offset $w$ the three normalized polynomials $x^{-if}K_i=H W^i$ for $i=D-2,D-1,D$ agree. Their coefficients there are binary. Indeed any nonbinary values can only come from $S$, with first offsets $q-if$ for the corresponding indices $i$, which are all distinct. So an earliest nonbinary offset below $w$ could not agree in all three. For the same reason at most one of the three is nonbinary at offset $w$ itself.

The three coefficients at $w$ are $H_w+i\varepsilon$, where $H_w=[x^w]H$. They are distinct integers, so exactly one is nonbinary and $|\varepsilon|=1$. The nonbinary one has index $i_0=D$ or $D-2$, and
$$
                              q=i_0 f+w>w. \tag{9}
$$

For every $n\le w$ the number $B_n+a B_{n-f}$ is an integer, by $V=x^f+O(x^{f+w})$ and $C/U=(1+aV)B$. It is zero or one since $0\le B_i\le1$ and $a<1$. Thus along each progression of step $f$, once a positive coefficient occurs, it starts at one and then follows the iteration $z\mapsto1-az$. These iterates $z_j=1-a+\cdots+(-a)^j$ ($z_0=1$) are positive and distinct by $z_j=(1-(-a)^{j+1})/(1+a)$. In particular $w<df$, since otherwise the progression from zero would have $d+1$ positive values strictly before $q$. If $w$ were not divisible by $f$ then $B_w$ would be zero or repeat an earlier grid weight, and $H_w$ would be a bit as well: $H=K_0$ is its $Q_0$ coordinate. But $H_w+i\varepsilon$ could not then give two bits among three consecutive positive indices $D-2,D-1,D$ since $D\ge3$. Hence $w=jf$ for $3\le j\le D$.

Now $[x^w]U=0$ by $B_w>0$. Comparing $P=x^f UW$ at $w+f$ forces $\varepsilon=1$. Therefore
$$
 H_w=2-D\quad(i_0=D),\qquad H_w=1-D\quad(i_0=D-2). \tag{10}
$$
If $j\ge4$, $K_{D-3}$ is binary at every occurrence of a basis weight. Indeed its values at $lf$ for $D-3\le l\le D$ are $H_{(l-D+3)f}$, all bits since $3f<w$, and its earlier values are zero. But at $(D-3)f+w<q$ it takes the negative value $H_w+D-3$. This is impossible, leaving
$$
                               w=3f,\qquad H_{3f}\le2-D. \tag{11}
$$

## 6. Reversal at $3f$

Return to both cases of §4. Apply §1–2 to the opposite orientation, that is, to $(U'+aP')B^*$. Its grid has the same $p_2$ as the original grid. Otherwise the weights at $2g,3g$ would both be new: by (5) the first changes by $\pm a$ and the second changes by a quadratic polynomial with coefficient $\pm2$ at $a^2$. Each can coincide only with the original label of the same polynomial degree, by independence of $1,a,\ldots,a^D$. This contradicts the existence of only one extra weight. As $g>f$, we have through degree $3f$
$$
 V'=x^g+p_2 x^{2g},\qquad
 G_a(V')=1+T x^g+(1-v)x^{2g}.
$$

We claim $U'=U$ through degree $3f$. The cases at hand have $p_3=0$. Suppose there is a first discrepancy at $i<3f$. By the expansion of $G_a(V')/G_a(V)$, the corresponding coefficient of $J$ would be $\pm d$ plus
$$
 C_i-T C_{i-f}+T C_{i-g}+(T-1+v) C_{i-2f}
 +(1-v) C_{i-2g}-T C_{i-f-g}.
$$
This expression is between $-2$ and 3, since $T,v$ are bits. Thus $J_i$ cannot be binary. At $3f$ both unit coefficients vanish by positivity of $B_{3f}$ and endpoint fullness as before.

Also $[x^{3f}]P' B=0$. For $[x^j]P'=1$ we have $3f-j<2f$. A unit at $3f-j$ is excluded by crossing as in §3. If $B_{3f-j}$ were fractional, it would equal $\beta_1$ and $B_{2f-j}=1$ by the shifted-copy result of §2, contradicting $[x^{2f}]P'B=0$. Since $P'=U'(x^g+p_2 x^{2g})$ through $3f$, we have $[x^{3f-g}]UB=0$. Since $3f-g<2f$, this gives $C_{3f-g}=a[x^{2f-g}]UB=a C_{2f-g}=0$.

Reading $J$ at $3f$ now gives
$$
 J_{3f}=H_{3f}+(1-v) C_{3f-2g},\qquad
 H_{3f}=1-Tv-(1-v)u-2e_2 p_2-e_3.
$$
In the second equation we used $[x^{3f}](C/U)=1$ and the first three coefficients of $G_a(V)$. In the first, $[x^{3f}](C/G_a(V))=H_{3f}$ since all positive unit shifts in $U H$ have zero contribution there: by (1) the support of $H=K_0$ is contained in that of $B$, and every $B_{3f-u}$ with $u$ a positive unit is zero by the grid-copy argument in §2. Equivalently one can expand directly using $C_{jf}=1$ for $0\le j\le3$.

In the case $p_2=0$, (11) and $H_{3f}\ge-1$ require $D=3$, $v=0$ and $H_{3f}=-1$. Thus $e_2=1$ and $e_3=1+T$. If $T=0$ the monic quartic gives $e_4=a-a^2-a^4$, strictly between $-1$ and $1$, impossible. If $T=1$, it gives $e_4=2a-a^2+a^3-a^4$, strictly between zero and two, whence $e_4=1$. The polynomial then has root one, impossible by irreducibility.

In the exceptional case $p_2=1$, $D=3$, $T=1$, $e_2=p_3=0$ and $v=0$. The vanishing of $[x^{3f}]P' B$ also forces $[x^{3f-2g}]U B=0$, hence $C_{3f-2g}=0$. Thus $J_{3f}=H_{3f}=1-e_3$ is a bit, and $e_4=a(e_3+a^2-a^3)$ is strictly between zero and one, again impossible. This proves the claim.

The argument is written mathematics pending independent review. The cited earlier results include the $d=3$ case. The proof for $d\ge4$ uses the trace normalization and reversal principle, and is independent of the small-field enumeration.

[The symbolic checks](check_plus.py) verify the trace bounds, the first grid equations, the top-coordinate inequality and the quartic identities. Run with Python 3 and SymPy, with assertions enabled.
