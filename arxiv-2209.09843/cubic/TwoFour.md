# Two probability values against four

**Proposed theorem.** Let $X,Y$ be independent random variables of finite integer support, with at most two distinct positive probabilities on $X$ and at most four on $Y$. If $X+Y$ is uniform on its support, both dice are fair. No bound is placed on the number of representations of a total.

[When unfair dice need at least four ways to make one sum, §5](https://hexagonmath.org/pdf/2612.01146v1#page=5) gives a result under a three-representation bound. [Long, *Coefficient fields*, §3 and Appendices D–G](https://github.com/octonion/unfair_dice/blob/main/research/arithmetic/coefficient_fields.md) treats the quartic branch and identifies the remaining non-totally-real cubic issue. We use the [basis criterion](Basis.md) and the [trace argument](Trace.md). The method of shifted copies is related to [TP, §3](https://hexagonmath.org/pdf/2612.03877v1).

## 1. Setup

Write $A=U+aP$ for the normalized first die, where $U,P$ are the disjoint unit and lighter indicators and $0<a<1$. Assume unfairness and use the endpoint orientation of [Trace.md](Trace.md), with $P$ starting at $f$ and the first reversed lighter index strictly larger. The second die $B$ has weight $b=1-a$ at $f$. Put $C=AB$ and $w=ab$. We have $K=\mathbb Q(a)$ by division. The rational span of the weights of $B$ equals $K$: it contains one and is stable under multiplication by $a$ by $aB=(C-UB)/P$, expanding as a Laurent series. Its dimension is therefore at most four and at least three by the [totally real criterion](https://hexagonmath.org/pdf/2612.00827v1). If the positive weights of $B$ form a rational basis, [Basis.md](Basis.md) excludes the pair. Thus $[K:\mathbb Q]=3$, the field has one real embedding, and $B$ has four positive weights.

We include the short trace and projection details used from the basis method. Write $G=\gcd(U,P)$ monic and $U=G U_0$, $P=G P_0$. Since $G$ divides $A$ it is integral with constant one. Set $A_0=U_0+aP_0$, $m=\deg A_0$, $U_0'=x^m U_0(1/x)$, $P_0'=x^m P_0(1/x)$. The order of $P_0'$ is the reversed first lighter index, strictly greater than $f$. In particular $U_0$ is monic of degree $m$. The polynomials $G U_0'$ and $G P_0'$ are disjoint binary masks. Indeed they are the reversals of $G^* U_0$ and $G^* P_0$ padded to the degree of $A$, and the integer reversal proof of [Trace.md](Trace.md) applies separately to $U,P$ and to $U+P$. Thus the product $G^*A_0 B$ corresponds to genuine dice with the same first and last positions of each first-die weight. In particular $(G U_0')_f=0$, by fullness at the opposite endpoint and $B_f>0$.

Write the monic cubic of $a$ as $z^3-Tz^2+Lz-N$. The three conjugates of $A_0$ are pairwise coprime since $U_0,P_0$ are coprime. Hence
$$
 M=\operatorname{Norm}(A_0)=U_0^3+T U_0^2 P_0+L U_0 P_0^2+N P_0^3
$$
divides $C/G$ in $\mathbb Z[x]$, and $C M^*/M$ is binary. A first difference between $U_0'$ and $U_0$ below $f$ would change a binary coefficient by a nonzero multiple of three upon reversal of $M$. They agree also at $f$ since $(G U_0')_f=U_f=0$. Thus $[x^f](CM^*/M)=1-T$ and $T=0$ or $1$.

Let $i_n=[x^n]PJ$, where $J$ is the unit indicator of $B$. At $2f$ the only double-light pair has weight $w$, so the share $Y$ from second-die lighter labels paired with first-die units equals $1-w-i_{2f}a$, nonzero by degree. By the transfer in [Shares.md](Shares.md), applied only on the $A$ side, this is the mixed coefficient of $G A_0^* B$ at $2f$. This step needs rational independence of $1,a$ alone. By [Trace.md](Trace.md),
$$
 \operatorname{Tr}Y+\lambda\in\{2,3\},\qquad \lambda=L-\binom T2.
$$
Indeed all active nonreciprocal factors of $M$ have multiplicity one since the conjugates are coprime and such factors in $C$ are simple. Therefore $\lambda+i_{2f}T\in\{0,1\}$. Since $1\le N\le L-T$ by the signs of the cubic at zero and one, the only possibility is
$$
                 a^3+a=1.
$$
In particular $2/3<a<7/10$, by substitution and monotonicity. Since $T=0$, the first-difference argument for $M$ now shows $U_0'=U_0$ below $2f$.

## 2. The forbidden projection

Let $\phi$ be the rational functional on $K$ sending $1,a,a^2$ all to one. We emphasize that this is linear evaluation in the fixed basis, not multiplicative evaluation. We claim that some coefficient of $B$ must map outside $\{0,1\}$.

Put $V=P/U=P_0/U_0$ and $H=C/(U(1+V^2+V^3))$. Then
$$
 B=H(1-aV+(1+a^2)V^2),\qquad
 H=U_0^2 C/(G M).
$$
If $D=\phi(B)$ is binary then $D=(U_0^2-U_0P_0+2P_0^2)C/(GM)$. The factor in parentheses is integral, monic, and has constant one. Reversing it preserves binarity. At the first altered position $f$ the reversed factor minus the original has coefficient one: $U_0$ and $U_0'$ agree through $f$, $P_0$ starts at $f$ with coefficient one, and $P_0'$ starts later. Consequently the new binary polynomial increases its coefficient at $f$ by one, and it decreases its coefficient at distance $f$ from the upper end by one. But $B_{\deg B-f}=0$ by fullness and $A_f=a>0$. This is impossible.

For a version of this obstruction in arbitrary degree, see [Projection.md](Projection.md).

## 3. The four weights

The coefficient $B_{2f}$ is a polynomial of degree exactly two in $a$ with leading coefficient one by division: $C/U$ starts at one and $V$ starts at $f$ with coefficient one. Write $c=B_{2f}$ and call the remaining weight $d$, first appearing at $q$. Let $J,Q,R,S$ respectively be the masks of $1,b,c,d$ on $B$. The first occurrence of $c$ is at $2f$. Let $\gamma$ be the coefficient of $a^2$ in $d$. In the formula for $B$ above we have
$$
 H V^2=R+\gamma S.
$$
If $q<2f$, then $\gamma=0$. The identity $H V^2=R$ implies $V=x^f$ below $2f$: any first change in $V/x^f$ in degree $h<f$ would make $R_{2f+h}=J_h+2[V/x^f]_h$ nonbinary, as $H=J$ below $f$. Thus the linear coefficient of $d$ at $q$ is $-J_{q-f}$ by division, either zero or minus one. Since $d$ lies strictly between zero and one and its coordinates are integral, this would make $d=b$. Hence $q>2f$.

For counts at a total use
$$
 (a,b,c,d,w,ac,ad)\quad\leftrightarrow\quad
 (i,j,r,y,k,\ell,g)=(PJ,UQ,UR,US,PQ,PR,PS).
$$
In particular $c=1-w-Ea-G_1 b$ with $E=i_{2f}\le1$, $G_1=j_{2f}$. Hence $\phi(c)=1-E$.

**Case $2f<q<3f$.** Compare $P/x^f,Q/x^f,R/x^{2f}$ with $U,J,J$ through offsets $0\le h<q-2f$. At a first departure, $i=j$ below $2f$ forces equal changes $\delta$ in the first two copies, either zero or one by uniqueness of unit pairs. At $2f+h$ the quadratic coordinate gives $r=k$ since $y=0$, namely
$$
 (UJ)_h+R_{2f+h}-J_h=(UJ)_h+2\delta.
$$
Thus no change occurs. At $h=q-2f$ the first two changes are still equal to some $\delta\in\{0,1\}$. We have $k_q=(UJ)_h+2\delta$, $r_q=(UJ)_h-J_h$ and $y_q=1$. In particular $r_q\le k_q$.

At the first departure of $S$, $\gamma=k_q-r_q=J_h+2\delta$. The conditions $\delta=1$ and $J_h=1$ cannot both hold because $Q_{f+h}=J_h+\delta$ is binary. Thus $\gamma$ is $0,1$ or $2$. If $\gamma\ne 2$, the coefficients of $R+\gamma S$ are binary everywhere. Comparing $H V^2$ with this polynomial shows again that $V=x^f$ below $2f$. The relation $i=j$ below $2f$ gives $Q=x^f J$ there. Now $G_1=0$ by $Q_{2f}=0$ and $(UJ)_f=0$. Thus $c=1-w-Ea$. If $E=0$ and $r_q>0$, then $k_q\ge r_q$ gives both $c$ and $w$ in the row, leaving no room for $d$. Thus $r_q=0$ when $E=0$. If $\gamma=2$ then $\delta=1$ and $(UJ)_h=0$ since $i_{f+h}=j_{f+h}=(UJ)_h+1$; hence $r_q=0$ also. In every case, $r_q(1-E)=0$. From the row at $q$,
$$
 \phi(d)=\phi(1-ia-jb-r c-k w)=1-i
$$
since $w=a-a^2$, and $i\le1$. This contradicts §2.

**Case $q\ge3f$.** The same copy argument with $y=0$ now works through all offsets below $f$. Therefore $G_1=0$, $E=P_{2f}$, and $c=1-w-Ea$. At $3f$ we have $k=E$, $\ell=1$, $r=R_{3f}$ and $y=S_{3f}$. This follows by multiplying the shifted copies, using $Q_{2f}=0$ and $(UJ)_f=0$.

If $E=0$, then $1-ac=a^2$. No $a$ or $c$ fits in this residual. It cannot be a multiple of $b$ by degree, so $q=3f$ and $d=a^2-jb$ maps to one, again impossible.

If $E=1$, then $c=b^2$ and $1-w-ac=2-5b+3b^2$. If $q>3f$, the remaining terms at $3f$ would be $ia+jb+rb^2$, requiring $i=2$ by the constant coefficient, impossible. Thus $q=3f$ and $r=0$. If $i=1$, the residual $d=2-5b+3b^2-ia-jb$ maps to one and we are done. Otherwise $i=0$ and $d=-j+(j-1)a+3a^2$ with $0\le j\le2$, since $1-w-ac=3a^2-a<3b$ by $a<7/10$.

At $4f$, with $j=j_{3f}$, we have $k=j$, $\ell=g=1$. Indeed the error product in
$$
 PQ=x^f(PJ+UQ)-x^{2f}UJ+(P-x^f U)(Q-x^f J)
$$
vanishes through $4f$ by $Q_{2f}=0$ and $J_f=0$, and $(UJ)_{2f}=0$. Also $PR=x^f UR+(P-x^f U)R$ gives $\ell=r_{3f}+P_{2f}=1$, and $PS$ starts at $4f$. The known terms add to $j w+ac+ad=4-3a-3a^2$. The rest therefore satisfy
$$
 j'+r'-jy'=-3,\qquad r'+3y'=3,
$$
where $j',r',y'$ count $b,c,d$ respectively. The second equality forces $y'\le1$, contradicting the first.

This proves the theorem. No bound on the representation counts was used; the argument after the general field and basis reductions is elementary and does not require a classification by computation. The full Letac problem remains open here.
