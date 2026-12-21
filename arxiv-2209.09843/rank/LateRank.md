# The fourth weight must arrive before the third multiple

**Proposed partial theorem.** Suppose $AB=C$ is a counterexample to [Letac's dice conjecture](https://arxiv.org/pdf/2209.09843#page=2) with three distinct positive weights on $A$, of rational span two, and four on $B$. Normalize and orient as in [ThreeFour.md](../quintic/ThreeFour.md). Write $f$ for the common first fractional position. Then the fourth weight on $B$ must first appear **strictly between $2f$ and $3f$**. No restriction on the multiplicities of the weights or the representation counts of the totals is needed.

The proof builds on [the integral slope](Integral.md), [the first departure](Departure.md), and [the exclusion of the opposite weight](Complement.md). We use a finite calculation with exact arithmetic. The case of an earlier fourth weight remains open in this argument.

## 1. Coordinates

The field is cubic with one real embedding, and the minimal polynomial of $a$ is $X^3-TX^2+LX-N$. Use
$$
 A=F+aP+uR=U+aV,\quad U=F+cR,\quad V=P+kR,\quad u=c+ka,
 \qquad B=J+bQ+\beta S+\eta W,
$$
where $b=1-a$, $\beta=B_{2f}$, and $c,k$ are integers with $k\ne0,1$. We have $u\ne b$. The quadratic coordinate of $\eta$ is two. Let $p,q$ be the starting positions of $R,W$ respectively. We know $q>2f$. We show that $q\ge3f$ is impossible.

Let $G,U_0,V_0,H$ be as in [Integral.md](Integral.md). Write
$$
 Z=V/U,\qquad K_0=H U_0^2,\quad K_1=H U_0 V_0,\quad D=H V_0^2=S+2W.
$$
Then $K_1=Z K_0$, $D=Z^2 K_0$ and
$$
 B=K_0+(T-a)K_1+(L-Ta+a^2)D.
$$
Write $K_i(z)$ for the value of the coordinate $K_i$ on a weight $z$. Thus if $z=z_0+z_1a+z_2a^2$,
$$
 K_1(z)=-z_1-T z_2,\qquad K_0(z)=z_0-T K_1(z)-L z_2.
$$
In particular $K_1(b)=1$ and $K_0(b)=1-T$.

We have $0\le T\le3$ by [Trace.md](../cubic/Trace.md), and $T\ne2$. Indeed, denoting by a prime the reversals of $U_0,V_0$ padded to $\deg U_0$, reversing the norm of $U_0+aV_0$ preserves binarity of $C$ since that norm is an integral divisor. Here $U_0$ is integral by division by $G$, and $V_0'$ starts strictly beyond $f$. Thus $U_0'=U_0$ below $f$, since a first change there would be multiplied by three in the norm reversal. At $f$ the change is $3\delta-T$ for an integer $\delta$, necessarily zero or minus one since $C_f=1$.

## 2. The first three multiples

Assume $q\ge3f$. The first change $n$ off the progression in [Departure.md](Departure.md) has $n>2f$. Indeed $D/J$ would otherwise first change at $n+f<3f$ by twice a nonzero integer. Its coefficient there is a difference of bits, since $W$ has not yet begun. Thus $p\ge2f$, and
$$
 P=x^f F,\quad Q=x^f J\pmod{x^{2f}},\qquad
 S=x^{2f}J\pmod{x^{3f}}.
$$
For $S$ this uses $D/J$ through the same range. At $2f$ we have
$$
 \beta=1-ab-A_{2f},\qquad [x^{3f}]D=1-T+2m,\qquad
 m=0,1,k\quad\text{according as } A_{2f}=0,a,u.
$$
The first equation follows from the copies and $[x^f]FJ=0$. The second follows from $Z=x^f+m x^{2f}$ through $2f$ and $K_0(b)=1-T$.

If $p=2f$, the bit range $0\le1-T+2k\le2$ forces $T=3,k=2$. Then $c\in\{-1,0\}$ and $\operatorname{Tr}u\ge3$. Through $2f$ the reversed partner has only $1,b$ as possible positive weights by formal division, since both other weights have nonzero quadratic coordinate. Thus the mixed coefficient $[x^{2f}]AB^*$ has trace at least three, but its upper bound in [Trace.md](../cubic/Trace.md) is $3+\binom T2-L<3$ by $L\ge T+1$. The latter inequality follows from the signs of the cubic at zero and one.

So $p>2f$. Put $t=P_{2f}\in\{0,1\}$, hence $m=t$. If $T=3$ the range for $D_{3f}$ forces $t=1$, which gives the same trace contradiction. If $T=0$ we must have $t=0$, $D_{3f}=1$ and $B_{3f}=\beta=1-ab$. But $\beta+a\beta=1+a^3>1$. Thus
$$
 T=1,\quad 2\le L\le3-t,\quad 1\le N\le L-1,\quad \beta=1-ab-ta,\quad D_{3f}=2t .
$$
The upper bound uses the nonnegative traces of the single weights in $AB^*$ at $2f$, including $a$ if $t=1$. At $3f$, $B_{3f}$ is $\eta$ if $t=1$ and either $0$ or $b$ otherwise.

## 3. A second use of the first change

By [Departure.md](Departure.md) and $u\ne b$, the first off-progression change satisfies $B_n=b$, $B_{n+f}=\eta$, with no earlier occupied position of $B$ in that residue. Write $Z_0$ for the subseries of $Z$ supported on multiples of $f$. The exact identity
$$
 D=2Z_0 K_1-Z_0^2 K_0+(Z-Z_0)^2 K_0
$$
has error term starting at $2n>n+2f$. Since $Z_0$ begins $x^f+t x^{2f}+\cdots$, at $n+2f$ this gives
$$
 D_{n+2f}=2K_1(\eta)+2t.
$$
Consequently $v=K_1(\eta)\in\{-t,1-t\}$ and $\eta=h-(2+v)a+2a^2$ for an integer $h$ in $[-4,4]$ by $0<\eta,a<1$. The same identity at $4f$ gives
$$
 D_{4f}=2 K_1(B_{3f})+t^2-1+L+t. \tag{1}
$$
Indeed $K_1(\beta)=t$, $K_0(\beta)=1-L-t$, $K_0(b)=0$, and the coefficient of $Z_0$ at $3f$ cancels.

## 4. Finite candidates

At any total with lighter contributions record the counts of
$$
 (PJ,FQ,RJ,FS,FW,PQ,PS,PW,RQ,RS,RW)
$$
in this order. The first five counts at $jf$ are denoted $(i_j,j_j,r_j,s_j,y_j)$ below. Let $k_j$ be the sixth count. The corresponding products have weights
$$
 (a,b,u,\beta,\eta,ab,a\beta,a\eta,ub,u\beta,u\eta).
$$
There is no unit pair on such a row, so the dot product of counts and weights is one.

All possible $u$ are obtained from the equation at $p$, where $u$ occurs once and every other product is among $a,b,\beta,\eta,ab,a\beta,a\eta$. Enumerate all multisets of these positive numbers of total less than one and retain the positive residuals strictly below one with integral affine coordinates, excluding $a,b$. For every resulting tuple of weights, enumerate all nonnegative integer rows of weight one. Each of the eleven products must occur in some such row.

By the copies in §2 the last six counts at $3f$ and $4f$ respectively are
$$
 (t,1,0,0,0,0),\qquad(i_3+j_3,t,y_3,r_3,0,0).
$$
For instance, writing $y=x^f$, we have
$$
 PQ=y(PJ+FQ)-y^2FJ+(P-yF)(Q-yJ).
$$
The error is zero through $4f$ since $Q_{2f}=0$, and $FJ$ vanishes at $f,2f$. The analogous formula $PS=yFS+(P-yF)S$ gives $t$ at $4f$, since $s_3=0$ by the copies and $S_{3f}=0$. At $3f$ we have $y_3=t$ as well. The fourth row has a positive interior contribution: when $t=0$, some $i_3,j_3,r_3$ is positive since $a\beta<1$.

The [exact checker](late_rank.py) also uses (1), testing both possible values of $Q_{3f}$ consistent with $y_3,j_3$ and requiring the label corresponding to a positive $D_{4f}$ to occur. There are just four sets of weights.

| Family | $L$ | $N$ | $t$ | $u$ | $\eta$ |
|---|---:|---:|---:|---|---|
| I | 2 | 1 | 0 | $2a-1$ | $1-2a+2a^2$ |
| II | 2 | 1 | 1 | $2a-1$ | $-a+2a^2$ |
| III | 3 | 1 | 0 | $1-2a$ | $1-3a+2a^2$ |
| IV | 3 | 1 | 0 | $1-2a$ | $1-2a+2a^2$ |

## 5. Three immediate exclusions

For III and IV the surviving rows have $i_3=2$ and $B_{4f}=\eta$. At total $5f$ this forces at least two $a\beta$ products and one $a\eta$. Indeed each contributing $P$ index at $3f$ is greater than $2f$, since $P_{2f}=0$ and earlier copies would imply $[x^{2f}]FJ>0$. Its partner unit is therefore below $f$ and has a $\beta$ copy $2f$ later. The $a\eta$ comes from $P_f$. Neither family has any row of weight one with those contributions.

In family I, $K_1=Q$ and $X=K_0+2D=J+S+W$ are binary. Form $K_1',X',D'$ by replacing $U_0,V_0$ by their padded reversals, leaving $H$ alone. Then $K_1',X'$ are binary by integral reversal of the factors following $H$, accounting for an initial monomial in the case of $K_1'$. Now $X=H(U_0^2+2V_0^2)$. Since $V_0$ starts at $f$ and $V_0'$ starts later, a first discrepancy between $U_0$ and $U_0'$ below $2f$ would cause a change of at least two in $X$, impossible. At $2f$ the change in $X$ is $2\Delta-2$ with $\Delta=[x^{2f}](U_0'-U_0)$. Hence $\Delta=1$ and $X'_{2f}=X_{2f}=1$.

Reverse the primitive cubic norm factor in $C$. The resulting binary polynomial is
$$
 C'=G U_0'(X'+K_1')+G V_0' D'.
$$
This follows by expanding the cubic norm with $T=N=1,L=2$. The second term starts after $3f$. But $G U_0'$ agrees with $F$ below $2f$ and has coefficient one at $2f$ since $p>2f$. Thus $C'_{2f}\ge2$, impossible.

## 6. Family II

Here $D_{4f}=1$, and the first five counts at $3f,4f$ respectively are
$$
 (i,1-i,1-i,0,1),\qquad(0,0,2+i,1,1-i),\qquad i\in\{0,1\}.
$$
We need more information than individual rows. Put $E=Q-yJ$ with $y=x^f$. We will show
$$
 S=y^2J,\qquad W=y^3J+yE\pmod{x^{4f}},\qquad
 [x^j]E\ge0\quad(j<3f). \tag{2}
$$
Indeed $K_1=Q+S-W$ and $K_0=J-2S-3W$. In §3 use $Z_0=y+y^2$ instead of the full grid series; the squared error still vanishes below $4f$. At $3f+h$ with $0\le h<f$, substitution gives
$$
 D_{3f+h}=2Q_{2f+h}+2J_h-J_{f+h}.
$$
At most one of $Q_{2f+h}$ and $J_h$ can be one by the earlier copy of $S$. If $J_{f+h}=1$, then $J_h=0$ since $A_f>0$. Nonnegativity forces $Q_{2f+h}=1$, whence $D_{3f+h}=1$. Otherwise the displayed expression is zero or two. This gives (2).

At $5f$, the four counts of $PS,PW,RS,RW$ are, in order,
$$
 1+i,\quad 2-i,\quad 1-i,\quad0 ,
 \qquad [x^{5f}]RQ\ge2+i.
$$
For $PS$ write $PS=yFS+(P-yF)S$ and use (2) in the second term. Similarly $PW=yFW+(P-yF)W$ and $W_{3f}=1$. Also $RS$ gives $r_3$ since $p>2f$, and $RQ=yRJ+RE$ gives the inequality. The row checker retains four possibilities if $i=0$, three if $i=1$.

Finally at $6f$ the four counts of $PS,PW,RS,RW$ must be
$$
 s_5+1,\quad y_5+i+k_5,\quad 2+i,\quad 1-i. \tag{3}
$$
For $PS=yFS+(P-yF)S$, the term $(P-yF)y^2J$ contributes zero by $i_4=0$ and $[x^{3f}]FJ=0$. The first omitted term in $S-y^2J$ is at $4f$ and equals one, giving the extra one. For $PW=yFW+(P-yF)W$, equation (2) gives the two extra counts $i_3$ and $[x^{5f}](P-yF)E=k_5-i_4-j_4+[x^{3f}]FJ=k_5$. The two $R$ products again follow from (2) and $p>2f$. The prescribed counts ensure a positive contribution at both totals. For each of the seven possible fifth rows, no sixth row of weight one satisfies (3).

## Reproduction

Run `python3 late_rank.py` from this directory with assertions enabled. The checker uses only the standard library. It compares cubic-field elements by rational bisection at the unique real root. It enumerates counts up to the positive residual and solves three independent coordinates by Cramer's rule. For $(L,N,t)=(2,1,0),(2,1,1),(3,1,0),(3,2,0)$ respectively, it tests $6,22,32,8$ weight sets from the first occurrence of $u$. The counts passing the product-coverage test are $1,3,2,0$ and the numbers of compatible third and fourth row prefixes are $1,2,2,0$. All remaining finite claims in §§5 and 6 are checked in the same run.

The proof is proposed for independent review and does not cover $2f<q<3f$.

[Rank.lean](Rank.lean) checks seven auxiliary algebraic and integer steps used here and in the preceding reductions. It does not formalize the full argument.
