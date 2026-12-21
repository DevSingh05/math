# A shorter interval for the fourth weight

Continue from [LateRank.md](LateRank.md). The normalized dice have weights
$$
        A=F+aP+uR,\qquad B=J+bQ+\beta S+\eta W,\qquad C=AB.
$$
Here $1,a,u$ have rational rank two, $u=c+ka$ with $c,k\in\mathbb Z$, $u\ne b=1-a$, and $a$ generates a cubic field with one real place. The first fractional labels occur at $f$ in the earlier orientation, and $\beta=B_{2f}$. Write $p,q$ for the first positions of $R,W$. The previous reduction gives $2f<q<3f$, with quadratic coordinate polynomial $D=S+2W$.

**Proposed theorem.** If $p>2f$, then $q<5f/2$.

We use the following notation. Set $e=q-2f$, $n=f+e$, $y=x^f$ and $g>f$ for the common first fractional position in the reversed orientation. Use $a^3-Ta^2+La-N=0$, $\lambda=L-\binom T2$, and $Z=V/U$ with $V=P+kR,\ U=F+cR$. The coordinate series $K_0,K_1,D$ are as in [LateRank.md, §1](LateRank.md). In particular $K_1=ZK_0$, $D=Z^2K_0$. Negative indices give zero.

## 1. Two initial rows

Suppose $p>2f$ and $e\ge f/2$. By [Departure.md](Departure.md) the first off-progression change is at $n$, since the first possible change of $D/J$ is $f$ later with magnitude two. Explicitly, a change earlier than $n$ would force a difference of two bits of magnitude two before $q$, and at $q$ the coefficient $D_q=2$ cannot be the copy $J_e$. Since $p>2f$, the change is a fresh pair $P_n=Q_n=1$ with $F_e=J_e=0$. Also $[x^e]FJ=0$: the earlier copies of the unit indicators at offset less than $e$ would otherwise give further contributions at $n$.

Write $i=[x^{2f}]PJ$, $j=[x^{2f}]FQ$. Then
$$
 \beta=1-ab-ia-jb,\qquad ij=0.
$$
By the first trace comparison in LateRank §1, $T\in\{0,1,3\}$. Through $2f$ the positive labels of $B^*$ can only be $1,b$ because the first fractional index of the reversed pair exceeds $f$ and formal division gives only affine coordinates up to $2f$. Thus the mixed coefficient $[x^{2f}]AB^*$ has nonnegative trace. By [Trace.md](../cubic/Trace.md), $\lambda\le3$. The signs of the cubic at zero and one imply $1\le N\le L-T$, so $\lambda\ge1$.

If $T=3$, we must have $i=0$. Indeed $[x^{2f}]A^* B$ contains $\beta$, with only copies of $b$ as possible further terms: a pair using a unit on $B$ would cross the pair contributing $\beta$ and overfill an original sum. Since $b$ has trace zero the adjusted trace at this row is $3-\lambda-3i\ge0$.

For the third row put $\epsilon=1$ if $2e=f$ and zero otherwise. Using
$$
 D=2yK_1-y^2 K_0+(Z-y)^2 K_0
$$
gives
$$
 D_{3f}=1-T+2(i-j)+\epsilon. \tag{1}
$$
Here $K_1(\beta)=1+i-j-T$, $K_0(b)=1-T$, and $Z-y$ begins with $x^n$. Likewise
$$
 PQ=y(PJ+FQ)-y^2 FJ+(P-yF)(Q-yJ)
$$
gives $[x^{3f}]PQ=i+j+\epsilon$.

Since $D_{3f}\in\{0,1,2\}$, $T=3$ is impossible. If $D_{3f}=1$ with $i=j=0$, then $B_{3f}=\beta$ and $\beta+a\beta=1+a^3>1$. The remaining choices are therefore
$$
 \begin{array}{c|c}
 T & (i,j,\epsilon)\\\hline
 0 &(0,0,1),\ (0,1,1)\\
 1 &(0,0,0),\ (1,0,0).
 \end{array}
$$

## 2. Counts to be checked

Below $3f$ the error in the formula for $D$ vanishes. Hence $D=2y Q-y^2J$ there. Since $D=S+2W$ is nonnegative,
$$
 S=y^2J,\qquad W=y(Q-yJ)\pmod{x^{3f}},\qquad Q\ge yJ\quad\text{below }2f.
$$
As usual the inequality is coefficientwise. The row at $q$ has no $\beta$ term because $[x^e]FJ=0$. Its only double-light terms are two copies of $ab$ by the first change. Thus, with $r=[x^q]RJ$,
$$
 \eta=1-2ab-Ia-J_1 b-r u,\qquad
 r=0\text{ if }p>q,\quad r=1\text{ if }p=q . \tag{2}
$$
At $q+f$ the products $PS,PW,RQ$ have counts $1,1,r$ and no $RS,RW$ occurs. For $PS$ use the copies through $q$ and $P_n=1$, and for $RQ$ use $q+f-p<n$. In addition the three totals $p+f,p+2f,p+q$ have respectively their first products $ub,u\beta,u\eta$, each appearing once at that first position. These facts give necessary rows of weight one.

Use the counts of $PJ,FQ,RJ,FS,FW$ at $3f$ as $(i_3,j_3,r_3,s_3,y_3)$. We have
$$
 s_3=S_{3f},\quad y_3=j+W_{3f}.
$$
This follows by multiplying the displayed copies by $F$ and using $[x^f]FJ=0$ and $Q_{2f}=J_f=0$. At $3f$ the only double-light terms are the $i+j+\epsilon$ products $ab$ and one $a\beta$. When $T=1$ we also test the fourth row if there is a prescribed positive product. Here $j=0$. The counts of $PS,PW,RQ$ at $4f$ are
$$
 i,\qquad y_3+\epsilon,\qquad\text{at least }r_3 .
$$
Indeed $PS$ uses $y^2 PJ$ up to the possible term $P_f S_{3f}$, which vanishes since (1) is even. For $PW$ the copy gives $[x^{3f}]PQ-i+W_{3f}$. For $RQ$ use $p>2f$ and $Q\ge yJ$ below $2f$. No $RS,RW$ occurs here.

## 3. Two additional tests

For $T=0$ apply [the projection obstruction](../analytic/Multiple.md) with multiplier one. Each rational functional mapping $1,a$ to one and $\beta$ to zero or one must fail to send $\eta$ to a bit.

For $T=1,L=3$ exclude
$$
                    \beta=b^2,\qquad\eta=-1+2a^2 .
$$
Indeed $X=K_0+3D=J+W$ is binary by the coordinate formulas. Write it as $H(U_0^2+3V_0^2)$ using the notation of [Integral.md](Integral.md). Reversing the second factor alone gives another binary polynomial. The primitive unit polynomial and its reversal agree below $2f$, since both versions of $V_0$ start at or after $f$ and a first earlier discrepancy would change a bit by at least two. At $2f$ the change is $2\delta-3$ with $\delta$ an integer, so it must be one since $X_{2f}=0$. Reversing the same factor decreases the coefficient at distance $2f$ from the upper end by one. Thus $X^*_{2f}=1$. As $B^*$ has no $\eta$ through $2f$, we have $B^*_{2f}=1$. The resulting trace at $[x^{2f}]AB^*$ is at least three, contradicting the bound $3-L=0$.

## 4. A trace bound when $p=q$

Assume $T=1$, $a>1/2$ and $p=q$. We claim
$$
                        \operatorname{Tr}u+1+2L\ge0 . \tag{3}
$$

Use $M$ for the primitive norm on the $A$ side, $H$ for the remaining rational divisor of $B$ as above, and put
$$
 X=AB^*,\qquad Y=C H^*/H,\qquad Y'=Y M^*/M.
$$
The last two are binary. The primitive part of $B$ is the product of the other two conjugates of the primitive part of $A$. Thus $\mathcal N(X/Y)=(Y'/Y)^2$. The series $X/Y$ agrees with one below $f$ by the normalization in [Trace.md](../cubic/Trace.md), since $H$ is the full rational divisor of $B$ by pairwise coprimality of the primitive conjugates. Consequently $\operatorname{Tr} X=Y+2Y'$ below $2f$ by expansion.

Below $2f$, the possible mixed contributions to $X$ are a unit pair, first-die weights $a$ paired with units, or units paired with $b$, mutually exclusive by crossing. The first case has at most one representation, the second at most one since two would cross to give $2a>1$, and the third at most one by the trace bound since $\operatorname{Tr}b=2$. Therefore $X=Y+b(Y'-Y)$ below $2f$ by comparing traces. In particular
$$
                 Y'-Y=F Q^*-P J^* \pmod{x^{2f}},
$$
where the stars on indicators are padded to the degree of the die. Through degrees less than $3f$, the quadratic term in the norm expansion sees only this initial range. Using $e_2(b)=L+1$ yields
$$
 \operatorname{Tr}X+L (Y'-Y)^2/Y=Y+2Y'\pmod{x^{3f}}. \tag{4}
$$

At $q$ the pair $(u,1)$ excludes every contribution from an $A$ unit by crossing. Let $h$ count the products $ab$ and $i'$ the terms $a$ paired with units at this position in $X$. Then $i'\le1$ by the same crossing test and
$$
                       \operatorname{Tr}X_q=\operatorname{Tr}u+i'+2Lh .
$$
To evaluate the correction in (4), replace $Y$ in the denominator by $F J^*$, valid below $f$. This gives three terms
$$
            F(Q^*)^2/J^* + J^*P^2/F - 2P Q^* .
$$
The first has zero coefficient at $q$. Indeed $(Q^*)^2/J^*=S^*+2W^*$ below $3g$ by the quadratic coordinate identity in the other orientation: $Q^*/J^*$ agrees with $V^*/U^*$ below $2g$ by linear coordinates, and $K_0^*/J^*$ agrees with one below $g$. Multiplying by $F$ is excluded at $q$ as just noted. The second term has coefficient $2+[x^e]FJ^*=2$, since $P-yF$ starts at $n$ and the square of this difference starts after $q$. A positive $[x^e]FJ^*$ would give a second $a$ term in $X_n$ alongside the new $P_n$, impossible since $a>1/2$. The final term contributes $-2h$. Thus (4) gives (3).

## 5. Finite enumeration and certificates

The [checker](wide.py) works in the integral power basis of the three possible $T=1$ cubics and six possible $T=0$ cubics from §1. They are strictly increasing with their unique real root in $(0,1)$, hence irreducible. All comparisons use rational intervals. Here is how the extra weights are bounded without a height cutoff.

* For $p<q$, the equation at $p$ solves for $u$ after subtracting some $a,b,\beta,ab$ terms from one. Then (2) gives $\eta$.
* For $p>q$, (2) first gives $\eta$, and the equation at $p$ solves for $u$ using the other weights and their products with $a$.
* For $p=q$, (2) gives $h_0=u+\eta$. At $p+f$ we have at least one $a\beta$ and the products $ub+a\eta$. Subtract the $a\beta$, any other terms of types $a,b,\beta,ab,a\beta$, and as many paired copies of $u+\eta$ as occur. These are all from a fixed finite list of positive numbers. The residual $Z_0$ satisfies either
$$
 (m+b-a)u=Z_0-ah_0\quad\text{or}\quad
 (m+a-b)\eta=Z_0-bh_0
$$
for some integer $m\ge0$. The right side is nonzero since the left coefficient is irrational. Its absolute norm must be divisible by the absolute norm of that coefficient. For $m\ge2$ the latter is at least $(m-2)^3$, since the real parts of all conjugates of $a-b$ are between $-2$ and $2$. This gives a finite bound. Solve the equation and retain integral affine $u$.

After the first-weight equations there are respectively $48,90,86,178,45,118$ weight tuples for the six $T=0$ fields and $38,61,123$ for $T=1$, counting each tuple once per field. The tests in §§1–4 leave just four sets of weights. In the table use $a^3-a^2+La-N=0$.

| $L$ | $N$ | $\beta$ | $\eta$ | $u$ | Sum rows |
|---:|---:|---|---|---|---:|
| 2 | 1 | $b^2$ | $2a^2-a$ | $2a-1$ | 439 |
| 2 | 1 | $1-ab$ | $2a^2-a$ | $2a-1$ | 172 |
| 2 | 1 | $1-ab$ | $1-2ab$ | $2a-1$ | 19 |
| 3 | 2 | $b^2$ | $2a^2-a$ | $3a-2$ | 65 |

All four are excluded by the [integer crossing criterion](../energy/Integer.md). The checker verifies strict negative cost for the required $a+b$ row at $f$ and nonpositive cost for all rows of weight one. In the third family one may split $1-2ab$ into $b$ and $2a^2-a$ at the same position, which gives the third certificate from the second.

Run `python3 -B wide.py` with assertions enabled. Only the standard library is needed. This is a proposed proof with exact finite checks. The cases $p\le2f$ or $2f<q<5f/2$ still require further work.
