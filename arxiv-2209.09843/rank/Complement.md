# Excluding a copy of the opposite weight

In the rank-two case of [Departure.md](Departure.md), the third weight on the first die cannot be $u=b=1-a$. This extends the two-versus-four calculation in [TwoFour.md](../cubic/TwoFour.md) to the case in which $b$ appears on both dice. Write
$$
 A=F+aP+bR,\qquad B=J+bQ+\beta S+\eta W,\qquad w=ab,
$$
and keep $p,q$ for the first positions of $R,W$. By the preceding reduction $q>2f$.

## 1. The cubic and the projection

Let $G$ be the maximal monic rational divisor of $A$. It divides both $F+P$ and $F+R$ by the independence of $a,b$ in $A=a(F+P)+b(F+R)$. Replacing $G$ by its reversal $G^*$ preserves binarity of both masks. The transformed die still has weights among $0,1,a,b$ since an overlap gives one. Also its first fractional positions from both ends and the weights there are unchanged, by looking at the difference of the two masks.

Thus the trace transfer of [TwoFour.md, §1](../cubic/TwoFour.md) still applies on this side. Here the three conjugates of $A/G$ are pairwise coprime as in [Integral.md](Integral.md). For clarity, $E=G(A/G)^*B$ is a genuine mixed product. It has $E_f=b$, $C_f=1$, and agrees with $C$ below $f$ by the norm comparison in [Trace.md](../cubic/Trace.md). The norm ratio reverses an integral divisor with multiplicity one, so $T=\operatorname{Tr}a\in\{0,1\}$. At $2f$, $E$ contains exactly the share $Y$ of lighter labels of $B$ paired with units of $A$. Indeed these use unit positions at most $f$, which agree after the transformation and reflection. The share contains $\beta$, so a further contribution using a unit of $B$ is impossible by crossing back into the transformed binary pair. Two lighter labels cannot contribute together in the mixed product.

Write $i=[x^{2f}]PJ$, $r=[x^{2f}]RJ$. Then $Y=1-w-ia-rb$, and the adjusted trace of $E_{2f}$ equals either two or three since $C_{2f}=1$ and each primitive norm factor is simple if nonreciprocal. Using the notation $X^3-TX^2+LX-N$ this says
$$
 L+iT+r(3-T)\in\{0,1\}.
$$
The signs of the cubic at zero and one give $1\le N\le L-T$. Hence
$$
 a^3+a=1,\qquad r=0,\qquad p\ne2f .
$$
In particular $2/3<a<7/10$, by substitution. Write $\phi$ for the rational linear map sending $1,a,a^2$ to one. By [the general projection rule](../analytic/Multiple.md) with multiplier one, it is impossible for all weights of $B$ to have binary images, since $T=0$ and $\phi(a)=1$.

## 2. An early second quadratic weight

We have $\beta=1-w-ia-jb$ with $j=[x^{2f}]FQ$. Thus $\phi(\beta)=1-i$ is a bit, since $a>1/2$. Suppose $q<3f$. Since the quadratic coordinate of $\eta$ is neither zero nor one, [the doubled departure](Departure.md#2-doubling-the-change) forces the first off-progression change to occur at $n=q-f=f+e$, with $0<e<f$. Indeed the first change of $D/J$ off the progression is then at $q$, where its coefficient is $\gamma-J_e$, unless an earlier change has already altered $S$. In the latter event the change at $n+f<q$ would have absolute value at least two but be a difference of bits.

Below offset $e$ the lighter masks $P,Q,S$ coincide with the respective copies $x^f F,x^f J,x^{2f}J$ after removing their initial monomials. No $R$ occurs below $n$. At $n$ there are two possibilities.

* With no earlier unit we get $P_n=Q_n=1$ and $[x^e]FJ=0$ by fullness. The only double-light contributions at $q$ are two copies of $ab$.
* With the earlier unit on $B$ we have $J_e=1$, and $b$ transfers to $R_n$ with $Q_n=0$. Then $[x^e]FJ=1$ and the only double-light term at $q$ is $b^2$.

An earlier unit on $A$ could only split $a$ as $b+b$, impossible. The double-light counts above follow by multiplying the two shifted copies through offset $e$ and inserting the changed entries at $n$. Also $[x^q]FS=[x^e]FJ-J_e=0$ in both cases since $W_q=1$. Thus $\eta$ is one minus the listed terms and some copies of $a$ and $b$. There is at most one copy of $a$, so $\phi(\eta)$ is a bit, a contradiction.

## 3. Two later rows

Now $q\ge3f$. There is no change of the indicator ratios off the progression below $2f$, since an earlier one would change $D/J$ by twice a nonzero integer below $3f$. In particular $p>2f$. We have
$$
 P=x^f F,\quad Q=x^f J\pmod{x^{2f}},\qquad S=x^{2f}J\pmod{x^{3f}}.
$$
Write $d=P_{2f}$. It follows that $\beta=1-w-da$. Since the signed slope ratio $(P-R)/(F+R)$ starts with $x^f+d x^{2f}$ through $2f$, formula (1) of [Integral.md](Integral.md), or its expression using $H_1$, gives $D_{3f}=1+2d$. Here $[x^f]H_1=1$ by $T=0$. If $d=0$ then $B_{3f}=\beta$, already giving $\beta+a\beta=1+a^3>1$. Therefore $d=1$, $\beta=b^2$, $q=3f$ and $\gamma=3$.

Let $i_3,j_3,r_3$ be the counts of $PJ,FQ,RJ$ at $3f$. The contributions there from $PQ,PS,FS$ occur respectively $1,1,0$ times by the copies above, and no term $RQ$ occurs yet. Hence
$$
 \eta=1-w-ab^2-i_3a-(j_3+r_3)b
      =2-5b+3b^2-i_3a-(j_3+r_3)b .
$$
If $i_3=1$ the projection gives a bit. Thus $i_3=0$ and $j=j_3+r_3\le2$ since $1-w-ab^2=3a^2-a<3b$.

At $4f$ the products $PQ,PS,PW,RQ$ have counts $j_3,1,1,r_3$. For $PQ$ use
$$
 PQ=x^f(PJ+FQ)-x^{2f}FJ+(P-x^f F)(Q-x^f J)
$$
where the error vanishes through $4f$ by $Q_{2f}=J_f=0$ and $[x^{2f}]FJ=0$. For $PS$ use $P=x^f F+(P-x^f F)$ and $[x^{3f}]FS=0$; for $RQ$ use $p>2f$. No other product of two lighter labels occurs. Their total is
$$
 j w+ab^2+a\eta+r_3(b^2-ab)=4-3a-3a^2+r_3(1-3a+2a^2).
$$
Let $j',r',y'$ count the remaining individual copies of $b,b^2,\eta$ respectively, including both sources of $b$. Comparing constant and quadratic coordinates gives
$$
 j'+r'-j y'=-3-r_3,\qquad r'+3y'=3-2r_3 .
$$
The second equality gives $y'\le1$ and the first is then impossible. Thus the case $u=b$ is excluded.
