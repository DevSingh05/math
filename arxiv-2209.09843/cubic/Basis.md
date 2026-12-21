# One common lighter weight forces a dependent partner

**Proposed theorem.** Let $A=U+aP$ where $U,P$ are nonempty disjoint indicator polynomials, $U$ contains both endpoints, and $0<a<1$. Suppose $A B=C$ is binary with $B$ monic nonnegative of constant coefficient one. Let $d=[\mathbb Q(a):\mathbb Q]$. Then the distinct positive coefficients of $B$ span $\mathbb Q(a)$ and there must be **at least $d+1$ of them**.

There is no bound on the number of labels of either die, the multiplicity of any weight or the number of representations of a sum. This is a restriction on possible counterexamples to [Letac's conjecture](https://arxiv.org/pdf/2209.09843#page=2). For the span argument, quartic case, and the multiplication-basis viewpoint, see [Long, §3 and Appendices D–G](https://github.com/octonion/unfair_dice/blob/main/research/arithmetic/coefficient_fields.md). We use the first trace comparison from [Trace.md](Trace.md) and [Shares.md](Shares.md) to get a proof independent of the field degree.

## The first trace

All coefficients are algebraic integers. Formal division $B=C/A$ puts them in $K=\mathbb Q(a)$. The rational span of the coefficients of $B$ is stable under multiplication by $a$ by expanding $aB=(C-UB)/P$ as a Laurent series. Since it contains one it is all of $K$. Also $d\ge3$ since the totally real case is impossible by [the totally real criterion](https://hexagonmath.org/pdf/2612.00827v1).

Suppose there are exactly $d$ distinct positive coefficients of $B$, necessarily a basis. Orient the pair so the first fractional index $f$ is earlier than the first one from the right. Write $b=1-a=B_f$ and let $T=\operatorname{Tr}_{K/\mathbb Q}(a)$. Both sets of distinct weights are rationally independent, so by [Shares.md](Shares.md), $1\le T<d$.

In fact **$T=1$**. To see this, write $G=\gcd(U,P)$ monic, $U=G U_0$, $P=G P_0$, so $G$ is the maximal monic rational divisor of $A$. It has constant term one as a monic divisor of $C$ without positive roots. Distinct conjugates of $A/G=U_0+aP_0$ are pairwise coprime since $U_0,P_0$ are coprime. In particular the norm is an integral divisor of $C$ with every nonreciprocal irreducible present just once if at all.

Use $D=G(A/G)^* B$ as in the proof of [Shares.md](Shares.md), now flipping the primitive part of $A$. Here $D_f=b$ and $C_f=1$. The coefficient at $f$ in the norm ratio $\mathcal N(D/C)$ is $-T$. By simplicity of the active factors this norm ratio reverses an integer divisor of $C$, so multiplying it by $C$ gives a binary polynomial $J$. Equivalently $J_f=1-T$, which proves the claim. Moreover the quantities $q_i$ of [Trace.md](Trace.md), for this orientation, satisfy
$$
 q_i=(d-1)C_i+J_i\quad (i\le2f).
$$
Indeed each contributing flip has multiplicity one and two distinct flip deviations cannot interact through $2f$.

## Binary indicators force a long agreement

Let $\beta_0,\ldots,\beta_{d-1}$ be the positive coefficients of $B$ ordered by first occurrence. Write $B=\sum_j\beta_j H_j$ for their disjoint indicator polynomials. Then $\beta_j$ first occurs at $jf$, with expansion $(-a)^j$ plus lower powers with integer coefficients. Indeed in
$$
 B=\sum_{i\ge0}(-a)^i CP^i/U^{i+1}
$$
the term of order $i$ first contributes at $if$ with coefficient $(-a)^i$. For $i<d$ this gives a new nonzero value there and a different one at each such index. This accounts for all $d$ values.

Put $y=x^f$, $W=P/(yU)$, so $W\in\mathbb Z[[x]]$ and $W(0)=1$. Set $G_a(z)=\prod_{\sigma}(1+\sigma(a)z)=\sum_i e_i z^i$ and
$$
 H=\frac{C}{U G_a(y W)},\qquad
 q_j^{\circ}=\sum_{i=0}^j e_{j-i}(-a)^i.
$$
Thus $B=H\sum_{j<d}q_j^{\circ}(yW)^j$. The $q_j^{\circ}$ are triangular in the $\beta$ basis with diagonal one. Since $e_1=1$, $q_1^{\circ}=b=\beta_1$. Therefore $H$ agrees with $H_0$ below $2f$ and $H_{d-1}/y^{d-1}=H W^{d-1}$. The first change of $W$ from one below $2f$ would cause the latter binary polynomial to differ from $H_0$ by a nonzero multiple of $d-1\ge2$ at that position. Consequently
$$
 W\equiv1\pmod{x^{2f}}.
$$

At degree $2f$ we have $[x^{2f}]P=U_f=0$. Also $[x^{2f}]P H_0=[x^f]UH_0=0$ and $[x^{2f}]U H_1=0$, the latter since $H_1$ agrees with $yH_0$ below $2f$ and $(H_1)_{2f}=(H_0)_f=0$. More explicitly, the contributions to $[x^{2f}]P H_0$ from positions $f$ through $2f-1$ come from $yU H_0$, and $UH_0$ has no term at $f$ by fullness. It follows that $\beta_2=1-ab$ and the one-light share on the $B$ side at $2f$ is exactly $\beta_2$.

## The final square

Here $\Lambda=-e_2$ and $\operatorname{Tr}(\beta_2)=d-2e_2$. By the trace transfer at the nonzero share just identified,
$$
 d-e_2=q_{2f}=d-1+J_{2f}.
$$
Thus $\eta=1-e_2\in\{0,1\}$. We have $q_2^{\circ}=\beta_2-\eta$. Comparison in the unit coordinate at $2f$ gives $[x^{2f}]H=\eta$. Since $H W^{d-1}$ is binary and $W\equiv1\bmod x^{2f}$, the same first-change argument yields $[x^{2f}]W=0$.

For precision, write $L_i=H_i/y^i$. By triangularity,
$$
 L_{d-1}=H W^{d-1},\quad
 L_{d-2}=H W^{d-2}(1+c yW),\quad
 L_{d-3}=H W^{d-3}(1+c' yW+c'' y^2 W^2)
$$
for rational constants. The coefficients at $f$ of the latter two vanish by disjointness since the next class begins at the corresponding index. As $[x^f]H=0$, we obtain $c=c'=0$. The coefficient at $2f$ of $L_{d-3}$ vanishes for the same reason, giving $c''=-\eta$. Undoing the shifts,
$$
 H_{d-1}(H_{d-3}+\eta H_{d-1})=H_{d-2}^2.
$$
These are three nonzero binary polynomials, using disjointness when $\eta=1$. Upon stripping initial monomials they coincide. Indeed at a first disagreement of binary digits the two outer digits would sum to twice the middle one, forcing equality. For $\eta=1$ equality of support sizes is impossible. For $\eta=0$ equality of the last two normalized indicators gives $W=1$ identically. Then $P=x^fU$ contradicts the upper endpoint of $A$. This proves the claim.

The proof is written mathematics pending independent review. Its trace step uses the general prefix argument, not the special cubic-field theorem for three probabilities per die.
