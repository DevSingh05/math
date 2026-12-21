# Trace bounds for the two parts of an early sum

Consider the notation of [Trace.md](Trace.md). Assume in addition that the distinct positive weights on **each** die are rationally linearly independent. In particular this assumption holds in any hypothetical counterexample with at most three positive probabilities on each die, by [Three probability values in Letac's dice problem, Theorem 1](https://hexagonmath.org/pdf/2612.03877v1), denoted TP below.

Use $A=A_0+A_L, B=B_0+B_L$, where here the subscripts indicate the unit and lighter *parts* of the polynomial: $A_0$ is the indicator of its weight-one positions, and $A_L$ contains the lighter weights. Put
$$
 X=A_L B_0,\qquad Y=A_0 B_L.
$$
These are the parts of each total's weight coming from one lighter label and one unit. Let $T=\operatorname{Tr}(a)$, with $a=A_f$ as in [Trace.md](Trace.md), and $\Lambda=\operatorname{Tr}(a^2-a)/2$.

**Proposition.** Under the stated independence assumption,
$$
 1\le T\le d-1,\qquad 0\le\operatorname{Tr}(X_i),\operatorname{Tr}(Y_i)\le d\quad(i<2f).
$$
For $i<2f$, each nonzero share has strictly positive trace. For either share $W=X_{2f}$ or $Y_{2f}$ that is nonzero,
$$
 1\le \operatorname{Tr}(W)-\Lambda\le d.
$$
If both are nonzero their two adjusted traces sum to $d$, so both are at most $d-1$.

## Proof

Let $G$ be the maximal monic rational divisor of $B$, $H=B/G$. Because the weights of $B$ are rationally independent, $G$ divides each of its class indicators: divide them by $G$ separately, and the weighted sum of the remainders must vanish. Replacing $G$ by $G^*$ in each indicator leaves a binary polynomial by the reversal argument. The sum of these indicators is also binary by the same argument, so the transformed indicators remain disjoint. Each has the same degree and same first index as before since both $G$ and $G^*$ are monic with constant term one. Thus
$$
 \widetilde B=G^*H
$$
is a genuine die with the same weights and first and last positions of each weight. The pair $A,\widetilde B$ is admissible since $A\widetilde B$ is binary.

Apply the argument of [Trace.md](Trace.md) to $D=A\widetilde B^*=A G H^*$ and its extremal rational reversal $J=C=A G H$. In detail, $H^*$ and $H$ agree through degree $f-1$ and all active reversals in $\mathcal N(H^*/H)$ start at or after $f$. Hence $\widetilde B^*$ and $B$ agree below $f$. At $f$, $D_f=a$ and $J_f=1$, so $T-d$ is the coefficient of the norm ratio at $f$ and has absolute value less than $d$. Interchange the dice to obtain the strict upper bound for $T$ as well.

In particular an active rational flip starts at $f$. At any $i\le2f$ with $C_i=1$, the coefficient $q_i$ of [Trace.md](Trace.md) is strictly positive. Indeed it is $d$ or $d-m_P$ for a positive multiplicity $m_P<d$. We use this for $i=2f$, which receives $ab>0$.

Through degree $2f$, the product $A\widetilde B^*$ contains no terms with two light labels, since its two first light indices are $f$ and a strictly larger one. Its contribution from light labels of $A$ equals $X_i$, since the unit indicators of $\widetilde B^*$ and $B$ agree through $f$ (both have zero at $f$ by the first fractional coefficient and the full top total of $\widetilde B$ paired with $A_f$). If $X_i>0$, no pair with an $A$ unit can occur at this index. In fact the two representations in the reversed product would cross back to two distinct pairs in the original product $A\widetilde B$ of which one has two units. Thus $D_i=X_i$ whenever $X_i>0$. Apply the bound on $D$ and interchange the dice. Finally $X_{2f}+Y_{2f}=1-ab$ gives the adjusted sum of traces.

## Restrictions under TP, Theorem 1

Label the two further weights by $u,v$ as in TP, and let $p,q$ be their first positions. The monic cubic of $a$ is $x^3-Tx^2+Lx-N$, of negative discriminant and with $N>0$. We now have $T=1,2$ and $\Lambda=\binom T2-L$.

1. If at least one of $X_{2f},Y_{2f}$ vanishes, the other has adjusted trace $3+\Lambda$, so $-2\le\Lambda\le0$.
2. If $p\ne q$, or if at least one exceeds $2f$, a nonzero share at $2f$ uses only copies of $a$ or only copies of $b$ (unless the first alternative above applies). Its trace is positive, so $-1\le\Lambda$.
3. If $p=q<2f$, the row at $p$ has the two new weights and possibly copies of $a$ or copies of $b$, not both. At least one of $u,v$ by itself therefore forms a share, so has strictly positive trace. Its side's share at $2f$ thus vanishes or has strictly positive trace. Hence $\Lambda\ge-2$.

Therefore unless $p=q=2f$ we have $L\le2+\binom T2$. As the monic cubic has just one real root in $(0,1)$, it is positive at 1, so $1\le N\le L-T$. For $T=1$ this leaves only $L=2,N=1$ and for $T=2$ only $L=3,N=1$. Interchanging dice if needed, we may take
$$
 a^3-a^2+2a-1=0,\qquad b=1-a.
$$
The initial traces of $a,b$ are then $1,2$ and $\Lambda=-2$. In particular, if $p=2f<q$ or the reverse, the share belonging to the side with the late weight must vanish at $2f$. The case $p=q=2f$ still needs an additional argument.
