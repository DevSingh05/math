# A second trace band in the cubic case

This extends [Shares.md](Shares.md), in the notation of [Three probability values in Letac's dice problem (TP)](https://hexagonmath.org/pdf/2612.03877v1). Assume both dice have exactly three independent weights in a common cubic field with one real embedding. Continue to orient so that the first lighter label $f$ from the left is earlier than the first lighter label $f'$ from the right. Write $a,b=1-a$ for the first two weights and $u,v$ for the additional weights, with first indices $p,q$. Suppose
$$
 p,q\ge2f,\qquad u+v\notin\mathbb Q+\mathbb Q a.
$$
In particular, the conditions hold when $p=q=2f$ since $u+v=1-ab-Ea-Gb$ for integers $E,G$. The reverse orientation must also start with $a,b$. Neither $u$ nor $v$ can appear there before $2f'$, by comparing coordinates outside $\mathbb Q+\mathbb Q a$ at the first such total.

For a sum at $n<3f$, write the contributions as in TP:
$$
 D_n^{\rm unit}+X_n+Y_n+k_n ab=C_n,\qquad
 X_n=i_n a+r_n u,\quad Y_n=j_n b+y_n v.
$$
Here $D^{\rm unit}$ counts unit pairs and $k$ counts the $ab$ pairs. In this band no other products of two lighter weights can occur.

**Proposition.** If both $X_n$ and $Y_n$ are nonzero, then
$$
 1\le \operatorname{Tr}X_n-\Lambda k_n\le 2,
 \qquad 1\le \operatorname{Tr}Y_n-\Lambda k_n\le 2. \tag{1}
$$
As above $\Lambda=\tfrac12\operatorname{Tr}(a^2-a)$.

## Four orientations

Take out the maximal monic rational divisors $G_A,G_B$ and set
$$
 A'=G_A(A/G_A)^*,\qquad B'=G_B(B/G_B)^*.
$$
Thus $C'=A'B'$ is binary. Indeed the rational factor flips of [Shares.md](Shares.md) followed by reversal of the product give precisely this polynomial. The indicators of $A'$ and $B'$ are disjoint and binary, with weights and first positions as viewed from the opposite ends of $A,B$. In particular $A'_f=B'_f=0$: a positive coefficient would overfill the corresponding endpoint together with the other die's weight at $f$ in the admissible pair before final reversal. For the two crossed products
$$
 D=A B',\qquad E=A' B,
$$
the no-mixing rule applies. If a coefficient receives a contribution from a lighter label of the first die paired with a unit of the second, it cannot receive a contribution with a first-die unit, and conversely. This follows by crossing back to the admissible pair $A,G_B^*(B/G_B)$ for $D$ and $G_A^*(A/G_A),B$ for $E$.

Each nonreciprocal rational irreducible factor of $C$ outside $G_A G_B$ occurs in $\mathcal N(B/G_B)$ to multiplicity either 1 or 2. Here $\mathcal N$ is the coefficient-field norm. The multiplicities in $\mathcal N(A/G_A)$ are complementary. Let $R_j$ be the product of the rational reversal ratios for those of multiplicity $j$ on the $B$ side. Using [Trace.md](Trace.md) gives
$$
 \mathcal N(D/C)=R_1 R_2^2,\quad C'=C R_1 R_2,\quad J_1=C R_1,\quad J_2=C R_2
$$
with $J_1,J_2$ binary and $R_1,R_2$ both equal to 1 below degree $f$. Also $A$ and $A'$ agree below $f$ and so do $B$ and $B'$. We have
$$
 \operatorname{Tr}D=J_1+2J_2\pmod{x^{2f}},
 \qquad J_1+J_2=C+C'\pmod{x^{2f}}. \tag{2}
$$
At $f$, $C_f=1$, $C'_f=0$ by the mixed equality and $D_f=a$, $E_f=b$. Either $R_1$ or $R_2$ first changes at $f$, according as $\operatorname{Tr}b$ is 1 or 2. Indeed $\operatorname{Tr}(D_f-C_f)=-\operatorname{Tr}b$.

## Agreement of unit indicators

Write $F,J$ for the unit indicators of $A,B$, with primes for their counterparts. We show $F'=F$ and $J'=J$ below $2f$. At a nonunit row of $C$ below $2f$ the contributions are exactly one $a$ and one $b$ by irrationality, and likewise for $C'$. These contributions transfer separately to $D,E$ because the unit index in such pairs is below $f$ and the unit indicators agree there. By no-mixing, if either $C$ or $C'$ has a nonunit row at $n<2f$, the other has no nonunit row there, and $D,E$ have no unit pair. Neither can the other have a unit pair there. Any unit pair below $2f$ has at least one label less than $f$, and would transfer into $D$ or $E$.

If neither $C$ nor $C'$ has a nonunit row at $n<2f$, neither crossed product can have such a row, by the same transfer back. Then $D_n,E_n$ are each zero or one; any two unit-pair representations in a crossed product are impossible by the no-mixing rule or by crossing. Equation (2) gives $(J_1)_n=(J_2)_n=D_n=C_n=C'_n$. Interchanging $D,E$ also gives $E_n=C_n$. Thus
$$
 FJ=F'J=FJ'=F'J'\pmod{x^{2f}},
$$
which implies the individual indicator congruences by division.

## Norm comparison through the next band

Write $P,Q$ for the $a,b$ indicators and put $W=PJ$, $W'=P'J'$. Below $2f$, $W=FQ$ and $W'=F'Q'$. By the preceding paragraph
$$
 D-C=b(W'-W)\pmod{x^{2f}} .
$$
Let $T_b=\operatorname{Tr} b\in\{1,2\}$. From (2) and the binary values at each early row, $J_{T_b}-C=W'-W$ and $J_{3-T_b}=C$ modulo $x^{2f}$. More explicitly at a nonunit row of $C$ the $T_b$ flip changes the one to zero, since $\operatorname{Tr}D_n=3-T_b$. At a nonunit row of $C'$ it makes the opposite change, and elsewhere neither flip changes a coefficient. Consequently $(R_1-1)(R_2-1)$ vanishes below $3f$, and $J_1+J_2=C+C'$ still holds through that range.

Expand $C\mathcal N(D/C)=C R_1 R_2^2$ through degree strictly below $3f$. On the left the quadratic term is $e_2(b)(W'-W)^2/C$. On the right the term quadratic in reversal changes is $\binom{T_b}2(W'-W)^2/C$. Hence
$$
 \operatorname{Tr}D=J_1+2J_2 + \Lambda\,(W'-W)^2/C\pmod{x^{3f}}. \tag{3}
$$
Here the trace acts coefficientwise. Replacing the denominator by $FJ$ and using the congruences for $W,W'$ gives
$$
 (W'-W)^2/C=PQ+P'Q'-2P Q'\pmod{x^{3f}}.
$$

Finally take a row at $n<3f$ with $X_n,Y_n>0$. Agreement of the unit indicators below $2f$ transfers $X_n$ into $D$ and $Y_n$ into $E$ without change. A unit pair of $C'$ would have one label below $2f$, hence transfer to $D$ or $E$, impossible. No one-light contribution of $C'$ is possible by no-mixing. The only remaining possibility there would be a positive integral multiple of $ab$ alone equalling one, impossible for irrational $ab$. Thus $C'_n=0=(P'Q')_n$ and exactly one $J_i$ has a one. Now $D_n=X_n+ab(P Q')_n$. Substituting this into (3) cancels the mixed term by $\operatorname{Tr}(ab)=-2\Lambda$, proving (1).
