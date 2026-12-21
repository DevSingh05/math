# A single base at any dilation

Suppose $F$ is a monic irreducible integer polynomial with constant coefficient one, nonreciprocal, and $C$ is monic binary with constant coefficient one and divisible by $F(X^k)$ for a positive integer $k$. Write $m$ for the first positive index where $F$ and its reversal $F^*$ differ.

**Irreducibility lemma.** $F(X^k)$ is irreducible over the rationals.

**Proof.** No two of its roots can be inverses since the same would then hold in $F$. Hence every nonconstant rational divisor is nonreciprocal. By [the binary reversal observation](Mahler.md#2-removing-rational-divisors), the first indices of the reversal changes of its irreducible factors are distinct, with changes of size one. Thus none can be earlier than $km$, and the change of $F(X^k)$ at $km$ also has size one.

Suppose $R$ were a proper nonconstant monic rational divisor. It selects the same number $0<r<k$ of lifts over each root of $F$ by Galois transitivity. Consequently
$$
 [X^{km}]\log\frac{R}{R^*}
 =\frac r k [X^m]\log\frac{F}{F^*}=\pm\frac r k .
$$
Indeed the $km$-th power of every lift is the $m$-th power of its base root, and logarithm coefficients are the corresponding signed power sums divided by the index. But the left side is the integer coefficient at $km$ of $R/R^*$, since earlier coefficients beyond the constant vanish. This is impossible. $\square$

**Proposed theorem.** Suppose in addition $C=J F(X^k)$ where all roots of $J$ are roots of unity. For the $d$ roots $\alpha_j$ of $F$ assume
$$
 \prod_j\alpha_j^{n_j}\text{ a root of unity},\quad
 n_j\in\mathbb Z\qquad\Longrightarrow\qquad n_1=\dots=n_d.
$$
Then every monic nonnegative real factorization $C=AB$ is binary.

This relation hypothesis holds, for example, when the augmentation subspace of the rational permutation representation on the base roots is irreducible. The map to the multiplicative group modulo torsion tensored with $\mathbb Q$ kills constants, and is nonzero since no root is a root of unity, so it is injective on the augmentation space. This includes doubly transitive actions and transitive actions of prime degree. For double transitivity the only matrices commuting with the group are constant on and off the diagonal, so the orthogonal projection onto an invariant subspace of the augmentation space is either zero or the identity there. For prime degree the group contains a cycle of that prime length, whose action on the augmentation space has irreducible cyclotomic minimal polynomial.

**Proof.** If one side receives the entire factor $F(X^k)$, all the coefficients lie in an abelian extension and are real, hence totally real. The [totally real theorem](Alternating.md#4-the-remaining-factors) applies.

Suppose instead the factor is split, and some weight is fractional. By the lemma the only rational divisors of either factor are cyclotomic, hence reciprocal. Orient the factorization with first fractional index $f$ earlier than the first one from the other end. By the normalization of [Mahler.md, §2](Mahler.md), $A,A^*$ agree below $f$ and so do $B,B^*$. At $f$ the original low coefficients are $a,b\in(0,1)$ with $a+b=1$, and the high ones are zero. Hence $C/C^*$ first changes at $f$. Since $J$ is reciprocal this gives $f=km$.

The portion of $A$ with roots of unity is real and reciprocal. In its remaining portion write $r_j$ for the number of lifts selected over $\alpha_j$. The constant and leading coefficients of $A$ equal one, so raising the product of its roots to the $k$-th power gives the relation in the hypothesis with exponents $r_j$. Thus all $r_j=r$ are equal. The same logarithmic calculation as above gives
$$
 a=[X^{km}]\log(A/A^*)=\pm r/k,
$$
impossible for a fractional algebraic integer. $\square$
