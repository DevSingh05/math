# One large alternating action on multiplicative lines, at every dilation

**Proposed theorem.** Let $F$ be a rotation-free nonreciprocal monic irreducible integer polynomial of constant coefficient one. Let $d$ be the number of multiplicative lines of its roots, meaning equivalence classes under
$$
                 \alpha\sim\beta\quad\Longleftrightarrow\quad
                 \alpha/\beta\text{ or }\alpha\beta\text{ is a root of unity}.
$$
Suppose the action on the lines contains $A_d$, $d\ge6$, and
$$
                5\log M(F)<d\chi,\qquad \chi=\operatorname{arsinh}(1/4).
$$
If $C=J F(X^k)$ is binary with $J$ monic integral having only roots of unity as zeros, then all monic nonnegative real factorizations $C=AB$ are binary, for **every** positive integer $k$.

Rotation-free means that the gcd of the positive exponents of $F$ is one. No condition is imposed on the number of roots in the same multiplicative line. In particular this proves the one-block conclusion of [LargeBlocks.md](LargeBlocks.md) for all dilations, including when there are several nontrivial torsion ratios inside a line. The measure inequality is automatic there for sufficiently large compressed degree.

## 1. Localized permutations

Take a finite splitting field containing all the roots and all phase roots of unity used below, enlarging it cyclotomically as necessary. Write $G$ for its Galois group. We may also use the absolute Galois group whenever discussing phases, by restriction. All actions in the argument factor through finite groups. The localization of [LargeBlocks.md, §3](LargeBlocks.md) gives a normal perfect subgroup $P$ fixing the allocation on the lifts, fixing the roots of unity, and acting as $A_d$ on the lines. For clarity, take the subgroup fixing the phases, whose projection contains $A_d$ because the cyclotomic action is abelian. In the preimage of any five-letter alternating subgroup its second derived subgroup acts trivially on roots above all outside lines, since fixing phases and one line gives a subgroup of rotations and inversions there. This second derived subgroup still maps onto the five-letter group by perfection. Its elements can move roots of total height at most $(5/d)\log M(F)<\chi$, hence fix the allocation by [Mahler.md, §4](Mahler.md). Generate by all these subgroups and take the last derived term to obtain $P$.

Use the action on the roots of $F$ itself in the next section. A permutation fixing one line and all phases cannot send a root $\alpha$ there to $\xi\alpha$ with $\xi\ne1$ a root of unity. Its powers would give the whole rotation orbit, and conjugating would give that same rotation subgroup on all roots, contrary to the rotation-free hypothesis. In particular the kernel $R$ fixing every line and all phases acts on each line as either the identity or a group of order two. A nontrivial action must invert a reference root up to a phase, and the product of two such actions is a rotation.

## 2. Normalizing the signs

Suppose $R$ acts nontrivially on a line. Choose a reference $\gamma$ differing from one root there by a phase so the nontrivial action sends $\gamma$ to $\gamma^{-1}$. This needs just a square root of a phase. One can include all such square roots in the initial field, or define $R$ from the start as the subgroup fixing all roots of unity and the lines in the absolute Galois group. If using the latter convention, the only actions needed from $P$ are in its finite image, and they admit lifts fixing all roots of unity since they come from a perfect group.

Write $c$ for complex conjugation and take $r=h c$ with $h$ inducing a permutation in $P$ that brings this line back to itself. Then $r$ acts on the phases by inversion. Normality of $R$ and uniqueness of the nontrivial action imply that $r$ commutes with it on this line, including on $\gamma$. Writing $r\gamma=\delta\gamma^{\pm1}$, this forces $\delta=\pm1$. The roots on the line are a union of pairs $\{\xi\gamma,\xi\gamma^{-1}\}$ by the action of $R$. Consequently on that line the root set equals its inverse set multiplied by $\delta$. Transporting by $P$ gives the same statement on every line. This is impossible: either $F$ is reciprocal, or its normalized reversal is obtained by $X\mapsto-X$, making the first reversal discrepancy even. The latter contradicts the unit first discrepancy, since $F(X^k)$ divides a binary polynomial.

Thus $R$ is trivial on the base roots. The action induced there by $P$ is exactly $A_d$. A point stabilizer on the lines is perfect and acts through a metabelian group on its own line, so fixes all roots there. We may therefore choose one reference root $\gamma_i$ on each line such that $P$ permutes these roots without phases or inversion.

For any $g\in G$ write
$$
                    g\gamma_i=\rho_{g,i}\gamma_{g i}^{\epsilon_{g,i}},
               \qquad \epsilon_{g,i}\in\{1,-1\}.
$$
By comparing $gh$ with $(ghg^{-1})g$ for $h\in P$, both parameters are independent of $i$. Write them $\rho_g,\epsilon_g$. In particular the sign is a character. Complex conjugation must have positive sign: if $c\gamma_i=\rho_c\gamma_{c i}^{-1}$, then $c^2$ gives $\rho_c^2=1$. For every root $\xi\gamma_i^\epsilon$ conjugation then sends it to $\rho_c(\xi\gamma_{c i}^\epsilon)^{-1}$. This again makes the base reciprocal or negative reciprocal.

Multiply all reference roots by one common phase so that $c\gamma_i=\gamma_{c i}$. This is possible by taking a square root of the original $\rho_c$. The new reference points need not themselves be roots. The commutator subgroup fixes the phases and acts by an even permutation on the lines, hence agrees on the base roots with elements from $P$, since $R$ acts trivially. It follows by comparing $cg$ and $gc$ on the normalized references that $\bar\rho_g=\rho_g$. Thus $\rho_g\in\{1,-1\}$ and it too defines a character.

## 3. First discrepancy and the phase orbit

The roots in each line now have the form
$$
               \xi\gamma_i^\epsilon,\qquad (\epsilon,\xi)\in B_0,
$$
with the same set of labels $B_0$ for every $i$. Under $g$ the labels transform by
$$
 (\epsilon,\xi)\longmapsto (\epsilon_g\epsilon,\rho_g\,g\xi).
$$
The action on the labels is transitive by irreducibility of $F$. For a label $b=(\epsilon,\xi)$, let $r_b$ be the number of the $k$ lifts selected in $A$ above a root of this label. This is independent of $i$ since $P$ preserves the allocation. Moreover $r_{(\epsilon,\xi)}=r_{(\epsilon,\bar\xi)}$ by complex conjugation.

By [OnePower.md](OnePower.md), $F(X^k)$ is irreducible. Suppose it splits between the two factors. All rational divisors of the two factors are then cyclotomic. Orient the factorization with first fractional index earlier from the low end. As in OnePower, if $m$ is the first reversal index of $F$ then $f=km$ is the first fractional index, and with $a=A_f$,
$$
 [X^f]\log(A/A^*)=a,\qquad [X^f]\log(C/C^*)=1.
$$
Reflecting replaces all base roots by their reciprocals, which preserves the action and the preceding normalizations. All cyclotomic portions on the two sides are real reciprocal and do not contribute.

Put $T=\sum_i(\gamma_i^m-\gamma_i^{-m})$ and $\beta_b=\epsilon\xi^m$. In the power-sum formula for the first logarithm coefficient, taking the $km$-th power of a lift gives the $m$-th power of its base root. Pairing $\xi$ and $\bar\xi$ as allowed by the equal counts gives
$$
               km a=T\sum_{b\in B_0}r_b\beta_b,\qquad
               km=k T\sum_{b\in B_0}\beta_b .
$$
In particular
$$
              a=\frac{\sum_b r_b\beta_b}{k\sum_b\beta_b},
              \qquad \sum_b\beta_b\ne0. \tag{1}
$$
The $\beta_b$ form a multiset invariant and transitive under the twisted action $\beta\mapsto\chi(g)g\beta$ with $\chi(g)=\epsilon_g\rho_g^m\in\{1,-1\}$. Each distinct value has the same multiplicity $h$.

## 4. A cyclotomic integral-basis observation

For any such transitive twisted orbit with nonzero sum, its distinct values form part of an integral basis of a cyclotomic field containing them.

Indeed no two distinct values are opposites: otherwise transitivity pairs off the whole orbit, contradicting the sum. Squaring is thus injective on the set of distinct values. Its image is exactly the complete set of primitive $N$-th roots of unity for some $N$, since the sign twist disappears. All values are in $\mu_{2N}$.

No odd prime $p$ satisfies $p^2\mid N$. If it did, choose $g$ acting on $\mu_{2N}$ by exponent $1+2N/p$, a unit modulo $2N$. Then $g^2$ acts with no sign twist and exponent $1+4N/p$ modulo $2N$. This gives orbits summing to zero since each value is multiplied successively by a fixed primitive $p$-th root of unity throughout its orbit. The same argument shows $8\nmid N$: if $8\mid N$, take exponent $1+N/2$. Its square is $1+N$ modulo $2N$, negating every value.

Therefore $N=2^j R$ with $j\le2$ and $R$ odd squarefree. For each odd prime dividing $R$ the primitive roots of that prime order form an integral basis by the usual power basis multiplied by a unit. For coprime conductors the products of the bases give an integral basis, since the powers of a primitive root generate the ring of integers and the degrees multiply. Hence the primitive $R$-th roots form an integral basis. Up to signs the distinct values in the given orbit are obtained by multiplying these roots respectively by
$$
          \{1\},\qquad \{i\},\qquad \{\zeta_8,\zeta_8^3\}
$$
for $j=0,1,2$. This follows from the bijection after squaring. Each displayed set is part of a power basis for the corresponding power-of-two field. Thus the distinct values themselves, with their actual signs, are part of an integral basis of $\mathbb Q(\mu_{2N})$.

## 5. No partial fibers

Write $r(\beta)=\sum_{b:\beta_b=\beta}r_b$. By (1), $a$ lies in this cyclotomic field and is an algebraic integer. Thus
$$
             \sum_\beta r(\beta)\beta
            =kh\,a\sum_\beta\beta\ \in\ kh\,\mathbb Z[\zeta_{2N}],
$$
where the sums now run over distinct values. By the integral-basis observation every $r(\beta)$ is divisible by $kh$. Since $0\le r(\beta)\le kh$, each is either zero or $kh$. Hence each individual $r_b$ is either zero or $k$.

All fibers are therefore wholly selected or omitted. The commutator subgroup fixes all labels since it fixes roots of unity and both sign characters. It preserves the counts and thus the allocation; it also fixes the cyclotomic roots. The coefficient field lies in an abelian extension, so the totally real criterion gives fairness. This contradicts the assumed split of the irreducible factor. If the factor was allocated intact, the same criterion applied directly gives the result.
