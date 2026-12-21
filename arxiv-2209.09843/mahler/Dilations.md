# Arbitrary integer dilations of trinomials

**Proposed theorem.** Suppose a binary polynomial of constant term one has a presentation
$$
 C(x)=H(x)\prod_{\nu} T_\nu(x^{k_\nu}),\qquad
 T_\nu(x)=1+x^{u_\nu}+x^{v_\nu},\quad
 0<u_\nu<v_\nu,\quad \gcd(u_\nu,v_\nu)=1 .
$$
Here $k_\nu$ are **arbitrary positive integers**, and $H$ is an integer polynomial with only roots of unity as zeros. Remove the possible factor $1+x+x^2$ from each base trinomial. Ignore the constant remainders and let $d_\nu$ be the degrees of the remaining base factors $F_\nu$. Count repeated occurrences separately.

Suppose for each $d\ge5$ the number $t_d$ of occurrences of degree $d$ satisfies
$$
                              8t_d\le3d.
$$
Allow also at most one occurrence of degree below five in total. Then every monic nonnegative real factorization $C=AB$ is binary.

In particular there is no restriction on the dilation of each trinomial when the base degrees are distinct and at least five. This extends the [doubled](../Double.md) and [tripled](../Triple.md) cases. The trinomials describe the attainable sums in [Letac's problem](https://arxiv.org/pdf/2209.09843#page=2). Neither die is assumed to be a trinomial.

## 1. Two bounds on root movements

Write $\chi=\operatorname{arsinh}(1/4)$. We use [the signed-root bound](Mahler.md#1-a-bound-on-the-first-change). For monic polynomials let $M$ denote Mahler measure, and write $h(\alpha)$ for the mean of $\log^+|\sigma\alpha|$ over conjugates. For an automorphism carrying one allocation of roots to another, the sum of the heights of the changed roots counts both those leaving and those entering, with multiplicity. By [Mahler.md, §4](Mahler.md), if an automorphism changes the allocation, that sum is at least $\chi$. If every changed coefficient in the polynomial $A$ is changed by twice an algebraic integer, the same proof gives the stronger bound $\operatorname{arsinh}(1/2)$. Indeed the first difference of the quotient of the two constant-one polynomials is the first difference of their coefficients, after reflection if needed. Its norm has absolute value at least $2^D$ over a field of degree $D$.

We need the small strict inequality
$$
                         \log M(F_\nu)<2\chi. \tag{1}
$$
Here is an elementary proof. For $0<x\le9$,
$$
 \log x\le\log3+(x-3)/3-(x-3)^2/42 .
$$
Taylor's integral remainder gives the quadratic coefficient $\int_0^1 (1-s)(3+s(x-3))^{-2}\,ds$, smallest at nine, where it is $(2-\log3)/36>1/42$. For $x=|T_\nu|^2$ on the unit circle, the mean is three and the variance is at least six: the six ordered nonconstant differences of exponents have nonnegative integral counts, and Parseval squares those counts. Integrating and using Jensen's formula gives
$$
 M(F_\nu)^2=M(T_\nu)^2\le3e^{-1/7}<21/8< e^{4\chi}.
$$

By [Trinomials.md, §2](../Trinomials.md), each $F_\nu$ is nonreciprocal irreducible of degree at least three, with full symmetric Galois group. Modulo every prime it has at most one multiple root, and such a root is double. Each $F_\nu(x^{k_\nu})$ has no reciprocal irreducible divisor: inverse conjugates among its roots would give inverse conjugates among the base roots. Thus different occurrences have no common root by simplicity of nonreciprocal factors of binary polynomials. An individual root over a base root has height $\log M(F_\nu)/(d_\nu k_\nu)$ by raising it to the power $k_\nu$.

## 2. Permuting the base roots

Take a finite Galois splitting field containing all roots under consideration and the required roots of unity. Let $G$ be its group and $P$ the final stationary subgroup in the derived series. It is perfect. It fixes the roots of unity and every lifted root belonging to the small base of degree below five, if present, since adjoining radicals and roots of unity to a solvable splitting field gives a solvable extension here. On the base factors of degree at least five it projects onto a product of diagonal alternating groups, by [Alternating.md, §3](Alternating.md). In each diagonal group, called a block below, the base degree $d$ is common to all occurrences, and the actions can be aligned by relabeling.

Here is the alignment detail even at degree six. A diagonal identification of two alternating groups intertwines the conjugation actions induced by every element of $G$, because $P$ is normal. The centralizer of $A_d$ in $S_d$ is trivial by double transitivity. Thus the permutation in one factor determines the permutation in the other, giving an isomorphism of the full symmetric groups. Take an inertia element acting by a transposition on the first factor, available by [the trinomial calculation](../Trinomials.md). On the second it cannot be trivial and must again be a transposition. The isomorphism therefore preserves all transpositions, so is induced by relabeling, by the intersecting-star argument in [Trinomials.md, §1](../Trinomials.md). This applies to each factor in the block relative to the first.

Fix one block, with base roots $\alpha_{\nu,j}$, $1\le j\le d$. Choose one $k_\nu$-th root of each base root and label all other lifts by the exponents of a primitive $k_\nu$-th root of unity. Thus each column $j$ has one cyclic set of lifts for each occurrence $\nu$ in the block. An element of $P$ permutes the columns and acts by translations in the corresponding cyclic sets. Put
$$
 B_0=\sum_{\nu\ \mathrm{in\ the\ block}}\frac{\log M(F_\nu)}d <\frac{3\chi}4
$$
by (1) and the count hypothesis.

## 3. A translation on just two columns fixes the allocation

Consider a group element fixing all base roots and roots of unity and acting by translations confined to two columns of this block, with no movement outside the block. We claim it fixes $A$. Let $m$ be the period of the allocation under its powers. If $m=2$, each selected subpolynomial in one cyclic set is fixed by squaring the translation. In constant-one form a translation just substitutes a root-of-unity multiple of $x$. Each nonzero coefficient must therefore be multiplied by a sign under the translation. This makes the two products congruent modulo two in the ring of algebraic integers. The first paragraph now gives a lower bound $\operatorname{arsinh}(1/2)$ for the movement, whereas even the whole of both columns has total height
$$
                 2B_0<3\chi/2<\operatorname{arsinh}(1/2).
$$

If $m\ge3$, average over the $m-1$ powers strictly between zero and $m$. For any one position, the sequence of its zero or one marks over a period is periodic of period dividing $m$. Averaging over positions in a translation cycle and over all powers, the fraction changed is $2r(1-r)$, where $r$ is the fraction marked within the cycle. Omitting the identity multiplies this by $m/(m-1)$. It is at most $2/3$ for $m\ge4$, and also for $m=3$ since then $r\in\{0,1/3,2/3,1\}$. The heights are constant within each cyclic set. Thus some nontrivial power has changed height at most $4B_0/3<\chi$, again impossible. This proves the claim.

## 4. Passing to the period actually used

For an occurrence $\nu$ let $m_\nu$ be the least positive common period of the selected subsets of lifts in all its columns, so $m_\nu\mid k_\nu$. The selection is determined by residues modulo $m_\nu$. Passing to the $m_\nu$-th roots of the base roots amounts to raising the original lifts to $k_\nu/m_\nu$.

Let $P_0$ denote the kernel of the base actions in $P$. On one occurrence write an element of $P_0$ as a vector of translations $(t_j)$. Its commutator with a lift in $P$ of a three-cycle in the fixed block alone translates just those three columns, by differences of the $t_j$. Commute the result with a lift of a second three-cycle using just one of these columns and two outside them, possible since $d\ge5$. The new translation is supported on two columns with opposite shifts, one of them the chosen difference up to sign. These computations hold simultaneously on each occurrence of the block. Outside the block translations commute. By §3, also applied to conjugates moving these two columns to arbitrary positions, each difference preserves every selected subset on its occurrence. Thus the $t_j$ agree modulo $m_\nu$.

The same constancy holds for an element of $P$ fixing just the chosen block's base roots. Commuting with a lift supported on that block gives an element of $P_0$ translating at most three columns there. Its shifts must all vanish modulo $m_\nu$ by constancy. Vary the three-cycle. In particular on any one occurrence the action on ratios of chosen $m_\nu$-th roots factors through $A_d$.

## 5. Choosing compatible roots

We claim that for this occurrence we can choose roots $\beta_j^{m_\nu}=\alpha_{\nu,j}$ so that $P$ permutes the $\beta_j$ by the ordinary base permutation, without phase factors. It suffices to prove this for every prime power $l$ exactly dividing $m_\nu$. Combine the choices by Bézout, using that the integers $m_\nu/l$ have gcd one.

First suppose $l$ is prime to three. On a ratio of two chosen $l$-th roots the pointwise stabilizer of the two indices acts by a character to the $l$-th roots of unity. By §4 it factors through $A_{d-2}$. This character is trivial since that group is generated by three-cycles. Thus one choice of ratio transports unambiguously to ratios $r_{ij}$ for every ordered pair, with $r_{ij}^l=\alpha_{\nu,i}/\alpha_{\nu,j}$. By triple transitivity, $r_{ij}r_{jk}/r_{ik}$ has one common value on distinct triples, an $l$-th root of unity. Divide all $r_{ij}$ by that value to make them transitive, so $r_{ij}r_{jk}=r_{ik}$. This also implies $r_{ij}r_{ji}=1$. The resulting ratios come from a choice of roots, obtained by fixing one of them first. The common multiplier of these roots under any element of $P$ is now a character of the perfect group $P$ and is trivial.

For $l$ a power of three, use a transposition supplied by inertia at a prime other than three. Such a prime exists by the [tame ramification and Minkowski argument in Triple.md](../Triple.md). In brief, otherwise the base field of degree $d$ would have absolute discriminant at most three, because the only possible ramification is a single tame transposition at three. This contradicts Minkowski's discriminant bound. At the chosen prime, distinct $l$-th roots of a unit have distinct residues. An inertia lift of the transposition fixes the fibers over every fixed index pointwise, matches the two other fibers by residue, and fixes the $l$-th roots of unity. Its conjugates give all transpositions. Labeling along a spanning tree therefore realizes every base permutation without shifts on this occurrence by an element of $G$ fixing those roots of unity.

Compare any element of $P$ with such an element having the same base action on the occurrence. Their quotient fixes the base indices of the whole block and the $l$-th roots of unity. Commute the quotient with a lift in $P$ of a three-cycle on this block only. This commutator lies in $P_0$ by normality of $P$ and the base actions. On the occurrence its vector of shifts is a difference supported on the three positions, hence constant modulo $l$ by §4 and therefore zero. Thus the quotient translates all positions equally. On $P$ this common translation is a character, hence trivial. This establishes the claim also at three.

## 6. No period larger than one

Fix the chosen roots of §5 for a putative $m=m_\nu>1$. For any $\sigma\in G$ write
$$
                 \sigma\beta_j=\rho_j\beta_{\sigma j},\qquad \rho_j^m=1 .
$$
All $\rho_j$ are equal. In fact conjugating an element of $P$ by $\sigma$ still gives an element of $P$, which acts without shifts. Comparing the two actions on $\beta_j$ equates $\rho_j$ with $\rho_{h j}$ for every $h\in P$.

Write $c_i$ for the elementary symmetric coefficients of the $\beta_j$ for $1\le i\le d$. Thus $\sigma c_i=\rho_\sigma^i c_i$. The gcd of $m$ and all indices with $c_i\ne0$ is one. Otherwise, since $c_d$ is a unit, the root polynomial would be a polynomial in $x^r$ for a divisor $r>1$ of $m$, and taking $m$-th powers would give repeated base roots. Choose integers $n_i$ on the nonzero indices with $\sum i n_i\equiv1\bmod m$, and put $z=\prod c_i^{n_i}$. Then $\sigma z=\rho_\sigma z$, so $z^m$ and $c_i/z^i$ are rational.

If some rational prime had valuation on $z^m$ not divisible by $m$, set $r=m/\gcd(m,v_p(z^m))>1$. At any prime above $p$, with valuation normalized by $v(p)=1$, every $c_i\ne0$ has valuation congruent to $i v_p(z^m)/m$ modulo the integers. Unless $r\mid i$ the valuation must be positive by integrality. The reduced monic polynomial of the $\beta_j$ is therefore a polynomial in $x^r$, using again its unit constant term. Taking $m$-th powers of its roots with multiplicities gives only multiplicities divisible by $r$, even in residue characteristic dividing $r$. Indeed each factor $x^r-a$ over the algebraic closure contributes $r$ identical $m$-th powers. This contradicts the existence of a simple root of $F_\nu$ modulo $p$.

It follows that $z$ is a rational number times a root of unity $\zeta$. The polynomial with roots $\beta_j/\zeta$ is monic rational, hence integral, with unit constant term. Its roots have $m$-th powers equal to the base roots up to a common sign. It cannot be reciprocal, since the base roots have no inverse pairs. But its measure is $M(F_\nu)^{1/m}<e^\chi$ by (1). The signed-root bound in [Mahler.md, §1](Mahler.md) gives at least $e^\chi$ for any nonreciprocal monic integral unit polynomial, using its first coefficient differing from the constant-one normalized reversal. This is a contradiction. All $m_\nu$ are one.

## 7. Whole fibers

Thus on each occurrence each column is chosen in full or omitted. We show that the diagonal alternating group cannot change these choices. Suppose it does. Among all such changes let $f$ be the first changed index at the low end and $g$ the first at the high end. They are both positive, and $f\ne g$: a change in either factor first occurs at the same position in the other, so changes at equal distances from opposite ends, even for different automorphisms, would violate endpoint fullness. Reflect both factors if necessary so $f<g$, replacing the base roots by their inverses in the following argument if reflected.

Here are details allowing even permutations alone. Denote the profile of choices in column $i$ by $b_i=(b_{i,\nu})$. A profile $b$ at column $j$ gives the constant-one series
$$
 U_{b,j}=\prod_{\nu}(1-x^{k_\nu}/\alpha_{\nu,j})^{b_\nu},
 \qquad V_{b,j}=\prod_{\nu}(1-\alpha_{\nu,j} x^{k_\nu})^{b_\nu}
$$
at the low and high ends. For either series and a fixed degree, let $z_{ij}$ be that coefficient of its formal logarithm for profile $b_i$ at column $j$. If $\sum_i z_{i,\pi i}$ is independent of the even permutation $\pi$, then $z_{ij}-z_{i'j}$ is independent of $j$ for every $i,i'$. Indeed condition a uniform even permutation on $\pi i=j$. By double transitivity the conditional sum has mean
$$
 z_{ij}+\frac1{d-1}\sum_{h\ne i,\ l\ne j}z_{hl}.
$$
Equating this to the common sum makes $d z_{ij}$ equal to a row term plus a column term and a constant. Conversely such a matrix gives constant sums.

Apply this to the logarithms through degree $f-1$ at the low end and through $f$ at the high end. The sums are constant by the definitions of $f,g$, because other blocks and the small-degree roots are fixed by the chosen permutations. All relevant differences are therefore constant over columns and rational by averaging the base power sums. At degree $f$ on the low side at least one pair of profiles has a nonconstant difference.

For that pair put $s_\nu=b_{i,\nu}-b_{i',\nu}$. The column product $\prod_\nu\alpha_{\nu,j}^{s_\nu}$ is independent of $j$: as in [Packing.md, §3](Packing.md), products are unchanged by disjoint pairs of transpositions, the disjointness graph on pairs is connected and has an odd cycle, and double transitivity forces the individual ratios to be one. Here the product of the lifts in a fiber is the base root times the sign $(-1)^{k_\nu+1}$, which cancels in a transposition ratio. Thus the product is a root of unity by multiplying over all columns.

For a column $j$ take the signed list of all its lifted roots with signs $s_\nu$, omitting zero signs. Its two series in [Mahler.md, §1](Mahler.md) are the corresponding quotients of the $U$'s and $V$'s. They agree below $f$: if the common rational coefficients first differed at some earlier position, the product over all columns of the reversal ratios would first change by a nonzero multiple of $d$ there. But this product is a signed product of rational reversal ratios for the disjoint factors $F_\nu(x^{k_\nu})$ of $C$, and their irreducible first changes are distinct and have size one. Thus the first nonzero change would have size one. At $f$ some column has a nonzero discrepancy by nonconstancy on the low side. The first-change bound now requires height sum at least $\chi$ on that column. Its entire available height is $B_0<\chi$, impossible.

All large-degree occurrences are therefore allocated intact. Of the remaining split layers, cyclotomic ones have measure one and the single small occurrence has measure below $e^{2\chi}$ by (1). This contradicts [Mahler.md, §3](Mahler.md) if the factorization is unfair, proving the theorem.

The argument is written mathematics pending independent review. It imposes no bound on the dimension of the coefficient field of the hypothetical dice.

## Example and arithmetic checks

For instance
$$
 (1+x^5+x^{35})(1+x^{33}+x^{77})(1+x^{125}+x^{375})
$$
is binary of degree 487 with 27 terms. The first two factors have base degree seven, the last has base degree three, and the dilation factors are five, eleven and 125. The [standard-library checker](dilations.py) verifies the example, the numerical inequalities, the double commutator on five positions and the conditioning calculation for the smallest alternating group used. The proof above gives the general permutation argument.
