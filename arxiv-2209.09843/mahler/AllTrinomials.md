# Every product of positive trinomials

**Proposed theorem.** Let $C\in\mathbb Z[X]$ have coefficients zero or one and constant coefficient one. Suppose every root of $C$ that is not a root of unity is a zero of a polynomial
$$
                          1+X^m+X^n,\qquad 0<m<n ,
$$
where the exponents may depend on the root. Then every monic factorization $C=AB$ with nonnegative real coefficients has binary factors.

In particular this proves [Letac's conjecture](https://arxiv.org/pdf/2209.09843#page=2) for a sum support that is a direct sum of arbitrarily many three-element sets, allowing also any cyclotomic factors consistent with binarity. There is no coprimality condition, no restriction on repeated degrees or on dilation factors, and no assumption that either unknown die is a trinomial. A separate result of [Baravelli](https://hexagonmath.org/pdf/2611.00674v3) treats the case in which one **unknown die** has three labels.

Here is the proof, with links to the individual arguments. It builds on the [Mahler measure criterion](Mahler.md) and [alternating-group reduction](Alternating.md).

## 1. The base polynomial and its lifts

Write $k=\gcd(m,n)$ and $T=1+X^{m/k}+X^{n/k}$. By [the primitive calculation](../Trinomials.md#2-primitive-trinomials-meet-the-criterion), removing the possible factor $1+X+X^2$ leaves either one or a nonreciprocal monic irreducible $F$ with symmetric Galois group. Each prime reduction has at most one double root and is otherwise simple. The noncyclotomic zeros of the original trinomial come from $F(X^k)$.

In fact $F(X^k)$ is irreducible. One can check this using just one base, without assuming this polynomial divides $C$. If $\deg F\ge5$, [Period.md, §3](Period.md#3-full-character-orders-on-individual-occurrences) shows that the subgroup fixing the base roots can act transitively by rotations on the $k$ lifts over any given root. The argument for that section uses only a single base, its transpositions and its measure bound. If $\deg F=3,4$, [Small.md, §§1–3](Small.md) gives the same conclusion. As the base action too is transitive, the lifted roots form one orbit. An inverse pair among them would give an inverse pair in $F$.

Consequently the hypothesis on individual roots gives a presentation of $C$ as a product of cyclotomic factors and powers-substituted base factors $F_\nu(X^{k_\nu})$. The latter are disjoint and simple by the binary reversal observation in [Mahler.md, §2](Mahler.md). Only these noncyclotomic factors need be present from their respective trinomials. The cyclotomic parts of those trinomials play no role in the argument.

## 2. The allocation of roots

Take a putative unfair pair $A,B$. All their coefficients are algebraic integers and both have constant term one. Each factor specifies an allocation of the roots of $C$. The endpoint observation is that whenever Galois automorphisms first change a coefficient at a given positive distance from the low end, no automorphism can first change a coefficient at the same distance from the high end. Such changes on one die force changes on its partner by convolution. The changed coefficients on the original dice are fractional and positive, which would overfill an endpoint total.

Use [Dilations.md, §2](Dilations.md#2-permuting-the-base-roots) for the group reduction. The last perfect term in the derived series acts on the large bases, those of degree at least five, by independent simultaneous alternating permutations on blocks of the same degree. It fixes every small-base lift because these lie in solvable extensions. Neither this reduction nor the initial measure bound of Dilations §1 uses any limit on the number of occurrences.

1. **Each large fiber is selected entirely or omitted.** [Period.md](Period.md) proves this for any number of occurrences. A partial selection would have a first nonzero Fourier coefficient at a frequency not divisible by its dilation. The corresponding rotations would change both ends at that frequency. The main issue is possible cancellation among rotations on different fibers. Sections 2–4 of that note exclude such cancellation using radical descent, a measure estimate and a calculation modulo two.
2. **Each large base is selected entirely or omitted.** [Whole.md](Whole.md) proves this even when many base actions are the same and all dilations are different. For small degrees one can separate the discriminant square classes. For large degrees one combines the first-change equations of the synchronized permutations with an estimate on the total height of a selection of roots. Grouping the denominators in the equations is necessary to make the estimate independent of the dilations.
3. **The same conclusions hold for small bases.** After removing the already fixed allocations from the group action, [Small.md](Small.md) uses the three small splitting fields and six finite power-residue tests to handle any number of dilations of degrees three and four.

Thus every noncyclotomic factor is allocated intact. The remaining roots are roots of unity, so the coefficients belong to an abelian extension and, being real, are totally real. The [totally real theorem](https://hexagonmath.org/pdf/2612.00827v1), also proved in [Alternating.md, §4](Alternating.md#4-the-remaining-factors), gives the contradiction.

## 3. Verification and scope

Run the scripts below from this directory with Python 3 and assertions enabled. They use only the standard library.

~~~sh
python3 constants.py
python3 alternating.py
python3 dilations.py
python3 period.py
python3 degree_check.py
python3 small.py
~~~

These check the constants, the interpolation estimate, group calculations in the smallest cases, the exceptional quartics, all 12,688 base-degree comparisons through 288 after identifying reciprocal pairs, and the six small-base residue tests. The period script also tests the symbolic signature identities on 630 normalized examples through base degree 64. The identities in all degrees are proved algebraically.

This is a proposed written proof pending independent review. The full conjecture for arbitrary sum supports is not concluded.
