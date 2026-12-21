# The three small bases and all their dilations

Suppose all occurrences of base degree at least five are allocated intact, as in [Whole.md](Whole.md). We show that every remaining noncyclotomic occurrence is allocated intact too. There is no limit on the number of occurrences or on the dilations.

Up to replacing the variable by its reciprocal and normalizing the leading coefficient, the possible small bases are
$$
 F_1=1+X+X^3,\qquad
 F_2=(1+X+X^5)/(1+X+X^2)=1-X^2+X^3,\qquad
 F_3=1+X+X^4.
$$
This follows by checking the top exponents $3,4,5,6$ with the cyclotomic criterion of [Trinomials.md](../Trinomials.md). Their Galois groups are $S_3,S_3,S_4$ and their discriminants are $-31,-23,229$, respectively. We may use all three splitting fields even if some bases are absent. Write $L_i$ for these fields and $L$ for their compositum.

## 1. The small fields are independent

The Galois group of $L$ is the direct product of the three groups. Indeed the only quadratic quotient on each factor is the sign, and the three discriminant classes are independent. On adding each field the intersection with the previous compositum is Galois, and if nontrivial would have a quadratic subfield: every nontrivial quotient of $S_3$ or $S_4$ has a sign quotient. All quadratic subfields of the earlier product come from products of the earlier signs. This proves the assertion inductively.

Adjoin a cyclotomic field $Z$ containing the roots of unity needed for all lifts and the cyclotomic part of $C$, and set $E=LZ$. The group on $E$ contains the simultaneous action of $A_3\times A_3\times A_4$ fixing $Z$, because the commutator projects onto that product. Also $L$ contains no primitive odd-prime root of unity. For three the quadratic field would be $\mathbb Q(\sqrt{-3})$, excluded by the signs. For larger primes the cyclotomic group would require a cyclic quotient of order at least four, whereas the abelianization of the product has exponent two.

## 2. Ratios are never proper powers of prime order

Fix a base of degree $d=3$ or $4$, with roots $\alpha_j$ and splitting field $L_i$. Suppose for a prime $p$ a ratio $\alpha_j/\alpha_l$, $j\ne l$, were a $p$-th power in $E$. By the symmetric action this holds for all pairs. We first show all ratios are then $p$-th powers in $L_i$.

For odd $p$, enlarge $Z$ by the $p$-th roots of unity if needed. Since $E/L$ is abelian and $L$ does not contain $\mu_p$, a $p$-th root of an element of $L$ in $E$ must already have a choice in $L$. Indeed over $L(\mu_p)$, if the root were moved, an automorphism would multiply it by a nontrivial $p$-th root of unity. Commuting with an automorphism acting nontrivially on $\mu_p$ gives a contradiction. Thus a root lies in $L(\mu_p)$, and taking norms descends it to $L$ since $[L(\mu_p):L]$ is prime to $p$. The root in $L$ is unique and hence lies in $L_i$ by fixing the ratio.

For $p=2$ take the sign character of $\operatorname{Gal}(E/L_i)$ acting on the square root of each ratio. These characters are independent of the unordered pair: the copy of $A_d$ acting only on this base and fixing $Z$ is transitive on unordered pairs and commutes with every element of $\operatorname{Gal}(E/L_i)$. But the character for $\alpha_j/\alpha_l$ times that for $\alpha_l/\alpha_s$ equals the character for $\alpha_j/\alpha_s$. Thus this common character is trivial, proving descent also for two.

Here are explicit obstructions for $p=2,3$. Each listed prime $q$ splits the indicated polynomial into distinct linear factors modulo $q$. At least two roots in the list have different $(q-1)/p$ powers, so their ratio is not a $p$-th power modulo $q$. This contradicts the descent, since all roots and their ratios are units, and the splitting field embeds into $\mathbb Q_q$ by lifting the distinct roots.

| Base | $p$ | $q$ | Roots modulo $q$ |
|---|---:|---:|---|
| $F_1$ | 2 | 47 | 25, 34, 35 |
| $F_1$ | 3 | 67 | 13, 58, 63 |
| $F_2$ | 2 | 59 | 7, 9, 44 |
| $F_2$ | 3 | 211 | 87, 160, 176 |
| $F_3$ | 2 and 3 | 193 | 42, 45, 48, 58 |

For $p>3$ multiply the ratios with numerator $\alpha_j$ over all denominators. This makes $\pm\alpha_j^d$ a $p$-th power in $L_i$. Thus $\alpha_j$ is one too since $p$ is odd and coprime to $d$. Descend to $\mathbb Q(\alpha_j)$ by the norm again, using the relative degree $(d-1)!$. A $p$-th root there has degree $d$, since it generates a field containing $\alpha_j$. Its monic integral minimal polynomial has unit constant term and is nonreciprocal, since an inverse pair would give an inverse pair among the base roots. But its measure is $M(F_i)^{1/p}<e^\chi$ by [Dilations.md, §1](Dilations.md), contradicting the signed-root bound in [Mahler.md, §1](Mahler.md).

All of this applies equally to the reciprocal orientations since inverting a ratio preserves the property of being a $p$-th power.

## 3. Separating the lifts

Adjoin the remaining lifted roots to $E$ and let $K$ be the Galois group over $E$. We may work without the large-degree splitting fields now, because all those factors in $A$ and $B$ are rational. On the lifts over a base root $\alpha_j$ in an occurrence of dilation $k$, the action on a chosen lift $\beta_j$ is multiplication by a character $\tau_j:K\to\mu_k$. For $j\ne l$ the quotient $\tau_j/\tau_l$ has order exactly $k$: otherwise some prime $p\mid k$ would make $(\beta_j/\beta_l)^{k/p}$ fixed by $K$, contradicting §2. By transitivity each $\tau_j$ itself therefore has order $k$.

Use the first nonuniform frequency $f$ from [Period.md, §5](Period.md). It divides every contributing $k$, and the characters $\tau_j^f$ associated to the contributions have order $k/f>1$. If two are equal, their dilations coincide. At that dilation no base and its reversal can both occur, nor can an occurrence repeat, by the distinct reversal indices of binary divisors. In the same occurrence, distinct columns give distinct characters by the quotient order. For different small bases the actions of the alternating groups fixing $Z$ are independent and transitive. Lifting one of them to the new field and conjugating the character identity moves one index without the other, again impossible.

Consequently the two logarithm coefficients at $f$ both vary by independence of characters, exactly as in Period §5. All lifted fibers must therefore be wholly selected or wholly omitted.

## 4. The last permutations

If some occurrence has a nonconstant selection of its base indices, take the least dilation $k$ at which this happens. At this dilation in its base there is just one occurrence, and the alternating action on it can be taken to fix all other bases and the cyclotomic field. Lower dilations are already allocated intact. Higher ones contribute no nonconstant coefficient through $k$ from either end. The sums of selected roots and of selected inverse roots each vary under this alternating action. For a singleton or its complement this follows by transitivity and distinctness. For a pair out of four it follows by transitivity on pairs, since all pair sums cannot coincide. Thus the first changes at the two ends both occur at $k$ among these permutations, contradicting endpoint fullness as in [Dilations.md, §7](Dilations.md).

All noncyclotomic occurrences are therefore allocated intact. The remaining cyclotomic roots lie in an abelian field, so the coefficients are totally real, as explained in [Alternating.md, §4](Alternating.md). This proves fairness.

[small.py](small.py) checks the base classification, the discriminants and every entry of the table, using the Python standard library.
