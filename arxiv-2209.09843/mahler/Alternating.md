# Arbitrarily many alternating or symmetric factors

**Proposed theorem.** Let $C$ be a monic binary polynomial with constant term one. Suppose every noncyclotomic rational irreducible factor of degree $d\ge5$ has Galois group containing $A_d$ in its natural root action. Then every monic nonnegative real factorization $C=AB$ is binary.

The result allows arbitrarily many factors of a given degree and arbitrary intersections of their splitting fields. The proof combines [Packing.md](Packing.md) and [Mahler.md](Mahler.md) with an estimate that depends only on the number of roots under consideration, regardless of the size of the ambient polynomial. A weaker symmetric-group criterion with at most two factors per degree is given in [Trinomials.md](../Trinomials.md).

## 1. A bound for an arbitrary sublist

Let $D$ be any list of $n>0$ roots of $C$ without exceeding their multiplicities. For $0<r<1$, Jensen's formula and the quadratic mean on the circle give
$$
 \sum_{|\alpha|<r}\log\frac r{|\alpha|}
 =\int_0^1 \log |C(r e^{2\pi i u})|\,du
 \le\tfrac12\log\sum_j C_j^2 r^{2j}
 <-\tfrac12\log(1-r^2)
$$
where the sum on the left uses every root of $C$. Apply this also to the reversal. For each selected root with $t=|\log|\alpha||$, the two left sides together include $\max(0,t+\log r)$. Therefore
$$
 \frac12\sum_{\alpha\in D}|\log|\alpha||
 <-\tfrac12\log(1-r^2)-\tfrac n2\log r.
$$
Take $r^2=n/(n+2)$ and average over the Galois group, which permutes sublists. With $h$ the height in Mahler §1,
$$
 \exp\left(2\sum_{\alpha\in D} h(\alpha)\right)
 <\frac{n+2}2\left(1+\frac2n\right)^{n/2}
 <\frac{e(n+2)}2. \tag{1}
$$
For a list consisting of full rational factors, the left side is the square of their product's Mahler measure.

## 2. Applying the estimate to synchronized actions

Suppose $t$ nonreciprocal irreducible factors of common degree $d\ge7$ admit simultaneous even permutations of their columns fixing all other roots, in the sense of Packing §3. By the distinct reversal indices of rational factors we have $2t\le d-1$. Apply (1) to their $n=td$ roots:
$$
 \prod_{\nu=1}^t M(P_\nu)^2<e\frac{d^2-d+4}4
 <(41/25)^d < e^{2d\chi},\qquad \chi=\log\frac{1+\sqrt{17}}4.
$$
For the middle inequality use $e<11/4$ at $d=7$ and induction, since
$$
 \frac{d^2+d+4}{d^2-d+4}=1+\frac{2d}{d^2-d+4}\le1+\frac2{d-1}<41/25.
$$
Thus the criterion of Mahler §5 applies and all these factors are allocated intact. At $d=6$ the numerical bound also holds since $n\le12$ and $7(7/6)^6<(41/25)^6$. We will instead handle degrees five and six together using small exchanges.

## 3. The permutation actions

Any noncyclotomic irreducible of degree at least five under the hypotheses is nonreciprocal. Indeed a reciprocal one would have its inverse pairing preserved by a doubly transitive group, which is impossible. Hence all noncyclotomic factors are simple by the rational reversal observation.

Take the eventual stationary subgroup $H$ of the derived series of the Galois group. Its image on each noncyclotomic factor of degree $d\ge5$ is $A_d$, since derived series commute with surjections and $A_d$ is nonabelian simple. It fixes all remaining roots since the other actions are solvable, including the abelian action on roots of unity.

A subdirect subgroup of a product of finite nonabelian simple groups is a product of diagonal copies, with possible automorphisms on the individual coordinates. For a quick proof add the coordinates one at a time. The kernel of projection to the old coordinates maps to a normal subgroup of the new simple group. If full, this gives an independent factor. Otherwise the extension is the graph of a surjection from the old product to that simple group. Exactly one old simple factor maps onto it, by normality and commutation, and its map is an isomorphism. This proves the assertion by induction. Here isomorphic alternating groups have the same degree by their orders.

For $d\ge7$ each automorphism of $A_d$ is induced by relabeling. We give the details to keep track of the degree-six exception. Among elements of order three, single three-cycles have strictly largest centralizers. A product of $a$ disjoint three-cycles has centralizer of order
$$
 3^a a!(d-3a)!/2
$$
in $A_d$. The symmetric-group centralizer contains an odd permutation, either on fixed points for $a=1$ or exchanging two blocks for $a\ge2$. For $a=2$ the claimed comparison uses $(d-3)(d-4)(d-5)>6$. For $a\ge3$ it follows from $(3a-3)!>3^{a-1}a!$ by induction.

Thus an automorphism permutes the supports of three-cycles. Distinct supports are disjoint exactly when the cycles commute. If they meet in one label the product is a five-cycle, whereas if they meet in two it cannot have order five. In particular the relation of meeting in two labels is preserved. Collections of triples pairwise meeting in two labels either all contain the same pair or are contained in a four-set. Indeed start with two triples sharing a pair. A third omitting a member of that pair must use both remaining labels, after which any further triple is contained in that same four-set. Thus the largest collections, of size $d-2>4$, recover the pairs of labels. Intersections of the collections detect which pairs share a label. The largest pairwise intersecting families of pairs are precisely the stars through one label, since a family without a common label is contained in a triangle. This recovers the labels and hence the original action on triples. After relabeling, an automorphism fixing all triples is the identity since conjugation by any permutation acts faithfully on the set of triples.

Consequently every diagonal copy with $d\ge7$ meets the hypothesis of §2 after relabeling. Its factors are allocated intact. For $d=5,6$ there are at most two nonreciprocal rational irreducibles of each degree. Generate each diagonal copy by three-cycles in its first coordinate. On each coordinate its images have order three and hence at most two disjoint cycles of length three. Each such cycle exchanges at most one root per side. Thus every generator exchanges at most four roots, impossible for an active move by [FiveExchange.md, §1](FiveExchange.md). In particular no assertion about automorphisms of $A_6$ is needed. Each coordinate is transitive, so these factors are allocated intact as well.

## 4. The remaining factors

We first show that no reciprocal noncyclotomic quartic irreducible can divide $C$. Write such a quartic as $X^4+aX^3+bX^2+aX+1$. The two roots $y$ of $y^2+ay+b-2=0$ are of the form $z+1/z$ for roots $z$ of the quartic. By the golden-ratio bounds of [Packing.md, §4](Packing.md), both satisfy
$$
 \frac{(\operatorname{Re} y)^2}{5}+(\operatorname{Im} y)^2<1 .
$$
Indeed for $r=|z|$ one has $r+1/r<\sqrt5$ and $|r-1/r|<1$.

If the two values of $y$ are real, neither exceeds two by absence of positive real roots. They cannot both lie in $[-2,2]$ by Kronecker's theorem, since the quartic would have all its roots on the unit circle. Thus $m=-y$ lies in $(2,\sqrt5)$ for one value, and $a\in\{1,2,3,4\}$ by the sum of the roots. But $b-2=m(a-m)$ lies strictly between $a\sqrt5-5$ and $2a-4$, an interval of length less than one ending at an integer.

Otherwise $0<b-2-a^2/4<1$ shows $a$ is odd and $(\operatorname{Im} y)^2=3/4$. The ellipse now gives $a=\pm1$, $b=3$. Choose a root $z$ of modulus below one and put $s=|z|^2$, $u=|\operatorname{Re}z|$. From the real and imaginary parts of $z+1/z$,
$$
 u=\frac{s}{2(1+s)},\qquad
 1=\frac{s(1+s+s^2)}{(1-s^2)^2}.
$$
The last right side increases on $(0,1)$ and exceeds one at $17/40$. Thus $s<0.425$, $u<0.15$, $|z|<0.66$. We have $8u^2<s$, so $\operatorname{Re}z^4=s^2-8su^2+8u^4>0$, while $\operatorname{Re}z^3=(4u^2-3s)\operatorname{Re}z$ has the opposite sign to $\operatorname{Re}z$ and magnitude below $0.192$. Together with $\operatorname{Re}z^2\ge-s$ this gives
$$
 \operatorname{Re}\sum_{j=0}^4 C_j z^j>1-0.425-0.192=0.383.
$$
The tail has absolute value below $0.66^5/(1-0.66)<0.37$, contradicting $C(z)=0$.

The full commutator subgroup fixes the roots of unity and preserves all allocations just established. Noncyclotomic factors below degree five can occur only at degrees three and four, since a monic rational divisor has constant coefficient one and a quadratic is then reciprocal. At each of these degrees at most one nonreciprocal factor occurs. Thus any remaining commutator move exchanges at most $1+2=3$ roots per side and is again impossible.

The coefficients of $A,B$ therefore lie in an abelian extension of the rationals. Since they are real, complex conjugation fixes every one of their conjugates by commutativity. This reduces to the [totally real theorem](https://hexagonmath.org/pdf/2612.00827v1). For completeness put $J=A^*B$. Every conjugate of $J$ has sum of squared coefficients $C(1)$ by $JJ^*=CC^*$. For each nonzero coefficient, the average square over the embeddings is at least one by the norm bound for a nonzero algebraic integer. Hence $J$ has at most $C(1)$ nonzero coefficients. The actual coefficients are nonnegative with sum and sum of squares both $C(1)$, so equality in Cauchy–Schwarz forces every nonzero coefficient to equal one. If the original factorization were unfair, orient its first fractional index $f$ before the first fractional index from the other end. Then $J_f=B_f\in(0,1)$ by Mahler §2, impossible.

[The exact arithmetic checks](alternating.py) cover the numerical inequalities, the five-label graph and the reciprocal quartic certificate. The argument is proposed for independent review.
