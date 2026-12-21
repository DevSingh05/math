# Exchange matchings of arbitrary size

These are proposed restrictions on a counterexample to Letac's conjecture. There is no bound on inertia or on the size of an individual exchange. In particular, the last result restricts any number of irreducible factors whose root actions are synchronized.

Let $C$ be binary monic with constant term one, $C=AB$ with $A,B$ monic and nonnegative. Put $U_i=[X^i]U$ and $U^*(X)=X^{\deg U}U(1/X)$. All weights are at most one and the endpoint weights are one. In particular
$$
 A_i B_i^*=B_i A_i^*=0\quad (i>0).
 \tag{1}
$$
Every Galois conjugate of either factor has the same zero positions as the original. An allocation of roots determines the monic factor. One may count with multiplicity throughout.

## 1. Independent exchanges

Suppose $m$ disjoint exchanges can be made independently, giving actual conjugate allocations for every subset of them. More precisely, in the original factors mark pairwise disjoint submultisets represented by constant-one polynomials $R_i\mid A,S_i\mid B$ of the same degree $d_i$, with $R_i\ne S_i$. For each subset of indices, replacing $R_i$ by $S_i$ on the first side and conversely on the second gives a conjugate row. We assume the root changes do not cancel within any exchanged pair.

The leading coefficients of $R_i,S_i$ are equal since the factors remain monic after an individual exchange. Write $f_i,g_i$ for the first differences at the low and high ends of the pair. Thus $f_i,g_i>0$ and $f_i+g_i\le d_i$. For any subset $I$, alternating over exchanges from $I$ on the first side gives
$$
 A\prod_{i\in I}\frac{R_i-S_i}{R_i}.
$$
Its order at zero is $\sum_{i\in I} f_i$. Hence $A$ has a positive coefficient at this index, since a zero would persist in every conjugate. The same holds for $B$ and, for the sums of $g_i$, for $A^*,B^*$. By (1), the two sets of subset sums intersect only at zero.

In particular take prefix sums $F_j,G_k$ of the two lists in arbitrary, possibly different orders, including the empty prefixes. All $(m+1)^2$ values $F_j-G_k$ are distinct. A repetition would give two nonempty contiguous sublists of the same sum by strict monotonicity. The values lie between $-\sum g_i$ and $\sum f_i$, hence
$$
 \boxed{m(m+2)\le\sum_{i=1}^m(f_i+g_i)\le\sum_{i=1}^m d_i.} \tag{2}
$$

For example, if $m$ pairs of packets of size at most $t$ can be exchanged independently, then $m\le t-2$ when $m>0$. If all pairs have the same first changes $f,g$, the stronger bound $m<\max(f,g)/\gcd(f,g)$ follows directly.

## 2. Even numbers of exchanges

Now assume only every even subset gives a conjugate allocation, but the equal leading coefficients hold separately for each pair. Take $m$ odd with $m\ge3$. Expand
$$
 \frac A{\prod_i R_i}\prod_{i=1}^m
 \left(\frac{R_i+S_i}2+\epsilon_i\frac{R_i-S_i}2\right)
$$
for $\epsilon_i=\pm1$, $\prod_i\epsilon_i=1$. Average after multiplying by $\prod_{i\in I}\epsilon_i$. A monomial in the signs has nonzero average only if its parity set is empty or full, as seen by toggling any pair of sign coordinates. Thus the result is the sum of the terms for $I$ and its complement in the original expansion. They have low orders $\sum_I f_i$ and $\sum_{I^c}f_i$, since the averages $(R_i+S_i)/2$ have constant term one. In particular every subset sum strictly less than half the total again forces a positive coefficient. This works also for $B$ and from both ends.

Order each list increasingly. The first $(m-1)/2$ prefix sums and zero are all strictly below half the respective total. Counting differences of these prefixes yields
$$
 \left(\frac{m+1}{2}\right)^2
 \le 1+\left\lfloor\frac{\sum f_i-1}2\right\rfloor
       +\left\lfloor\frac{\sum g_i-1}2\right\rfloor
 \le \frac12\sum d_i .
 \tag{3}
$$

## 3. Many factors sharing a permutation action

Suppose $C$ has $t$ distinct nonreciprocal monic irreducible factors of the same degree $d\ge5$, with roots labeled $\alpha_{\nu,i}$ for $1\le\nu\le t$, $1\le i\le d$. Assume every even permutation of the $d$ columns occurs simultaneously on these factors by a Galois automorphism fixing the remaining allocation. We do not require the remaining roots to be fixed pointwise. Label the columns of the allocation by vectors $b_i\in\{0,1\}^t$ indicating which corresponding roots belong to $A$.

**Proposition.** Either all $b_i$ are identical or some vector occurs at least $d-t+2$ times.

Recall the elementary [reversal observation](../cubic/Trace.md): every nonreciprocal irreducible factor occurs once, and their first reversal indices are distinct. Indeed reversing any rational divisor preserves binarity by the middle-coefficient and sum-of-coefficients identity. Two first changes at the same index would give at least three different values when reversing either, both, or neither. For degree $d$ these indices lie in $[1,\lfloor(d-1)/2\rfloor]$, giving
$$
 t\le\lfloor(d-1)/2\rfloor.
 \tag{4}
$$

First, individual abstract transpositions preserve the product of allocated roots, even if we only know that even permutations are realizable. For a pair $i,j$ write $r_{ij}$ for the ratio of those products after and before its transposition. For disjoint pairs $r_{ij}r_{kl}=1$. There are at least five labels, and the graph on pairs where disjoint pairs are adjacent is connected and contains an odd cycle (on five labels use $12,34,15,23,45$). Thus all $r_{ij}$ equal the same sign. For fixed $i,j$ this ratio is
$$
 r_{ij}=\frac{\prod_\nu\alpha_{\nu,j}^{b_{i,\nu}-b_{j,\nu}}}
              {\prod_\nu\alpha_{\nu,i}^{b_{i,\nu}-b_{j,\nu}}}.
$$
By double transitivity of the alternating group, the numerator and denominator columns can be replaced by any two distinct columns with the same sign on the right. Using three columns shows that sign is one. This proves equality of the individual packet leading coefficients in constant-one normalization.

Suppose all columns were different. This is impossible for $d=5$ by (4), so we can take $m\ge3$ to be the largest odd integer with $2m\le d$. Choose a uniformly random matching of $m$ disjoint column pairs. Each pair exchanges exactly its Hamming distance $d_i$ in roots per side. For a coordinate with $r$ ones, a random pair differs there with probability
$$
 \frac{2r(d-r)}{d(d-1)}\le\frac{d}{2(d-1)}.
$$
Hence some matching satisfies $\sum d_i\le mtd/(2(d-1))$. Equation (3) would imply $(m+1)^2\le mtd/(d-1)$, impossible since $t\le m+1$ and $m+1<d$.

There are therefore two identical columns. Every permutation of the allocation is now realized using an even permutation, by first interchanging these identical columns when necessary. Let $M$ be the largest multiplicity of a column vector. The maximum matching of unequal columns has size $m=\min(\lfloor d/2\rfloor,d-M)$. If $M>d/2$ pair every minority column with a majority one. Otherwise order the columns in consecutive blocks of equal vectors and pair the first $\lfloor d/2\rfloor$ positions with those a distance $\lfloor d/2\rfloor$ later. Equation (2) gives $m\le t-2$ when $m>0$. Thus $d-M\le t-2$ as claimed.

## 4. Real columns

Here is a separate bound, useful even without any permutation assumption. Put $\varphi=(1+\sqrt5)/2$. Every root $\alpha$ of $C$ satisfies
$$
 \varphi^{-1}<|\alpha|<\varphi .
$$
Indeed if $z$ is such a root with $r=|z|<1$, then
$$
 \frac{2+r}{1+r}\le\left|\frac{2-z}{1-z}\right|
 =\left|\sum_{j\ge1}(1-2C_j) z^j\right|\le\frac r{1-r}.
$$
The first inequality follows by minimizing over the argument at fixed radius. Equality throughout would require $z=-r$ and the signs to alternate forever, impossible since $C$ is finite. Apply the same argument to the reciprocal polynomial.

For any root $\alpha\ne-1$, denote by $\mathbb E$ averaging over its conjugates. Since it is a unit, $\mathbb E\log|\alpha|=0$. The chord bound for the convex exponential on $[-2\log\varphi,2\log\varphi]$ gives $\mathbb E|\alpha|^2<(\varphi^2+\varphi^{-2})/2=3/2$. By the norm bound $\mathbb E|1\pm\alpha|^2\ge1$, so
$$
 |\mathbb E\alpha|<3/4
$$
and similarly for $\alpha^{-1}$. Consequently a nonempty list of real roots of $C$ other than $-1$ whose product is $\pm1$ cannot have rational sum. All are negative, so the absolute value of that sum is at least the length by AM–GM, contradicting its Galois average. The same holds for the sum of their inverses.

In the setting of §3, suppose at some column all $\alpha_{\nu,i}$ are real. Then **the distinct allocation vectors form an antichain**. Indeed at least one linear coefficient $A_1,A_1^*$ is rational by positivity, binarity and (1): if $A_1$ is fractional, then $B_1=1-A_1$ and $A_1^*=0$. Suppose a pair of columns had comparable distinct vectors. Fix their nonempty set of differing coordinates $I$. As in the ratio argument of §3 the products $\prod_{\nu\in I}\alpha_{\nu,i}$ are the same for every column. The common product is $\pm1$, since the real column makes it real and its $d$-th power is a sign by the unit constants. For the linear coefficient that is rational, interchanging the two columns equates their sums of roots in $I$, or sums of inverses. This comparison is immediate after §3 since every permutation of the allocation is realized. By double transitivity these sums are constant across columns, so equal their rational average. The real column contradicts the preceding bound.
