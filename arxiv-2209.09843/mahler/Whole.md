# Whole fibers with no count restriction

This is the second step of the arbitrary-dilation argument. Use the notation of [Dilations.md, §§1–2](Dilations.md), **without either count restriction**. Suppose the selected roots above each base root of degree at least five form its entire fiber or the empty set. Then each such occurrence $F_\nu(X^{k_\nu})$ is allocated intact to one side.

The base degrees may coincide. The proof uses [the sublist estimate](Alternating.md#1-a-bound-for-an-arbitrary-sublist) from Jensen's formula, including for a polynomial obtained by retaining one residue class of the binary product. We give all constants so that the finite check is reproducible.

## 1. Visibility at the first changed index

Fix one diagonal block of degree $d\ge5$ as in [Dilations.md, §2](Dilations.md), and put $D=\lfloor(d-1)/2\rfloor$. The perfect subgroup realizes all simultaneous even permutations on this block, fixing the allocations on the others. Suppose at least one such permutation changes the allocation. As in [Dilations.md, §7](Dilations.md), orient the two ends so the minimum low index $f$ of change under these permutations is strictly below the minimum high index. If reflected, take the reciprocals of the base roots. Write $\alpha_{\nu,j}$ for the aligned base roots in column $j$ and $b_{i,\nu}\in\{0,1\}$ for the selection of a whole fiber.

Here are the particular consequences of the conditional averaging argument in that section. For some pair of profiles $i,i'$, put $s_\nu=b_{i,\nu}-b_{i',\nu}$ and omit zeros. The two series
$$
 U_j=\prod_\nu(1-X^{k_\nu}/\alpha_{\nu,j})^{s_\nu},\qquad
 V_j=\prod_\nu(1-\alpha_{\nu,j} X^{k_\nu})^{s_\nu}
$$
agree through degree $f-1$, with rational coefficients there. $[X^f]V_j$ is rational independent of the column and $[X^f]U_j$ varies with the column. Indeed the logarithm differences are constant in the column up to the indicated orders by double transitivity, and are rational by averaging. A first disagreement of the two common initial parts would give a change by a nonzero multiple of $d$ in the product over the columns of $V_j/U_j$, impossible by distinct first reversal indices of binary divisors. In particular
$$
 \delta_j=[X^f](U_j-V_j)
   =\sum_{k_\nu\mid f} \frac{s_\nu}{r_\nu}
           (\alpha_{\nu,j}^{r_\nu}-\alpha_{\nu,j}^{-r_\nu}),
 \qquad r_\nu=f/k_\nu \tag{1}
$$
is a nonzero algebraic integer for at least one column. Here the difference of logarithms gives the same coefficient by the initial agreement. The sum in (1) using just the positive powers is rational.

For each contributing occurrence let $m_\nu=\min(u_\nu,v_\nu-u_\nu)$. This is the first reversal index of the base trinomial and hence of $F_\nu$, since the removed cyclotomic factor is reciprocal. Thus $m_\nu\le D$. The rational reversal ratios in the product over columns have distinct starting indices $k_\nu m_\nu$: the occurrences are products of disjoint nonreciprocal irreducibles of $C$, whose starts are distinct by [Mahler.md, §2](Mahler.md). As this product has no change below $f$, every retained occurrence, including one with $k_\nu\nmid f$, satisfies $k_\nu m_\nu\ge f$. In particular
$$
 r_\nu\le m_\nu\le D\quad (k_\nu\mid f),
$$
and there are at most $D$ occurrences with any fixed $k_\nu$.

## 2. Base degrees through 288

The aligned base factors of a block have the same discriminant square class, since the Galois action on their roots has the same sign character. The following elementary finite fact suffices. In each degree $5\le d\le288$, distinct primitive positive trinomials giving base degree $d$ have distinct discriminant square classes of the noncyclotomic part, after identifying a trinomial with its reversal.

For clarity, enumerate top exponents $v=d,d+2$ and $0<u<v/2$ coprime to $v$. Keep the second choice precisely when the three exponents occupy all residue classes modulo three, so $1+X+X^2$ is removed. Use
$$
 \operatorname{disc}(1+X^u+X^v)=
 (-1)^{v(v-1)/2}\big(v^v-(-1)^v u^u(v-u)^{v-u}\big).
$$
Indeed the derivative product over roots $z$ equals $\prod_z (v+(v-u)z^u)$, and the $z^u$ are the distinct roots of $Y^v-(-1)^u(1+Y)^u$. Removing the cyclotomic factor changes the square class by a factor $-3$, by the product discriminant formula. [degree_check.py](degree_check.py) makes exactly these tests using integer square roots of the pairwise products. The 12,688 base choices give 12,688 different classes when keyed by degree and square class.

Thus for each fixed dilation there is at most one retained occurrence in the block: a pair giving the same base up to reversal would have equal first reversal index. Take the least retained dilation $k$. Then $k\le f$ since (1) is nonconstant. At degree $k$ the series $V_j$ would have as coefficient just a single signed base root, impossible by rationality.

## 3. Large prime denominators do not contribute

Now $D\ge144$. For any fixed dilation $k$, the product of the corresponding base factors divides a binary polynomial. In fact decompose $C$ into residue classes modulo $k$ and retain the multiples of $k$, dividing their exponents by $k$. If $C$ is divisible by $P(X^k)$, this subsequence is divisible by $P(X)$ since multiplication by $P(X^k)$ preserves residue classes. The subsequence has constant coefficient one.

If there are $t$ retained occurrences at $k$, the sublist estimate and [Mahler.md, §1](Mahler.md) give
$$
 2t\chi\le 2\sum_{k_\nu=k}\log M(F_\nu)
 <\log\!\left(\frac{e(dt+2)}2\right)
 <\log(5 D^2)< D/10 .
$$
Here $e$ denotes Euler's number, $\chi=\operatorname{arsinh}(1/4)>1/5$, $d\le2D+2$ and $t\le D$. In particular $t<D/4$.

Suppose $r=f/k$ is a prime in $(D/2,D]$. No smaller retained dilation divides $k$, since it would be at most $k/2$ and violate $k_\nu m_\nu\ge f$. Thus the coefficients at $k$ in both formal logarithms in §1 involve only this group of occurrences. The sums
$$
 \sum_{k_\nu=k}s_\nu\alpha_{\nu,j}^{\pm1}
$$
are rational integers independent of $j$, and in fact zero. Each base trace or inverse trace has absolute value at most one, by the two end coefficients of the trinomial and the possible division by $1+X+X^2$. The sums therefore have absolute value at most $t/d<1$ by averaging.

In the ring of algebraic integers modulo $r$, raise these equalities to the $r$th power. Both $\sum_{k_\nu=k}s_\nu\alpha_{\nu,j}^{\pm r}$ are divisible by $r$. Write $\varphi=(1+\sqrt5)/2$. For a base root $\alpha$ and $1\le r\le m_\nu$ we have
$$
                        |\alpha|^{\pm r}\le\varphi . \tag{2}
$$
For a root inside the unit disk use $1\le|\alpha|^r+|\alpha|^{2r}$ and for one outside use the reversed trinomial. Hence every conjugate of each sum has absolute value at most $\varphi t<r$. Division by $r$ and the integer norm show both sums vanish. Such groups contribute zero to (1), including to its positive-power part separately. We discard them **only in (1)**, without asserting that they vanish at other orders.

## 4. Compressing the remaining denominators

Let $L$ be the least common multiple of the remaining denominators $r_\nu$ in (1), of which there must be at least one. No prime above $D/2$ can divide $L$. It would have to occur as a denominator on its own, and these have just been discarded. Thus
$$
 L\le4^{D/2+\sqrt D}.
$$
Indeed $\operatorname{lcm}(1,\dots,n)\le4^n$. For $n=2m$ the ratio to the lcm through $m$ divides $\binom{2m}m$, and for $n=2m+1$ the ratio to the lcm through $m+1$ divides $\binom{2m+1}m\le4^m$, by the valuations of the prime powers in the omitted range. This proves the claim by induction. Beyond the lcm through $\lfloor D/2\rfloor$, each prime can add at most one additional power. Those adding it are at most $\sqrt D$, since the additional power must be at least the second. Their squarefree product thus divides the lcm through $\lfloor\sqrt D\rfloor$.

Since $L\mid f$, retain multiples of $f/L$ in $C$ and divide the exponents by $f/L$. The resulting binary polynomial is divisible by
$$
              \prod_{\nu} F_\nu(X^{L/r_\nu})
$$
over the remaining occurrences, of total degree $n\le d D^2 L$. Mahler measure is unchanged by a positive integer dilation. The sublist estimate now gives
$$
 2\sum_\nu\log M(F_\nu)<\log\!\left(\frac{e(n+2)}2\right)
 < \log(5 D^3)+ (D/2+\sqrt D)\log 4 < d\log\varphi. \tag{3}
$$
For the last inequality use $\log(5D^3)<D/8$, $\sqrt D\le D/12$, $\log4<1.4$ and $\log\varphi>0.48$. Both logarithmic bounds involving $D$ hold at 144 and persist by differentiation. The [checker](degree_check.py) includes rational verifications of the constants.

Finally take a column with $\delta_j\ne0$. At each embedding replace the sum of positive powers in (1) by its complex conjugate, which does not change it since the sum is rational. Each resulting difference has magnitude
$$
 \left|\bar\alpha^{\,r}-\alpha^{-r}\right|
   =2\sinh(r|\log|\alpha||)
   \le r|\log|\alpha||/\log\varphi ,
$$
using (2), convexity of $\sinh$ and $2\sinh(\log\varphi)=1$. Averaging over embeddings and applying (3) yields
$$
 1\le\mathbb E|\sigma\delta_j|
 \le\frac{2\sum_\nu\log M(F_\nu)}{d\log\varphi}<1,
$$
where the first inequality uses the nonzero integer norm. This contradiction finishes the proof for whole fibers.
