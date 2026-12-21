# A mixed criterion on the polynomial of attainable sums

**Proposed theorem.** Let $C$ be a monic binary polynomial of constant coefficient one. For **each** noncyclotomic irreducible factor of degree $d\ge5$, suppose at least one of the following holds.

* Its Galois group on the roots contains $A_d$.
* One of its roots is a root of a trinomial $1+X^m+X^n$ with $0<m<n$.

Then every monic factorization $C=AB$ with nonnegative real coefficients has binary factors. There is no additional condition in degrees below five.

This combines [the alternating-group theorem](Alternating.md) and [the trinomial theorem](AllTrinomials.md) in the same polynomial. The main additional work concerns interactions of the two types of factors in a common splitting field. We include an [exact checker](mixed.py) for the numerical estimates and the small-factor classification. The proof is proposed for review.

## 1. A signed-root estimate without a product constraint

In [Mahler.md, §1](Mahler.md) drop the assumption that the signed product of the roots is a root of unity. Under the other hypotheses, a nonzero initial discrepancy still implies
$$
                    2\sum h(\alpha_i)\ \ge\ \log\varphi,\qquad
                    \varphi=(1+\sqrt5)/2. \tag{1}
$$
Indeed, at one embedding, the quotient used there has the form $(u/u(0))/(v/v(0))$ for products of Blaschke factors with $u(0)=e^{-L_1}$, $v(0)=e^{-L_2}$, where $L_1+L_2=\sum_i|\log|w_i||$. As before $w_i$ are the complex values of the selected roots. The constant multiplier need no longer have modulus one. For any analytic function $u$ bounded by one on the disk, its coefficient at $f>0$ has absolute value at most $1-|u(0)|^2$. Average $u$ over multiplication of the argument by the $f$-th roots of unity, view the average as a function of $z^f$ and apply Schwarz's lemma after a disk automorphism.

By the agreement of the initial coefficients, the discrepancy is the difference of the two normalized coefficients at $f$. Its absolute value is at most
$$
 2\sinh L_1+2\sinh L_2\le 2\sinh(L_1+L_2).
$$
As in Mahler §1, take logarithms and average, using the integer norm and concavity of $\log\sinh$ to get (1), since $\operatorname{arsinh}(1/2)=\log\varphi$.

## 2. The large blocks

Group the factors of the second type as $F_\nu(X^{k_\nu})$ by [AllTrinomials.md, §1](AllTrinomials.md). Include each remaining large factor as an ordinary occurrence with $k_\nu=1$, using its own irreducible polynomial in place of $F_\nu$. Such ordinary factors are nonreciprocal because a doubly transitive action of degree at least five cannot preserve an inverse pairing. All these occurrences are simple by the rational reversal observation.

The last perfect term of the derived series acts on the large base roots through diagonal copies of alternating groups as in [Alternating.md, §3](Alternating.md). It fixes the small-degree part, including its dilations, by solvability. Within each diagonal block the occurrences coming from primitive trinomials have aligned actions by [Dilations.md, §2](Dilations.md). An extra ordinary occurrence has the same action after relabeling except possibly at degree six. In every case, a Galois element acting trivially on one coordinate of a block acts trivially on all its coordinates: its conjugation action on the diagonal group is trivial and the centralizer of the alternating action is trivial.

The [period argument](Period.md) therefore still forces selection of every lifted fiber to be all or nothing. More explicitly, the kernel used for the characters now fixes the extra base roots as well. The three-cycle commutators fix all base indices because the element being compared fixes its entire block. The primes, descent and signature tests in that argument concern only the primitive trinomial occurrences. The kernel does not vary the added ordinary factors.

For any two equivalent actions of the diagonal group, the full Galois actions are also aligned after the same relabeling by the centralizer observation. If the degree-six block has inequivalent actions, a stabilizer of a point in one action is transitive on the other six points. Indeed this stabilizer is $A_5$, with no nontrivial action on fewer than five points, by simplicity and order. An intransitive action on six points would therefore fix a point. The two point stabilizers would then be equal by their orders, giving equivalent actions.

Suppose some such block moves the allocation. Orient with the first low change $f$ in the block strictly before the first high change, as in [Whole.md, §1](Whole.md). The logarithmic comparison there works within one equivalence class of actions at a time. Conditioning on the image of one column gives constant conditional means for the other class by the stabilizer transitivity just proved. Thus a coefficient invariant under the block gives the same constant profile differences within each class as before. At the first nonconstant coefficient some class has a nonconstant profile difference, since otherwise all the sums are constant. Fix this class and such a pair of profiles, retaining just their differing occurrences.

We have the series $U_j,V_j$ of Whole §1. They agree below $f$, and $V_j$ has rational coefficients through $f$. For one column their discrepancy at $f$ is nonzero. Each retained occurrence has first rational reversal position $k_\nu m_\nu\ge f$ where $m_\nu\le D=\lfloor(d-1)/2\rfloor$ is the base reversal position. This reasoning uses only disjointness and the first reversal positions of rational divisors, so it includes the ordinary occurrences. If none of the retained occurrences is ordinary, the contradiction in Whole applies directly.

## 3. A short list of relevant roots

We are left with at least one retained ordinary occurrence, so $f\le D$. Drop all occurrences with $k_\nu>f$. The two series are unchanged through degree $f$, and (1) needs no signed product hypothesis. At a column with nonzero discrepancy the total height is the sum of $\log M(F_\nu)/d$ over the retained occurrences, since all lifts over one base root together have this height. Thus
$$
                   2\sum_\nu\log M(F_\nu)\ge d\log\varphi.
$$
On the other hand, for $n=d\sum_\nu k_\nu$ selected roots across all columns, the [sublist bound](Alternating.md#1-a-bound-for-an-arbitrary-sublist) gives
$$
 \exp\left(2\sum_\nu\log M(F_\nu)\right)
 <\frac{n+2}2(1+2/n)^{n/2}<e(n+2)/2 . \tag{2}
$$
A larger upper bound for $n$ can be inserted directly by making the corresponding choice of radius in that proof.

For $d\ge289$, at most $D$ retained occurrences have any given dilation by distinct reversal indices. Thus $n\le dD^2(D+1)/2<d^4/16$, giving $e(n+2)/2<\varphi^d$. For $d\le288$, at most one retained occurrence has any given dilation $k>1$, by the discriminant classes in [Whole.md, §2](Whole.md). At most $D-f+1$ have dilation one, since their reversal positions are distinct and at least $f$. Thus
$$
                  n\le d(D+f(f-1)/2)\le dD(D+1)/2<d^3/8.
$$
Again $e(n+2)/2<\varphi^d$ for $d\ge13$. Both exponential comparisons follow by checking the initial value and comparing successive ratios.

For the small values of $d$, observe that $f>1$ requires at least three retained occurrences with dilation one. Otherwise the low and high coefficients of the two series at one would make both the signed sum of one or two roots and the corresponding sum of their inverses rational. One root is impossible, and for two signed roots $x,y$, if $x+y\ne0$ then $xy$ is rational too, contradicting their degrees. If $x+y=0$, the original factors are equal up to negation, giving equal reversal positions. Thus $f=1$ or $2\le f\le D-2$.

For $6\le d\le12$ use the first upper bound in (2) with $n$ replaced by $d(D+f(f-1)/2)$. Only $d=7,f=1$ needs improvement. Here $C_1^*=0$ by the first changes of both factors at index one and fullness at their endpoints. In the Jensen estimate for the reversed polynomial the squared norm is therefore at most $(1-r^2)^{-1}-r^2$. Thus multiply the bound in (2) by $\sqrt{1-r^2(1-r^2)}$ at $r^2=21/23$. All these bounds are strictly below $\varphi^d$, as [checked exactly](mixed.py).

Finally at $d=5$, $f=1$ and at most two occurrences have dilation one. The signed sum of their base roots in each column, from the high coefficient, must be rational and hence integral. With a single occurrence this is impossible. With two, the absolute value of the sum is strictly less than $3/2$ by averaging over columns and applying [Packing.md, §4](Packing.md). Complex conjugation has a fixed column since the degree is odd. In it both roots are real, negative and have absolute values strictly between $\varphi^{-1}$ and $\varphi$. A sum with the same signs has absolute value greater than one, and opposite signs give absolute value less than one. Neither can give the required integer, since equality of the two roots is excluded.

All large blocks are thus allocated intact.

## 4. Extra small factors

We explain why the small-base proof can also include any ordinary irreducible factors of degree below five. [Alternating.md, §4](Alternating.md) excludes reciprocal noncyclotomic quartics, and degree one and two give only roots of unity. At most one nonreciprocal factor of each of degrees three and four can occur since both have first reversal position one.

For completeness [small_extra.py](small_extra.py) and [mixed.py](mixed.py) give a short necessary list. Use monicity, constant term one and reversal to take the linear coefficient smaller than the next-to-leading one. Each is between $-2$ and $2$ by [the trace bound](Packing.md#4-real-columns). For a quartic $1+aX+bX^2+cX^3+X^4$ we further have $|a^2-2b|,|c^2-2b|<6$ by the second absolute moments there, so $-2\le b\le4$. Reject a candidate with a root at $-1$ or a nonpositive value at a positive test point. For the polynomial and its reversal we use Newton sums through degree 150, requiring each $j$th sum to have absolute value less than $d(1619/1000)^j$, since all root moduli are less than $\varphi$.

The resulting 22 candidates have the following properties, which suffice without assuming that all can divide binary polynomials.

* The two cubics are already among the small bases up to reversal.
* Every quartic has positive discriminant. Except for four possibilities its discriminant is prime to $23\cdot31\cdot229$.
* The four exceptions, up to reversal, are $X^4\pm X+1$ and $X^4+2X^2\pm X+1$. They have the same splitting field as $X^4+X+1$ and equivalent root actions: take the negatives, the squares or the negatives of the squares of its roots. For squaring use $(X^4+X+1)(X^4-X+1)=X^8+2X^4-X^2+1$.

In the four exceptions the small-base proof is unchanged. Treat the extra quartic as an ordinary occurrence with the same base action. It has no nonuniform lift and there cannot be a different ordinary quartic in the product. The last minimal-dilation comparison in [Small.md, §4](Small.md) uses only distinct roots and transitivity on pairs at this degree.

For any other extra quartic let $L'$ be its splitting field. It is linearly disjoint from the compositum $L$ of [Small.md, §1](Small.md): the two fields ramify at disjoint sets of finite primes by the discriminant test, so the intersection is rational by Minkowski. Extend $E=LZ$ to $LL'Z$ in the proof of Small, where $Z$ is the cyclotomic field there. The alternating groups of the three small bases can still be lifted independently while fixing $L'$ and $Z$, by the commutator argument. Thus descent at two works unchanged.

For odd primes $p\ge5$ a $p$-th root of a base ratio in $LL'Z$ already has a choice in $LZ$ by taking norms, since the relative degree divides 24. For three the same is true unless that relative degree is divisible by three. In that case the transitive quartic group has order divisible by twelve and is $A_4$ or $S_4$. The former has no quadratic quotient and the latter has just the sign, here of positive discriminant prime to the three original discriminants. In particular $LL'$ does not contain the cube roots of unity. Apply the abelian descent of [Small.md, §2](Small.md) over $LL'$ and then uniqueness to descend the cube root to the original base splitting field.

This proves the character separation and whole-fiber selection on all the small trinomial bases. The alternating actions fixing $L'$ still force their allocations to be constant. The commutator subgroup can now change at most two roots per side in the single remaining quartic, impossible by [the small-exchange argument](../FiveExchange.md). Thus the coefficients are totally real and fairness follows as before.

Run `python3 -B mixed.py` from this directory to verify the finite inequalities and the small-degree candidate list. The script uses only the Python standard library.
