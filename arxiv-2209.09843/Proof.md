# Letac's dice problem

These notes give partial results on the [unfair 0–1 polynomial conjecture](https://arxiv.org/pdf/2209.09843#page=2). The full conjecture remains open here. All proofs are proposed for independent review.

**[A mixed Galois criterion](mahler/Mixed.md).** In the sum polynomial, each noncyclotomic irreducible of degree at least five may either have Galois group containing the alternating group or divide a positive binary trinomial. Different factors may meet different conditions. No further hypothesis is imposed on the smaller degrees.

**[Doubly transitive root actions](mahler/DoubleTransitive.md).** Fairness holds when each noncyclotomic factor of degree at least five has a doubly transitive action and these degrees are distinct. Equal degrees are allowed if equal permutation characters give equivalent actions. For [projective point and hyperplane actions](mahler/Projective.md) there are effective restrictions even when the actions are inequivalent.

**[One irreducible base at any dilation](mahler/OnePower.md).** In a binary polynomial with cyclotomic factors and one nonreciprocal irreducible base at a single arbitrary dilation, fairness follows if the only multiplicative relations up to torsion among its roots are constant. A [separate argument](mahler/Alias.md) allows nontrivial root-of-unity products and ratios in one large alternating action. [Restrictions on irreducible sum polynomials](mahler/Primitive.md) include an elementary abelian translation test.

**[A structural result for small heights](mahler/SmallHeight.md).** For algebraic units of degree $n$ with $h(\alpha)\le n^{-1+o(1)}$, a primitive Galois action on the conjugates must contain $A_n$ for sufficiently large $n$. The argument uses a height theorem of Amoroso and Viada and the classification of primitive groups. A [block version](mahler/LargeBlocks.md) applies to every noncyclotomic irreducible factor of a binary polynomial at sufficiently large compressed degree. These results are asymptotic and the remaining block actions are an obstruction to a general dice proof.

**[All products of positive trinomials](mahler/AllTrinomials.md).** The attainable sums may form a direct sum of any number of three-element sets. The proof allows arbitrary exponents, repetitions of base degrees and additional cyclotomic factors. It also applies whenever every noncyclotomic zero of the sum polynomial is a zero of some positive binary trinomial.

**[Mahler measure criterion](mahler/Mahler.md).** If the sum polynomial has Mahler measure at most $c+\sqrt{c^2-1}$ with $c=1+1.748/8$, about $1.914734$, both dice are fair. This uses a diameter theorem for algebraic integers. The argument also gives a self-contained threshold of about $1.668337$. The [exchange bounds](mahler/Packing.md) concern independently permutable root allocations.

**[Alternating and symmetric Galois groups](mahler/Alternating.md).** Fairness follows if each noncyclotomic irreducible factor of degree $d\ge5$ has Galois group containing $A_d$. Factors may share splitting fields. A [lattice criterion](mahler/Saturation.md) gives additional constraints on split roots.

**[Integer crossing certificates](energy/Integer.md).** A general quadratic test on the possible ways to form one sum. [Lean](energy/IntegerCrossing.lean) proves the underlying inequality and the certificate criterion for arbitrary integer label positions. A separate exact checker proves two cubic families by testing 439 and 172 possible rows.

**[Two values against five](analytic/TwoFive.md).** If one die has just two distinct positive probabilities, its partner needs at least six in any counterexample. There is no limit on how many labels may have a given probability. [The main verification](analytic/check_twofive.py) and [the second check of the exceptional case](analytic/independent.py) both use exact arithmetic. Together with the three-versus-three result this leaves only three versus four among pairs using at most seven values, counting the two dice separately.

**[Three probability values per die](cubic/Three.md).** If each die uses at most three distinct positive probabilities, we obtain fairness without a bound on how many ways a sum can occur. The argument builds on the cubic-field theorem of [twinheterodox](https://hexagonmath.org/pdf/2612.03877v1). It includes two independent late-case enumerations and [Lean checks of nine auxiliary identities](cubic/Cubic.lean).

**[Two values against four](cubic/TwoFour.md).** If one die uses two distinct positive probabilities, its partner needs at least five in any counterexample. Together with the previous result this covers every pair with at most six probability values **counting the two dice separately**. With one value the other die is fair by monic division. The [general reversal argument](analytic/Multiple.md) also constrains binary products of rational projections. The [basis bound](cubic/Basis.md) applies in any field degree, and the [binary projection obstruction](cubic/Projection.md) handles a dependent set of partner weights. [WeightChecks.lean](cubic/WeightChecks.lean) checks some of the auxiliary algebra.

**[An extra-weight bound](analytic/PlusOne.md).** If one die uses exactly two positive values and the lighter normalized weight has algebraic degree $d$, the partner must use at least $d+2$ values in a counterexample. This strengthens the basis bound in any degree. The [mixed-energy argument](analytic/ConeEnergy.md) also gives a necessary sign violation for a cubic partner of arbitrary size, and [trace-zero reversal](analytic/Transfer.md) gives further restrictions on its class sums.

**[Three values against four](quintic/ThreeFour.md).** A counterexample of this type would have to generate a cubic or quartic field. In degree four both sets of weights would have to be linearly independent over the rationals. The [spacing argument for a formal parameter](quintic/Smooth.md) also rules out the first fractional position one step from an endpoint. When the three weights have rational span two, [a further reduction](rank/LateRank.md) forces the fourth weight on the partner to start strictly between twice and three times the first fractional position. [A refinement](rank/Wide.md) lowers the upper endpoint to $5f/2$ when the third weight on the first die appears after $2f$. In degree four [the earliest new weight after the first pair](quartic/EarlyGuide.md) must occur at exactly twice the first fractional index. For simultaneous arrivals there, [the quadratic case](quartic/Simultaneous.md) and [two further possibilities](quartic/Transfer.md) are excluded. The [next coefficient calculation](quartic/DoubleLate.md) forces the first change off the multiples of $f$ to happen before $2f$ in that simultaneous case. These are partial results.

The following results work with any probabilities and use the polynomial recording the attainable sums.

* [Ramification and support blocks](Inertia.md) give a criterion in terms of repeated roots modulo primes. The [five-root extension](FiveExchange.md) and the [six-root extension](six/SixLayers.md) raise the permitted count to six. In particular [a squarefree binary polynomial with seventh-power-free absolute discriminant](six/Six15.md) is fair.
* [Allocation of roots and products of trinomials](Trinomials.md) give a Galois criterion and an infinite family, allowing arbitrarily many primitive trinomial factors of distinct top degrees.
* [Doubled exponents](Double.md) and [tripled exponents](Triple.md) allow mixtures of primitive, doubled and tripled trinomials when the base noncyclotomic degrees are distinct and at least five.
* The five-label proof below and its [spacing extension](Spacing.md) instead impose a condition on one die. They require exactly one submaximal label on that die.

## Four equally likely maxima and one lighter label

**Proposed theorem.** Suppose two independent dice have finite integer supports. One die has exactly five labels. Four have the same probability and the fifth has a strictly smaller positive probability. Then the sum cannot be uniform on its support. There is no bound on the second die or on the spacing of either support.

This is a special case of [Letac's problem, Ghidelli, Conjectures 1.1 and 1.2](https://arxiv.org/pdf/2209.09843#page=2), listed at [Left to Solve](https://lefttosolve.com/p/arxiv-2209.09843). The starting point is [twinheterodox, *One lighter label in Letac's dice problem*, v1, pp. 1–2](https://hexagonmath.org/pdf/2612.03716v1#page=2), referred to below as **OL**. That paper identifies the irregular four-unit configuration as the smallest one remaining after its spacing theorems. We resolve that configuration by comparing five coefficients. In particular, in the one-lighter-label setting a counterexample would need at least five maxima on that die.

The general conjecture and the case of arbitrarily many irregularly spaced maxima remain open here. The [companion note](Spacing.md) gives a necessary condition for any number of maxima and one lighter label. If $r$ is the first gap between maxima, $m$ is the span and $t$ is the lighter label's distance from the nearer endpoint, then $mr<9t^2$.

These are written proofs pending independent review. [FiveLabels.lean](FiveLabels.lean) and [LongGap.lean](LongGap.lean) check the final integer obstructions, and [verify.py](verify.py) gives a separate finite check.

## 1. Setup and results used

Translate the minimum labels to zero and scale the probabilities on each die by their respective maxima. Each attainable sum has total weight one. Indeed a pair of maxima contributes one to some sum, whereas the least sum has only one representation of weight at most one. The weights at both endpoints on each die are therefore one.

Write the first polynomial as $U+a x^t$ with $0<a<1$, the second as $B=\sum b_i x^i$, and the product as $C=\sum c_i x^i$. Every $c_i$ is zero or one, $0\le b_i\le1$ and $b_0=1$. Throughout, negative indices give zero. We use the following results of [OL, Theorems 1–3, Lemmas 6 and 8, and (18)](https://hexagonmath.org/pdf/2612.03716v1).

* The four units (labels of weight one) are symmetric, with equal minimal end gaps. The arithmetic progression case is excluded. After reflection of both dice, if needed, we have
$$
 U=(1+x^r)(1+x^L),\quad m=L+r,\quad L>2r,\quad r<t<s=m-t<L,\quad \delta=s-t>0.
$$
Indeed the lighter label has two units on each side. The case $s=t$ is impossible because $b_t=1-a>0$ would overfill $m$. Neither $t$ nor $s$ can equal $2r$, since the other would be $L-r$, a difference of units. Such differences have weight zero on the second die, whereas $b_t=1-a$ and the reflected second die has weight $1-a$ at $s$.
* The lighter weight is an algebraic integer of degree $d\ge5$. For its conjugates $a_i$, let $G(z)=\prod_i(1+a_i z)$. The coefficients of $G$ in degrees zero through three are one.
* The coefficients $b_i$ for $i<t$ are binary by triangular division. We have $b_{t-r}=b_{t-(L-r)}=0$ by the upper-triangular zeros in the proof of OL Lemma 6. In particular $b_{2r-s}=0$. Also $b_{t-\delta}=0$ by OL Lemma 8.

Here are the reversal and sign details needed below. Write $N=U^d G(x^t/U)$. Its conjugate factors are pairwise coprime since two differ by a nonzero multiple of $x^t$. All divide $C$ by conjugation, so $C=NH$ with $H$ integral. Reversing $N$ gives $J=U^d G(x^s/U)H$. It is binary since it is integral, has the same sum of coefficients as $C$ and the same sum of their squares by autocorrelation. This is the norm reversal of [Baravelli, §§1–2](https://hexagonmath.org/pdf/2611.00674v3), also used in OL. Write $Z=J-C$ and denote coefficients by subscripts, including $J_i$.

We need one further consequence only when $t\le3r$. In this range $b_{t-2\delta}=0$. Indeed OL (18) gives $[x^{2t-2\delta}]P_1\le0$ with $P_1=x^tP_0/U$ and $P_0=U^{d-1}H$ agreeing with $B$ below $t$ by OL (3). Thus for $z=t-2\delta$ we have $[x^z]B/U\le0$. If $b_z=1$, the total $z$ is full and $b_{z-r}=0$. Since $z<\min(L,3r)$,
$$
 [x^z]B/U=b_z-b_{z-r}+b_{z-2r}\ge1,
$$
a contradiction. This calculation is the reason to keep the long-gap case separate.

## 2. The first departure

Set $F=1/G$ as a power series. There exists a first $k<d$ at which $[z^k]G\ne1$. Otherwise the minimal polynomial equation at $a$ gives $|[z^d]G|=a(1-(-a)^d)/(1+a)<1$, impossible for a nonzero integer. Write
$$
 F(z)=1-z+f z^k+B_1 z^{k+1}+\cdots,\qquad k\ge4,\quad f\in\mathbb Z\setminus\{0\}.
$$
As in [OL (19)–(21)](https://hexagonmath.org/pdf/2612.03716v1#page=9), the relation $CF(x^t/U)=JF(x^s/U)$ gives
$$
 E=(U-x^s)J-(U-x^t)C
   =\sum_{i\ge k}[z^i]F\,U^{1-i}(x^{it}C-x^{is}J).
 \tag{1}
$$
In particular $E$ vanishes below $n=kt$. Also
$$
 Z_{t+i}=b_{i-\delta}-b_i\qquad(i<t), \tag{2}
$$
since $J=C F(x^t/U)G(x^s/U)$ and $C/U$ agrees with $B$ below $t$. This includes negative $i$. In particular $J_{t+r}=1$ since $c_{t+r}=1$ and $b_r=0$.

## 3. Three columns at spacing $r$

We will use the following elementary support test. The formal identity
$$
 B=\sum_{j\ge0}(-a)^j x^{jt} C/U^{j+1}
$$
expresses $b_i$ for $i<dt$ as a polynomial in $a$ of degree below $d$. If any coefficient is nonzero, $b_i$ is positive. In particular $b_{jt}>0$ for $0\le j<d$ and $b_{jt+r}>0$ for $1\le j<d$. The respective leading coefficients in $-a$ are $1$ and $1-(j+1)=-j$, since $c_r=1$ and $r<t$.

Put $v=2r-t$, $V=c_v$ and $W=J_{v-(k+1)\delta}$. We have
$$
 c_{n+ir}=c_{n-t+ir}=1\qquad(i=0,1,2).
 \tag{3}
$$
For $i=0,1$ this follows immediately from the support test. For $i=2$ apply it to $b_{n-t+2r}$, whose index is below $(k+1)t\le dt$. The coefficient of $(-a)^{k-1}$ is
$$
 [x^{2r}]C/U^k=c_{2r}-k+\binom{k+1}{2}>0
$$
since $L>2r$. This one positive weight contributes at both required indices. Also $c_{n+t}=c_{n+t+r}=1$ by the lighter label paired with $b_n,b_{n+r}$.

Let $g=J_{r-k\delta}$, $I=J_{2r-k\delta}$. Directly from (1),
$$
 \begin{aligned}
 E_n &= f,\\
 E_{n+r} &= -(k-2+g)f,\\
 E_{n+2r} &= \left(\frac{(k-1)(k-2)}2+c_{2r}-I+(k-1)g\right)f
            +B_1(V-W).
 \end{aligned} \tag{4}
$$
Indeed through degree $2r$ the only shifts in $U^{1-k}$ are $0,r,2r$ with coefficients $1,1-k,\binom k2$. At $n+2r$ a term from $k+1$ can only see indices at most $v<r$. Higher terms start too late.

The useful comparison is **first minus second plus third**. The three translated copies of $Z$ telescope in pairs because $U=(1+x^r)(1+x^L)$. Define
$$
 q=1-J_{n-s},\quad h=1-J_{n+r-s},\quad p=1-J_{n+2r-s},\qquad
 D=\binom k2+c_{2r}-I+kg.
$$
By (3) and (4),
$$
 \begin{aligned}
 Df+B_1(V-W)&=R,\\
 R&=Z_{n-r}+Z_{n-m}+q-h+Z_{n+2r}+Z_{n+2r-L}+p.
 \end{aligned} \tag{5}
$$
Here $q,h,p$ are bits and $Z_{n+2r}\le0$. Consequently
$$
 -5+q\le R\le4+q,\qquad D\ge\binom k2-1+kg.
 \tag{6}
$$
When $k=4$, (2) and the zeros from §1 give
$$
 Z_{n-m}=Z_{2t-\delta}=b_{t-2\delta}-b_{t-\delta}=b_{t-2\delta}\ge0.
 \tag{7}
$$
For $t\le3r$ this is zero and the bounds on $R$ improve to $-4+q\le R\le3+q$.

## 4. The long-gap case $t>3r$

Here $V=W=0$. As $|R|\le5$ and $D\ge9$ for $k\ge5$, we must have $k=4$. Now $D\ge5$ and $R\ge-4$ by (7), so only $f=1$, $R=D=5$ is possible. All terms of $R$ reach their upper bounds. In particular, putting $w=n-m=2t-\delta$, we obtain
$$
 Z_{n-r}=Z_w=q=Z_{w+3r}=1 .
$$
Since $E_n=Z_n+Z_{n-r}+Z_{w+r}+Z_w+q=1$, we must have $Z_{w+r}=-1$. Thus
$$
 c_w=c_{w+3r}=0,\qquad c_{w+r}=1.
$$
Write $A_j=b_{t+jr-\delta}$ and $P_j=b_{jr-\delta}$ for $0\le j\le3$. The two zero totals imply $A_0=A_3=0$ and $b_w=b_{w+2r}=b_{w+3r}=0$. All $P_j$ are binary since $3r<t$.

At totals $t+jr-\delta$ for $1\le j\le3$, the contributions from units $L,m$ have indices below $t$ and are integral. Hence
$$
 A_j+A_{j-1}+a P_j\in\mathbb Z.
$$
Taking the alternating sum implies $P_1-P_2+P_3=0$ by irrationality. No two adjacent $P_j$ can both be one since their positions differ by $r$, a difference of units. Thus $P_1=P_2=P_3=0$, and $A_1,A_2$ are binary.

At $w+r$ and $w+2r$ the contributions from $L,m$ again have indices below $t$, the largest being $3r-2\delta$. Both totals therefore give $b_{w+r}+a A_j\in\mathbb Z$ for $j=1,2$. Subtraction shows $A_1=A_2$, forcing both to be zero. In particular $c_{t+2r-\delta}=0$ since $t+2r-\delta<L$.

Finally $w+3r<n$, so $E_{w+2r}=E_{w+3r}=0$. In the former equation the $L,m$ shifts of $Z$ are below $t$ and vanish. We obtain
$$
 0=Z_{w+2r}-1-J_{w+2r-s},
$$
forcing $Z_{w+2r}=1$. The latter equation now gives
$$
 0=2+Z_{4r-2\delta}+c_{t+3r-\delta}-J_{w+3r-s}.
$$
This is impossible. By (2), $Z_{4r-2\delta}\ge-b_{4r-t-2\delta}$ since $4r-2\delta<2t$, and that same weight contributes at $t+3r-\delta$ via unit $L$. Thus the right side is at least one.

## 5. The remaining two columns

Suppose $t\le3r$. Then $|R|<D$ by (6) and its improvement for $k=4$. Equation (5) forces $V\ne W$, hence $r<t<2r$. Define
$$
 j=J_{t-k\delta},\quad l=J_{t-r-k\delta},\quad w'=J_{t+r-k\delta},\quad o=J_{r-(k+1)\delta}.
$$
The two further coefficients of (1) are
$$
 \begin{aligned}
 E_{n+t}&=B_1+f(1-j+(k-1)l),\\
 E_{n+t+r}&=-(k-1+o)B_1\\
 &\quad +f\left(2-k-w'+(k-1)j-\binom k2 l+(k-1)W\right).
 \end{aligned} \tag{8}
$$
To verify the forward contribution at offset $t+r$, use $c_{t+r}=c_t=1$, $c_{t-r}=0$ and $c_{t+r-L}=c_{2r-s}=0$. The shifts available in $U^{1-k}$ are $0,r,2r,L$ since $t+r<3r$ and $t+r<m$. On the reversed side the $L$ shift reads $J_{t+r-k\delta-L}=W$. The $(k+1)$st term at offset $t+r$ gives $1-k-o$, and $2t>t+r$ excludes later terms.

Put $H_1=E_{n+t}-E_{n+t+r}$. The same cancellation with $U$ now gives
$$
 H_1=Z_{n+t-r}-Z_{n+t+r}+Z_{n-s}-Z_{n+t+r-L}
     +J_{n+r-\delta}-J_{n-\delta}.
$$
Here $Z_{n+t+r}\le0$ and $-q\le Z_{n-s}\le1-q$. Thus
$$
 -3-q\le H_1\le5-q. \tag{9}
$$

### Case $V=1$, $W=0$

Now $b_v=1$, so $c_{2r}=1$ via the lighter label. At $2r$ the other contributions are $b_{2r}$ and $b_r=0$, giving $b_{2r}=1-a>0$. By (2), $Z_{2r}=-1$ since $b_{2r-s}=0$. If $\delta<2t-r$, then $m+r=2t+\delta+r<4t\le n$. But
$$
 E_{m+r}=Z_{m+r}+Z_m+Z_{2r}+Z_r+c_{s+r}-J_{t+r}\le-1,
$$
since $c_{m+r}=1$ via $b_{2r}$ and unit $L$, $c_m=1$, $Z_r=0$ and $J_{t+r}=1$. This contradicts (1).

Therefore $\delta\ge2t-r>r$. All $g,I,j,l,w',o$ are zero. Now $D=\binom k2+1$ and (8) gives $H_1=k B_1+(k-1)f$. Since $|R|\le D-3$ by the same bounds, (5) implies $B_1$ has sign opposite to $f$ and $|B_1|\ge |f|+2$. Hence $|H_1|\ge 2k+|f|>5$, contradicting (9).

### Case $V=0$, $W=1$

The index $v-(k+1)\delta$ is below $r$, so $W=1$ gives a unit of the second die there. Adding $L$ produces the full total $t+r-k\delta$. In particular $b_{t-k\delta}=0$ since unit $r$ cannot also contribute. As $t-k\delta<t$ and $t<2r$, we now have $j=l$. Also (2) gives $w'=1-g+o$. Thus (8) simplifies to
$$
 H_1=(k+o)B_1+
   \left(1-g+o+\frac{(k-2)(k+1)}2 l\right) f. \tag{10}
$$
By (5), $B_1=Df-R$ is nonzero with the sign of $f$. The coefficient multiplying $f$ in (10) is nonnegative. Consequently (9) forces $|B_1|=1$. If $g=1$ or $k\ge5$ then $D\ge9$ and $|R|\le5$, impossible. Hence $g=0$ and $k=4$.

Equation (10) now gives $|H_1|\ge5$. The only possibility in (9) is $H_1=5$ and $q=0$. But then $f>0$ and $R=Df-1\ge4$, contradicting $R\le3+q$. This finishes the proof.

## Verification and scope

The argument is uniform in all integer gaps and the degree of the second factor. It does not assume a bound on the number of representations of a sum. The Lean files check the integer inequalities after coefficient extraction. They do not formalize the cited theorems or the polynomial argument. The Python verifier independently enumerates the resulting small integer obstruction. Both this result and the [spacing bound](Spacing.md) require a single submaximal label on the specified die.
