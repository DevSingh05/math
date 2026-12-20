# A ramification obstruction for Letac's dice problem

**Proposed theorem.** Let $C$ be a monic binary polynomial with constant coefficient one. Factor it over $\mathbb Q$ by multiplicity,
$$
 C=\prod_{e\ge1} H_e^e,
$$
where $H_e$ is the monic product of the distinct irreducible factors occurring to multiplicity exactly $e$. For a prime $p$, write $n_{e,z}$ for the multiplicity of $z$ as a root of $H_e$ reduced over $\overline{\mathbb F}_p$. Set
$$
 b_p=\sum_{e,z} e\lfloor n_{e,z}/2\rfloor.
$$
If $b_p\le2$ at every prime, then every monic factorization $C=AB$ with nonnegative real coefficients has binary factors. In particular, **a squarefree binary polynomial of cube-free absolute discriminant is fair.**

This is a sufficient condition on the *attainable sums* in [Letac's problem](https://arxiv.org/pdf/2209.09843#page=2). It allows arbitrary weights, numbers of labels and representation counts on the two dice. As usual, first shift each minimum to zero and divide the probabilities by their maxima. The endpoint weights then equal one and $C$ has coefficient one at precisely the attainable sums. Conversely the coefficients of each factor in the theorem are at most one, by pairing each term with the other leading coefficient. The constant coefficients therefore both equal one.

The key fact is that changing the allocation of just two roots cannot change the factorization outside the roots of unity. The proof also gives a finer location constraint for those two roots.

## 1. A small change of roots

Let $L$ be the splitting field of $C$. The factors are defined over $L$ and their coefficients are algebraic integers by the monic root formulas. Take $\sigma\in\mathrm{Gal}(L/\mathbb Q)$. Set
$$
 A=P R,\qquad \sigma A=P S,\qquad B=Q S,\qquad \sigma B=Q R,
$$
with $P=\gcd(A,\sigma A)$ monic. These formulas follow from $AB=(\sigma A)(\sigma B)$ by cancellation, with $R,S$ coprime and all polynomials monic. Write $d=\deg R=\deg S$. This counts roots leaving $A$, with multiplicity. The constant terms of $R,S$ coincide. Hence $d=1$ is impossible.

Suppose $d=2$. Write $R=x^2+ax+c$, $S=x^2+bx+c$ with $a\ne b$, $c\ne0$. The supports of $PR,PS$ are identical because $\sigma$ preserves zeros. Subtraction gives
$$
 1+\operatorname{supp}P\subseteq\operatorname{supp}A,
 \qquad 1+\operatorname{supp}Q\subseteq\operatorname{supp}B.
 \tag{1}
$$
Here $1+$ denotes translation of a set. It is important to allow long gaps in $P,Q$.

Partition the support of $P$ into maximal blocks with successive differences at most two. Write $P=\sum_i P_i$ by retaining the coefficients on each block, and analogously $Q=\sum_j Q_j$. If a block has endpoints $u,v$, its product with a quadratic is confined to $[u,v+2]$. These intervals for different blocks of the same polynomial are disjoint. Thus every $P_i R$ and $Q_j S$ has nonnegative real coefficients, inherited from the original factors, even if the block polynomials themselves have complex coefficients.

The support of $P_i R$ contains $u,v+2$ by the two end terms and the translate of the block by (1). Hence it contains the first two and last two integers of its interval and has no gap larger than two. The same holds for $Q_j S$.

**Every block pair fills an interval of sums.** After translating the block products to start at zero, let their spans be $m,n$. Adding $0,1$ of the first support to the second covers $[0,n+1]$. Adding $n-1,n$ of the second to the first covers $[n-1,m+n]$. Nonnegativity now gives the full interval as the support of $(P_iR)(Q_jS)$.

Take a maximal run $[l,h]$ of consecutive exponents of $C$. Every block pair meeting this run lies wholly within it. Since the block pairs sum to $C$ without cancellation, their sum on this run is
$$
 x^l(1+x+\cdots+x^{h-l}),
$$
and is divisible by $RS$ in $L[x]$. This holds for *each* run. In particular every root exchanged is a nontrivial root of unity of order dividing the gcd of the run lengths $h-l+1$. If the gcd is one, no two-root exchange is possible.

## 2. Using inertia

Fix a prime of $L$ over $p$. Inertia permutes the algebraic-integer roots only within a common residue class, preserving each root's original multiplicity in $C$. In a slice $(e,z)$ there are $n=n_{e,z}$ distinct characteristic-zero roots, each of multiplicity $e$. To bound the number leaving $A$, for each $j=1,\ldots,e$ mark the roots occurring in $A$ at least $j$ times. The old and new marked sets have equal sizes, so at most $\lfloor n/2\rfloor$ old marks are lost per layer. Summing gives $d\le b_p$.

Consequently, under the hypothesis, all inertia elements preserve the multiset of non-root-of-unity zeros assigned to $A$. The finite-prime inertia groups together generate the Galois group of any finite Galois extension of $\mathbb Q$. Indeed their generated subgroup is normal, and its fixed field is unramified at every finite prime, hence trivial by Minkowski. See [Algebraic Number Theory II, p. 91](https://warwick.ac.uk/fac/sci/maths/people/staff/sheth/tate/skript_algntii-2.pdf#page=91).

So the monic polynomial formed by those non-root-of-unity zeros of $A$ is rational, as is its counterpart in $B$. The remaining factors have roots of unity and real coefficients. They are reciprocal, since complex conjugation takes each such root to its inverse, and $1$ is not a root of $C$. Thus $J=A^*B$ is rational, where $A^*(x)=x^{\deg A}A(1/x)$. More explicitly, $J/C=A^*/A$ is the reversal ratio of the rational part alone. Since $J$ has algebraic-integer coefficients it is integral.

Now $JJ^*=CC^*$ and $J(1)=C(1)$ give $\sum_i J_i(J_i-1)=0$ by comparing the middle coefficient and the sum of coefficients. Thus $J$ is binary. If either factor were unfair, at the first fractional index $f$ both factors must have fractional coefficients summing to one by triangular comparison in $C$. Comparing $J$ below $f$ shows that $A^*$ is integral there, and at $f$ it must have coefficient $1-B_f>0$. But then $A_{\deg A-f}B_f$ adds a positive amount at degree $\deg A$, already filled by the leading term of $A$ times $B_0$. This contradiction proves fairness. The reversal argument is related to the techniques in [Baravelli, §1](https://hexagonmath.org/pdf/2611.00674v3) and the [totally real criterion](https://hexagonmath.org/pdf/2612.00827v1).

## 3. Computing the condition

Only primes dividing one of the nonzero discriminants of the squarefree layers need testing. Over $\mathbb F_p$, a monic irreducible of degree $l$ and multiplicity $n$ in the reduction contributes $el\lfloor n/2\rfloor$. No splitting field computation is needed.

If $C$ is squarefree in characteristic zero, then
$$
 b_p\le\deg\gcd(\bar C,\bar C')\le v_p(\operatorname{disc}C).
$$
For the first inequality use $\lfloor n/2\rfloor\le n-1$ for positive $n$. For the second use the integer matrix of multiplication by $C'$ in the power basis modulo $C$. Its determinant is the discriminant up to sign, and its nullity modulo $p$ is the degree of the displayed gcd. Smith normal form gives the claim.

For an example, $(1+x+x^{12})(1+x^{13}+x^{19})$ is binary with cube-free absolute discriminant. An example with repeated roots is $(1+x)(1+x^3)(1+x^7+x^{27})$. Its double-root layer is $x+1$ and its simple-root layer is $(x^2-x+1)(1+x^7+x^{27})$. At every prime the quadratic contributes at most one pair and the trinomial at most one pair internally. A common residue would require a root of $x^2-x+1$, where the trinomial evaluates to $x$ by $x^3=-1$, so no extra collision occurs. The trinomial assertion follows from the derivative calculation in [the companion note](Trinomials.md).

The [Lean file](Inertia.lean) verifies the middle-coefficient implication, the two interval lemmas and integer bounds on lost marks and root multiplicities. [inertia.py](inertia.py) checks examples and computes the local test from a supplied exact factorization of each layer discriminant. The block decomposition and number-field arguments are written mathematics pending independent review.
