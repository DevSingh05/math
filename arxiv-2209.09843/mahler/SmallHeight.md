# Small heights and primitive Galois actions

**Proposed theorem.** Let $\alpha$ range over algebraic units other than roots of unity, of degree $n$ tending to infinity, with
$$
                         h(\alpha)\le n^{-1+o(1)}
$$
for the absolute logarithmic Weil height. Suppose the Galois group acts primitively on the conjugates. Then for all sufficiently large $n$ the action contains $A_n$.

In particular this applies to primitive root actions of irreducible factors of binary polynomials, independently of the ambient degree, by [the sublist estimate](Alternating.md#1-a-bound-for-an-arbitrary-sublist). It also applies to unit polynomials of Mahler measure at most $n^C$ for fixed $C$. For general nonzero algebraic numbers there is a binomial exception, as detailed in §6. The argument is asymptotic and does not give useful small-degree cutoffs.

The external inputs include the higher-dimensional height theorem of Amoroso and Viada, the classification-based bounds on orders of primitive groups, and standard facts about finite classical groups. We use the following elementary interpretation of the height theorem.

## 1. Small tuples of conjugates

Write $\Omega$ for the conjugates, $G$ for the group of the normal closure, and $v_x$ for the image of $x\in\Omega$ in the multiplicative group of that field modulo torsion, tensored with $\mathbb Q$. This is a vector space with a linear $G$-action. The $v_x$ are nonzero. If two are proportional, their ratio of proportionality is $1$ or $-1$, by equality and positivity of the heights and the power rule for heights.

For any fixed $j$ and any $j$ conjugates whose vectors are linearly independent, the orbit of their ordered tuple has size
$$
                                n^{j-o(1)}. \tag{1}
$$
Indeed its size $D$ is the degree of their joint field, at most $n^j$. The [Amoroso–Viada bound, as stated in Jenvrin, Theorem 2.1](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1329.pdf#page=4) gives
$$
 h(\alpha)^j\ge D^{-1}\big(1050 j^5\log(3D)\big)^{-j^2(j+1)^2}.
$$
This proves (1) uniformly over such tuples. When $h(\alpha)\ll\log n/n$, the loss in (1) is at most a fixed power of $\log(3n)$ for each fixed $j$.

Group together conjugates with proportional vectors. Let $d$ be the number of resulting lines and $b=n/d$ the common class size. If $d>1$, choose a minimal block of size $m>1$ for the transitive action on the lines, allowing the whole set when that action is primitive. Put $t=d/m$ and let $H$ be the permutation group induced by the setwise stabilizer on this block. It is primitive, since a smaller nontrivial block for the stabilizer there would be a block for the original action too.

For any independent $j$-tuple of lines in this block, let $D_0$ be its orbit size under $H$. Choosing a conjugate over each line shows
$$
 D\le t b^j D_0,\qquad
                 t^{j-1}\frac{m^j}{D_0}\le n^{o(1)}. \tag{2}
$$
For $j=2$ any two different lines are independent, so $t\le n^{o(1)}$. In the logarithmic-height case $t$ is bounded by a fixed power of $\log(3n)$.

We prove the following stronger permutation statement.

**Claim.** There exist absolute constants $J$, $\epsilon>0$ and $m_0$ such that, if $m>m_0$ and $H$ does not contain $A_m$, there are $j\le J$ independent lines in the block with
$$
                             D_0\le m^{j-\epsilon}. \tag{3}
$$

Here and below independence refers to the lines represented by the $v_x$. The stabilizer upstairs acts by permuting representative vectors up to sign, even when the permutation action on lines does not itself lift without signs.

The theorem follows from the claim and (2). For a primitive action on $\Omega$, the line equivalence must have trivial classes or just one class. One class would give at most two distinct vectors. Equality of vectors is also an invariant equivalence relation, so for $n>2$ this would force all vectors equal. For algebraic units this is impossible since the sum of all vectors is zero.

For the proof of the claim, let $m\to\infty$. It suffices to show that an infinite sequence violating (3) for every fixed $J,\epsilon$ cannot exist, by taking the $l$-th counterexample with $m>l$, $J=l$, $\epsilon=1/l$ and passing to subsequences. Consequently we assume every fixed-length independent tuple has orbit $m^{j-o(1)}$.

The rank of our $m$ lines tends to infinity. Indeed the action upstairs on their span is a finite subgroup of $\mathrm{GL}_r(\mathbb Q)$ for rank $r$, and surjects onto the transitive group $H$. Such a subgroup preserves a lattice by taking the span of the translates of a rational basis. Its reduction modulo three is faithful. For example an element of prime order in the kernel, written $1+3^a M$ with $a\ge1$ maximal, contradicts the binomial expansion of its prime power, also for order three. Thus $m\le3^{r^2}$. In particular no subsequence has $|H|\le m^C$ for fixed $C$, by taking more than $C$ independent lines.

## 2. Affine patches

We record a useful device for finding independent small tuples even in a signed action. Suppose a subset of the lines is labeled by an affine space over $\mathbb F_p$ and its setwise stabilizer induces all translations there. We allow this stabilizer to act on other labels as well. Consider the subgroup upstairs inducing translations on the patch, restricted to the span of its lines. The kernel on the patch acts by signs on each line.

If the kernel gives different sign characters, their equivalence classes are cosets of a proper subspace by translation invariance. Vectors of distinct characters are in a direct sum. For odd $p$ take a direction $u$ outside this subspace. The labels $0,u,2u$ then give independent vectors. For $p=2$ take a parallelogram $0,u,v,u+v$ meeting four classes, or meeting two classes twice each when the quotient has order two. In the latter case each pair is independent since the lines are distinct.

If the kernel acts by scalars, the lifts of translations commute up to signs. For odd $p$ they commute, since the commutator is a bilinear pairing from the elementary abelian group to $\{\pm1\}$. We may choose commuting lifts of order $p$ for a basis by changing signs when necessary. For $p=2$ take a totally isotropic subspace of the commutator pairing of dimension at least half the original dimension. On that subspace the square of a lift is a well-defined sign character, so restricting to its kernel costs at most one further dimension. Lifting a basis now gives honest commuting involutions.

In this way for $p=2$ in dimension at least ten we obtain a translation group on a subspace of dimension at least four. For odd $p$ retain the whole space. Choose a representative vector at zero and transport it using the commuting lifts. The resulting vectors decompose over $\mathbb C$ into characters. The characters occurring with nonzero component span the dual space over $\mathbb F_p$, since a common annihilator would fix the line at zero.

* For odd $p$ in dimension at least three, choose three linearly independent frequencies and choose $u$ on which their values are distinct. The three translates at $0,u,2u$ are independent by the Vandermonde determinant of the corresponding roots of unity. The same conclusion holds in smaller dimension for $p\ge5$: a nontrivial frequency occurs and all its nonzero multiples occur by rationality. Take $u$ detecting it and three different multiples.
* For $p=2$ choose four independent frequencies, then $u,v$ on which their value pairs are $00,01,10,11$. The character table on the parallelogram is invertible, giving four independent lines.

These arguments apply to affine spaces over larger finite fields by using their prime-field structure.

## 3. The primitive group alternatives

We use the [O’Nan–Scott theorem, Liebeck–Praeger–Saxl, pp. 390–392](https://doi.org/10.1017/S144678870003216X), with the five families also tabulated in [Burness–Huang, Table 1](https://research-information.bris.ac.uk/files/345684026/1_s2.0_S0022404922002250_main.pdf#page=3).

* In the affine case §2 supplies an independent triple or quadruple, since the degree tends to infinity. Under affine maps over the prime field the last point of the displayed tuple is determined by its predecessors. Its orbit therefore has size at most $m^{j-1}$.
* In product action, write $m=a^k$ with $k\ge2$. The orbit of a pair differing in one coordinate has size at most $mk(a-1)\le m^{3/2}\log_2 m$. The twisted wreath case has the same bound: label the regular socle by $T^k$, where $T$ is nonabelian simple. The point stabilizer acts by automorphisms of this product, hence by permutations of factors and individual automorphisms. Translations and these automorphisms preserve adjacency in one coordinate.
* In diagonal type $m=|T|^{k-1}$. For $k\ge3$ use a pair of cosets differing by an element supported on one coordinate. A stabilizer acts by automorphisms of the direct product preserving the diagonal. The possible second points number at most $k(|T|-1)$, giving the same asymptotic contradiction. For $k=2$ the group order is polynomial in $m$ by the diagonal description and [Kohl's bound $|\operatorname{Out}(T)|=O(\log|T|)$](https://stefan-kohl.github.io/preprints/outbound.pdf).
* It remains to consider almost simple groups with socle $T$. We have $|H:T|\le|\operatorname{Out}(T)|$. By [Liebeck's theorem as stated in Maróti, Theorem 2.2](https://link.springer.com/article/10.1007/s00013-023-01905-7), outside the standard actions of the alternating and classical groups the order is at most $m^9$, already excluded. See also [Burness, Definition 2.9 and Theorem 5.11](https://seis.bristol.ac.uk/~tb13602/docs/burness_proceedings_3.pdf) for the subspace convention, including the even-characteristic symplectic exception.

For an alternating socle on $a$ letters with $a$ unbounded, the natural action gives the desired conclusion. On $k$-subsets, $2\le k\le a/2$, use a pair differing by one replacement: the subdegree is at most $k(a-k)$. For $k=2$ this is $O(\sqrt m)$ and for $k\ge3$ it is $O(m^{2/3})$ since $m\ge\binom a3$. On partitions into $b$ blocks of size $c$, $b,c\ge2$ and $bc=a$, use a pair related by interchanging two letters in different blocks. There are at most $a^2$ such neighbors and $m$ grows faster than every fixed power of $a$. Indeed choose disjoint pairs of blocks of a fixed partition and repartition each paired union, giving at least $(\binom{2c}c/2)^{\lfloor b/2\rfloor}$ distinct partitions. A bounded outer index does not affect these estimates.

## 4. Classical subspace actions

Write $a$ for the natural dimension and $Q$ for the field size of the natural module, so in unitary type $Q$ is a square. Bounded $a$ gives order polynomial in $m$ by the [minimum permutation degrees of simple classical groups, Table 1a](https://sites.lafayette.edu/grizzarr/files/2017/10/table.pdf), which in particular give $m\gg\sqrt Q$ in bounded dimension. Thus pass to $a\to\infty$. The index $|H:T|=O(a^2\log Q)$ by the outer automorphism bound and $|T|\le Q^{a^2}$. This is $m^{o(1)}$ in the actions below.

For a $T$-orbit of $k$-spaces, replace them by perpendicular spaces when needed to take $1\le k\le a/2$; in linear type use the dual module. For fixed $1\le l\le10$ with $l\le k$ we have
$$
                          m\ge Q^{l(a-k)-O(1)}. \tag{4}
$$
For clarity, take $l$ independent vectors in the chosen subspace. Their ordered images under the full isometry group number at least $Q^{la-O(1)}$, since one can choose independent images successively with prescribed pairings and form values. At each step the linear pairing equations give an affine space of codimension at most ten. In the quadratic or Hermitian case its direction space contains a hyperbolic plane for large $a$. Indeed the radical dimension is bounded by ten and a nonsingular complement has unbounded dimension over the finite field. Prescribing the form value on each coset of that plane costs at most a factor $Q^2$, by translation inside the plane and representation of every required scalar there. The choices in the preceding span are negligible. This proves the count by [Witt's extension lemma](https://doi.org/10.1017/S1446788700032468), which also applies to degenerate subspaces of a nonsingular ambient space. For orthogonal groups in even characteristic take the even-dimensional model, using symplectic type for the odd-dimensional isomorphism. Linear type just uses independent tuples. Passing to the special or derived classical group costs at most a factor $O(Q^2)$ by the determinant and spinor-norm indices. Any single $k$-space contains at most $Q^{kl}$ tuples, proving (4).

For $2\le k<10$, (4) with $l=k$ exceeds the number of $(k-1)$-spaces for large $a$. Two members therefore share a $(k-1)$-space. A fixed member has at most $Q^{a+k}$ possible neighbors of this kind, by choosing a hyperplane in it and one extending vector. This is $m^{1/2+o(1)}$ or less.

For $k\ge10$, (4) gives $m\ge Q^{5a-O(1)}$. The simple classical group contains a nonidentity projective element with rank of $g-1$ at most two for a representative $g$. For example take a nonidentity determinant-one transvection on a hyperbolic summand of dimension two in a totally isotropic coordinate space and its inverse adjoint on the paired space, acting trivially elsewhere. This copy of $\mathrm{SL}_r(Q)$ on paired totally isotropic spaces of dimension $r\ge3$ lies in the derived isometry group by perfection; in linear type take an ordinary transvection. Some member moves under this element, and it meets its image in codimension at most two. The possible neighbors of such a member number at most $Q^{2k+2a}$, by choosing a codimension-two subspace inside it and two further vectors. Thus the subdegree is at most $m^{3/5+o(1)}$ under $T$. These pair bounds are sufficient after multiplying by $|H:T|$.

We can also allow the broader convention of a stabilizer contained strictly in the stabilizer of a subspace or of a quadratic form. The simple socle $T$ is transitive by normality and primitivity. If $m>Q^{10a}$, take the element of rank change at most two just constructed. Its $T$-class has size at most $Q^{4a}$ since a matrix of rank at most two is a product of an $a$-by-two and a two-by-$a$ matrix. For a point moved by the element, the orbit of the resulting ordered pair has size at most $m Q^{4a}$ under $T$. Otherwise project the $T$-set onto the indicated orbit of subspaces or forms. It has size $u\ge Q^{a/2-O(1)}$ by (4) or the quadratic form patch in §5. If the fibers have size $m/u>1$, a pair in one fiber has orbit size at most $m^2/u\le m^{2-1/20+o(1)}$ under $T$. Both bounds survive multiplication by $|H:T|$.

For complementary subspace pairs in linear type, write $u$ for the number of possible first components, equal to the number of possible second components by duality. If the projection to first components has fibers of size $v>1$, then $m=uv$ and $v\le u$. Two different members in one fiber give an ordered pair orbit of size at most $mv\le m^{3/2}$ under $T$. A singleton fiber reduces to a single subspace action. For unordered pairs of equal dimension, let $v$ count the partners of a fixed component. We have $m=uv/2$, $v\le u$, and two members sharing a component have orbit size at most $2mv=O(m^{3/2})$. There is always more than one partner, since for distinct equal-dimensional spaces $U,W$ a determinant-one transvection fixing $U$ can add a vector of $U\setminus W$ to one in $W\setminus U$.

## 5. Classical point actions and quadratic forms

For a classical orbit of one-spaces, fix a vector $x$ on one of them and a totally singular subspace $U$ of dimension at least ten in $x^\perp$, disjoint from the line of $x$. In the linear case just take a complementary subspace. This exists by the growing dimension and the Witt index of the ambient form. The lines $\langle x+u\rangle$ for $u\in U$ give an affine patch. In fact every map $x\mapsto x+u$ together with an arbitrary invertible linear action on $U$ defines an isometry of the span, which extends by Witt's lemma. Commutators of these extensions belong to the derived group and induce all the translations on the patch, since translations lie in the derived group of the full affine group in dimension at least two. Thus all its points belong to the required $T$-orbit.

By §2 some independent triple is projectively collinear in odd characteristic, or some independent quadruple lies in a projective plane in characteristic two. Once the first two or three points are specified, the last has at most $Q^2+Q+1=m^{o(1)}$ possibilities under $T$. For the parallelogram the first three span a plane when their directions are independent over the ambient field. If instead they are dependent over it, the entire quadruple is collinear and the same bound holds. Multiplying by $|H:T|$ again makes no difference.

Finally $\mathrm{Sp}_{a}(Q)$ in even characteristic has the standard actions on quadratic forms of either type with prescribed symplectic polar form $B$. Fix such a form $Q_0$. The other quadratic forms with this polar form are indexed by $v$ via
$$
                      Q_v(y)=Q_0(y)+B(y,v)^2.
$$
The action on the indices is affine with linear part the natural action. For a totally singular subspace $U$ for $Q_0$, the transvection $y\mapsto y+B(y,u)u$ for $u\in U$ carries $Q_0$ to $Q_u$ and fixes the indices' directions in $U$. Thus it acts by translation on the patch indexed by $U$. The patch is exponentially large in $a$ since the Witt index is at least $a/2-1$, so the outer index is again $m^{o(1)}$. The independent parallelogram of §2 has its fourth label determined by the first three under $T$, giving the last contradiction. This proves the claim.

## 6. The one-line case

For general nonzero algebraic numbers under the same height hypothesis, the only additional possibility for unbounded degree is a binomial. Indeed in the one-line case the equal-vector argument in §1 implies that all conjugate ratios are roots of unity. Then $\alpha^s\in\mathbb Q$ for some $s$. Over the cyclotomic field $\mathbb Q(\mu_s)$, the automorphisms on the roots act by translations in the $s$-th roots of unity. If the kernel fixing these roots of unity is nontrivial on $\Omega$, it has a transitive image by primitivity. This gives a transitive cyclic group of order $n$ of rotations, so the monic root polynomial is $X^n-\alpha^n$. Otherwise all conjugates lie in an abelian extension. A faithful transitive abelian permutation group is regular and, if primitive, has prime order. In odd prime degree complex conjugation must then fix every root, leaving at most two possible values since all ratios are real roots of unity. The binomial exception is necessary, as seen from $X^p-2$ at prime degrees.
