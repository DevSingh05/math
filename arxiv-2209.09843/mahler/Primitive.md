# Restrictions for an irreducible attainable-sum polynomial

Let $C=AB$ be an unfair factorization as in [Mahler.md](Mahler.md), and assume $C$ is irreducible over $\mathbb Q$ of degree $n$. We give necessary conditions including an obstruction for primitive solvable Galois groups. They do not cover arbitrary primitive groups.

Use $G$ for the Galois group on the roots, $I$ for the roots allocated to $A$, $r=|I|$ and $f<g$ for the two first fractional indices after orientation. In particular $0<r<n$ and $2r\ne n$ by the full totals at the factor degrees. Write $a=A_f$, $b=B_f=1-a$ as in Mahler §2.

## 1. First coefficients and movement

There are no nonconstant rational divisors of either factor. The product of the conjugates of $A$ over the full Galois group is $C^{|G|r/n}$ by transitivity. Below the first fractional coefficient this gives the power series equality $A=C^{r/n}$ there, since all coefficients in this range are fixed. A first positive coefficient of $C$ in this range would therefore give $r/n$ in $A$, impossible. Hence the first nonconstant term of $C$ has exponent $f$, and that of $C^*$ has exponent $g$ by the same reasoning. In particular the roots in $I$ have zero power sums through $g-1$, and their inverses through $f-1$. Also
$$
 \mathbb E_\sigma \sigma a=r/n.
$$

Write $T=\log M(C)$ and $\chi=\log((1+\sqrt{17})/4)$. All roots have height $T/n$. By [Saturation.md](Saturation.md), for the rational span $W$ of $1$ and the indicators $x_{\sigma}=1_{\sigma I}$ and $\Lambda=W\cap\mathbb Z^n$, the map
$$
 D(v)=-\frac1f\sum_{C(\alpha)=0}v_\alpha\alpha^{-f}
$$
takes algebraic-integer values on $\Lambda$. It is Galois equivariant with $D(x_\sigma)=\sigma a$ and $D(1)=1$. Every $v\in\Lambda$ with $D(v)\ne0$ satisfies
$$
 \sum_\alpha |v_\alpha|\ge q=\frac{n\chi}{T}\ge\frac{2n\chi}{\log(n+1)}. \tag{1}
$$
The last relation uses $M(C)\le\sqrt{C(1)}$ by the quadratic mean.

For two distinct allocation rows $x,y$ their Hamming distance $d$ is in $[q,n-q]$. For the lower bound use the single exchange criterion of Mahler §4 after transporting one row to the original by the Galois group. For the upper bound apply (1) to $x+y-1$. Its image is nonzero because its Galois average is $2r/n-1\ne0$.

If $G$ acts primitively on the roots, each nonidentity group element must therefore move at least $q$ roots. Indeed equality of the two columns of the complete row matrix is a $G$-invariant equivalence relation. There is more than one class since the allocation is nonconstant. Primitivity therefore makes the columns pairwise distinct. Thus every nonidentity element moves at least one row and consequently at least $q$ of its positions.

## 2. Prime power degree

If a prime $p$ has a transitive $p$-subgroup $P$ of $G$, then the reduction
$$
 D:\Lambda/p\Lambda\longrightarrow \mathcal O_L/p\mathcal O_L
$$
is injective, where $L$ is the splitting field. Indeed, $\Lambda/p\Lambda$ embeds in $\mathbb F_p^n$ since $\Lambda$ is saturated. A nonzero kernel would contain a nonzero fixed vector of $P$, by counting its orbits modulo $p$. Such a vector is constant by transitivity, impossible since $D(1)=1$. In particular $D$ is injective on $W$ by clearing denominators and removing common powers of $p$. Every nonzero integral vector of $W$ satisfies (1). The stabilizers of $a$ and $I$ agree, so the entire coefficient field equals $\mathbb Q(a)$.

This applies to every $n=p^s$. A Sylow $p$-subgroup of a point stabilizer is contained in a Sylow $p$-subgroup of $G$, whose orbit of that point then has size $n$ by the index of the stabilizer.

In this situation $p$ divides $r$. Suppose otherwise. The orthogonal complement modulo $p$ of the span of all rows $1_{\sigma I}$ is $P$-invariant. If nonzero it contains the constant vector, contradicting $p\nmid r$. Thus the row space would be full over $\mathbb Q$. But all the corresponding sums of the roots vanish since $g>1$.

## 3. A regular elementary abelian subgroup

Suppose $G$ contains the translations of $V=\mathbb F_p^s$ acting regularly on the roots. This includes all primitive solvable actions. Indeed a minimal nontrivial normal subgroup of a finite solvable group is elementary abelian, its orbits must give just one block by primitivity, and an abelian transitive group acts regularly in a faithful action.

Index the roots by $V$. For a linear form $\ell\in V^*$, call it present if the character $x\mapsto\exp(2\pi i\ell(x)/p)$ has a nonzero coefficient in the finite Fourier expansion of at least one row. The Fourier support of the row space consists of zero and all these forms. It is a union of whole lines since each row is rational. It is nontrivial since the rows are nonconstant. By taking translates of a row and averaging them against a character, each present character belongs to the complexification of $W$.

If a $k$-dimensional subspace of forms is entirely present, each coset indicator of its annihilator belongs to $W$ by Fourier inversion. Indeed the indicator is rational, and a rational vector in the complexification of a rational subspace belongs to the original subspace. The $p^k$ such cosets partition $V$, so (1) gives
$$
 M(C)\ge e^{p^k\chi},\qquad
 p^k\le \frac{\log(n+1)}{2\chi}. \tag{2}
$$
In particular $p\le\log(n+1)/(2\chi)$ and no full space of forms can be present. Conversely if all nonzero forms in some $k$-space are absent, every row has equal cardinalities on all these cosets by Fourier inversion, hence $p^k\mid r$.

There is a stronger necessary condition for $p=2$. In that case $r\ne n/2$, so the centered row $u=1_I-r/n$ has Fourier support containing a punctured plane. Indeed the identity
$$
 u^2=(1-2r/n)u+(r/n)(1-r/n)
$$
shows that each nonzero frequency in the support is a sum of two others there. They are nonzero and distinct since the characteristic is two, and together with their sum constitute all three nonzero vectors of a plane. Thus (2) applies with $p^k=4$.

Finally in a primitive action every nonzero translation acts nontrivially on at least one present character, since otherwise it would fix all rows. Hence at residue characteristic $p$ no nonidentity translation belongs to a finite inertia group. Indeed it would cyclically permute all $p$ cosets associated with a suitable present line. The $D$-values of the coset indicators are integral, conjugate under this cycle and sum to one, impossible if they all coincide modulo a prime over $p$.
