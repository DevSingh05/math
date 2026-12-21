# Integral vectors in the rational allocation space

This extends [Mahler.md](Mahler.md) to new root lists that need not themselves be Galois allocations.

Let $A,B$ give an unfair factorization, and use the normalization and orientation of [Mahler.md, §2](Mahler.md). Remove the maximal rational divisors from $A,B$ to get $H,K$. Set $N=HK$, a rational monic polynomial of constant term one. Let $\Omega$ index its distinct roots, with $n_\alpha$ their multiplicities. For each automorphism $\sigma$ of the splitting field, let $x_\sigma$ be the vector of multiplicities of the roots in $\sigma H$. Put
$$
 W=\operatorname{span}_{\mathbb Q}\{n,x_\sigma:\sigma\in G\},\qquad
 \Lambda=W\cap\mathbb Z^\Omega .
$$
We allow every integral vector in this rational span, even when obtaining it from the rows requires denominators.

**Proposed lemma.** For the first fractional index $f$ define
$$
 D(v)=\frac1f\sum_{\alpha\in\Omega}v_\alpha(\alpha^f-\alpha^{-f}).
$$
Then $D$ takes algebraic-integer values on $\Lambda$. Whenever $D(v)\ne0$,
$$
 \sum_{\alpha\in\Omega}|v_\alpha| h(\alpha)\ge \chi=\log\frac{1+\sqrt{17}}4.
 \tag{1}
$$

**Proof.** Write $U_v=\prod(1-z/\alpha)^{v_\alpha}$ and $V_v=\prod(1-\alpha z)^{v_\alpha}$ for integral $v$. On the generating rows the logarithms of these series agree below $f$, and the logarithm of $V_v$ has rational coefficients through $f$, by the normalization in Mahler §2 applied to both sides. These properties are linear in $v$, so they hold on all of $\Lambda$. Exponentiation restores the same conditions on $U_v,V_v$. The first possible discrepancy is $[z^f](U_v-V_v)=D(v)$, an algebraic integer since the powers in the products are integral and the roots are units. Also $\prod\alpha^{v_\alpha}$ is a root of unity, by clearing denominators in the row expression and using the constant and leading terms of all conjugate factors. Now (1) follows by repeating each root $|v_\alpha|$ times with the corresponding sign in Mahler §1. $\square$

## A consequence for blocks

Call two roots equivalent if their multiplicities in all the rows coincide, including $n$. For this paragraph suppose $N$ squarefree and the Galois action transitive on these equivalence classes, with $m$ classes. If the row space has dimension $m$, the class indicators all belong to $\Lambda$. At least one has nonzero $D$ since $D(x_1)=\lambda$ is fractional. By transitivity they all do. Their supports are disjoint, so
$$
 M(N)\ge e^{m\chi}.
$$
In particular $M(N)<e^{3\chi}=2.10\ldots$ is impossible here. Indeed $m=1$ would give constant rows, and with $m=2$ the rows of $H$ and $K$ are conjugate. In that case their discrepancies $\lambda,\mu$ are conjugate under a group with only two row choices, making $\lambda\mu$ rational despite $0<|\lambda\mu|<1$.

This applies in particular if $N$ is irreducible and the action on the classes is doubly transitive. To verify spanning in that case, form the matrix of all conjugate rows with one representative per class. Each row has the same number $r$ of ones, with $0<r<m$. The Gram matrix of the columns, divided by the number of rows, has diagonal $r/m$ and off-diagonal $r(r-1)/(m(m-1))$. Its positive definiteness gives full rank.

More generally the same bound works for **any** $m$ vectors $v_i\in\Lambda$ with $D(v_i)\ne0$ and $\sum_i|v_{i,\alpha}|\le n_\alpha$ in every coordinate, by summing (1).
