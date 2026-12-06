# Matrices with a symmetric power: the largest dimension is n² − n + 1

> **Priority.** The conjecture itself (the maximum is n² − n + 1 and is attained at k = n)
> was proved before us: a Lean 4 proof by the GitHub user ignacio-rocco was merged into the
> Left to Solve project on 2 December 2026 ([file](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-309660.lean)). We learned of it on 6 December 2026, after publishing this note on 5 December; our first version did not mention it.
> What this note adds is the exact set of k attaining the maximum (all k ≥ n, and only those
> when n ≥ 3), and a written proof.

An answer to [MathOverflow question 309660](https://mathoverflow.net/questions/309660)
(loup blanc, 2018, score 11, no answers).

**Setup.** Fix $n\ge2$ and let $S_n\subset M_n(\mathbb R)$ be the symmetric matrices. Put

$$Y_k=\{A\in M_n(\mathbb R):A^k\in S_n\},\qquad d_k=\dim Y_k,$$

the dimension of this real algebraic set.

**Conjecture (loup blanc).** The maximum of $d_k$ is $n^2-n+1$, and it is reached for $k=n$.
The asker checked $n=2,3,4$ with Gröbner bases (over $\mathbb C$, for the values of $k$
tried).

**Answer: true.**

> **Theorem.** For every $n\ge2$ and $k\ge1$, $d_k\le n^2-n+1$, with equality for every
> $k\ge n$. For $n\ge3$, equality holds only for $k\ge n$.

(For $n=2$ every $d_k$ equals $3$, including the symmetric matrices themselves at $k=1$.)

## Upper bound

**Step 1 (structure).** Let $A^k=S$ be symmetric, with distinct eigenvalues
$\mu_1,\dots,\mu_r$ and eigenspaces $E_1,\dots,E_r$ of dimensions $m_1,\dots,m_r$. The $E_j$
are mutually orthogonal and span $\mathbb R^n$. Since $A$ commutes with $S=A^k$, it preserves
each $E_j$, and $B_j=A|_{E_j}$ satisfies $B_j^k=\mu_j\cdot\mathrm{id}$. Conversely, an
orthogonal decomposition $\mathbb R^n=\bigoplus E_j$ together with operators $B_j$ on $E_j$
whose $k$-th powers are real scalars gives a matrix with symmetric $k$-th power.

So $Y_k$ is the union, over the finitely many compositions $(m_1,\dots,m_r)$ of $n$, of the
images of the semialgebraic sets

$$\{\text{orthogonal decompositions of type }(m_j)\}\times\prod_j W_{m_j},\qquad
W_m=\{B\in M_m(\mathbb R):B^k\text{ is a scalar matrix}\}.$$

A semialgebraic image has dimension at most that of its source, so it suffices to bound the
sources.

**Step 2 (decompositions).** Orthogonal decompositions of type $(m_j)$ form the flag
manifold $O(n)/\prod_jO(m_j)$, of dimension $\tfrac12\bigl(n^2-\sum_jm_j^2\bigr)$.

**Step 3 (blocks).** $\dim W_m\le m^2-m+1$. The real dimension is at most the dimension of
the complex set $\{B\in M_m(\mathbb C):B^k=\mu I\text{ for some }\mu\}$. Fibre it over
$\mu$.

- For $\mu\ne0$, $B$ is diagonalizable with eigenvalues among the $k$ roots of $\mu$. So the
  fibre is a finite union of similarity classes, and a similarity class in $M_m$ has
  dimension at most $m^2-m$, because every centralizer has dimension at least $m$.
- For $\mu=0$, the fibre lies in the nilpotent cone, of dimension $m^2-m$.

Adding the one parameter $\mu$ gives $m^2-m+1$.

**Step 4 (count).** The source for the composition $(m_1,\dots,m_r)$ has dimension at most

$$\frac{n^2-\sum m_j^2}{2}+\sum_j(m_j^2-m_j+1)=\frac{n^2}{2}-n+r+\frac{\sum m_j^2}{2}.$$

This is at most $n^2-n+1$ exactly when $n^2-\sum m_j^2\ge2(r-1)$. And indeed

$$n^2-\sum_jm_j^2=2\sum_{i<j}m_im_j\ \ge\ r(r-1)\ \ge\ 2(r-1)\qquad(r\ge2),$$

while for $r=1$ both sides are $0$. Hence $d_k\le n^2-n+1$. $\blacksquare$

## Equality for k ≥ n

Choose $n$ distinct $k$-th roots of unity forming a set closed under complex conjugation:

- $n$ odd: $1$ and $(n-1)/2$ conjugate pairs;
- $n$ even, $k>n$: $n/2$ conjugate pairs;
- $n$ even, $k=n$: $1$, $-1$ and $(n-2)/2$ conjugate pairs.

In each case $k\ge n$ provides enough roots. Let $D$ be a real matrix with this spectrum.
Then

$$\{\,t\,gDg^{-1}:g\in GL_n(\mathbb R),\ t>0\,\}\subseteq Y_k,$$

since the $k$-th power of each element is $t^kI$. The similarity class of $D$ has dimension
$n^2-n$, because $D$ has $n$ distinct eigenvalues and so its centralizer has dimension $n$,
and $t$ changes the spectrum, which adds one. So $d_k\ge n^2-n+1$. This is the asker's set
$Z_n$ of matrices with scalar $n$-th power, for general $k$. $\blacksquare$

## No equality for k < n when n ≥ 3

In Step 4, for $r\ge2$ equality needs $\sum_{i<j}m_im_j=\binom r2$ and $r(r-1)=2(r-1)$, that
is $r=2$ and $m_1=m_2=1$, so $n=2$. For $n\ge3$ the maximum can therefore only come from
$r=1$, where $A^k$ is scalar, and then Step 3 must be sharp for $m=n$: some similarity class
in the fibre must have dimension $n^2-n$. For $\mu\ne0$ that means $n$ distinct eigenvalues
among the $k$ roots of $\mu$, so $k\ge n$. For $\mu=0$ the fibre has no extra parameter and
dimension at most $n^2-n$. Hence $d_k<n^2-n+1$ for $k<n$. $\blacksquare$

## Remarks

- The real and complex questions the commenters raised do not interfere: the upper bound
  uses the complex dimension only as a bound for real points, and the lower bound is an
  explicit real family.

## Prior work checked

The question has no answers; its four comments discuss only real versus complex dimension.
There are no linked questions. Web searches for the statement and for the dimension
$n^2-n+1$ of matrices with a symmetric power found nothing.
