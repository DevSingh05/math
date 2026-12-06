# A lower bound for the volumes of the partition polytopes of random Vandermonde matrices

> **Priority.** The main bound here, $K_\rho\ge\tau^{-1/2}$ by Vaaler's theorem and the
> spanning-tree count, and the observation that the constant 6 in the post cannot be right,
> were posted before us by the GitHub user lozeio on 1 December 2026, as a note on the
> [Left to Solve problem page](https://lefttosolve.com/p/mo-59634). We learned of it on
> 6 December 2026, after publishing this note on 5 December; our first version did not
> mention it. This note is an independent derivation; it is not the first.

An answer to [MathOverflow question 59634](https://mathoverflow.net/questions/59634)
(asked in 2011, score 11, no answers).

**Setup.** Let $\rho=\{B_1,\dots,B_k\}$ be a partition of $\{1,\dots,n\}$ into $k$ blocks.
Consider the equations

$$E_i:\quad\sum_{j\in B_i}x_{j-1}=\sum_{j\in B_i}x_j\qquad(i=1,\dots,k),\qquad 0\le x_j\le1,$$

with indices taken mod $n$. The solutions have $n+1-k$ free variables, and $K_\rho$ is the
volume of the solution set measured in those free variables. For example
$\rho=\{\{1,3\},\{2,4\}\}$ gives $K_\rho=2/3$. These numbers are the expansion coefficients
of the moments of random Vandermonde matrices (Ryan and Debbah; Tucci and Whiting,
[arXiv:1010.0624](https://arxiv.org/abs/1010.0624)).

**Question.** Is there a lower bound for $K_\rho$ in terms of $n$ and $k$?

**Answer: yes.**

> **Theorem.** Let $G_\rho$ be the multigraph whose vertices are the blocks of $\rho$ and
> which has, for each $j$ mod $n$, an edge joining the block of $j$ to the block of $j+1$.
> Let $\tau(G_\rho)$ be its number of spanning trees, and let $n_1\le\dots\le n_k$ be the
> block sizes. Then
>
> $$K_\rho\ \ge\ \frac1{\sqrt{\tau(G_\rho)}}\ \ge\ \prod_{j=1}^{k-1}\frac1{\sqrt{2n_j}}\ \ge\ \left(\frac{k-1}{2n}\right)^{\frac{k-1}{2}}.$$

Two remarks on the conjectures in the literature.

- The bound conjectured in the MathOverflow post, $K_\rho\ge[6(k-1)/(\pi n)]^{(k-1)/2}$, is
  false as written: the post's own example has $K_\rho=2/3<\sqrt{6/(4\pi)}\approx0.691$.
  The constant 6 is presumably a slip for 3. The published form (Tucci and Whiting,
  eq. (37)) is $[3(k-1)/(\pi n)]^{(k-1)/2}$, derived for large blocks from their
  Conjecture 1: $K_\rho\ge\prod_{j<k}g^{(2n_j)}(0)$, where $g^{(m)}(0)\approx\sqrt{6/(\pi m)}$
  is the density at $0$ of a sum of $m$ uniform variables on $[-\tfrac12,\tfrac12]$.
- The theorem has the conjectured shape with the constant $3/\pi\approx0.955$ replaced by
  $1/2$. It does **not** prove Conjecture 1 with its sharp constant; that remains open.

## Proof

**Step 1 (flows).** The variable $x_j$ occurs in exactly two equations: on the right of
$E_i$ for the block containing $j$, and on the left of $E_{i'}$ for the block containing
$j+1$. (If the two blocks are equal it cancels.) Orient the edge $e_j$ of $G_\rho$ from the
block of $j$ to the block of $j+1$. Then $E_i$ says that the flow into the vertex $B_i$
equals the flow out of it. So the solution space $V\subseteq\mathbb R^n$ is the space of
circulations of $G_\rho$. The graph is connected, since $e_1,\dots,e_n$ is a closed walk
through all blocks, so $\dim V=n-k+1$.

**Step 2 (the volume is lattice-normalised).** Let $F=V\cap\mathbb Z^n$ be the lattice of
integer circulations. A set of free variables is the complement of a spanning tree $T$, and
each tree variable is an integer combination of the free ones (the fundamental cycles of $T$
have coefficients $0,\pm1$). So the projection to the free coordinates is a linear bijection
from $V$ to $\mathbb R^{n-k+1}$ that maps $F$ onto $\mathbb Z^{n-k+1}$. Therefore

$$K_\rho=\frac{\operatorname{vol}\bigl(V\cap[0,1]^n\bigr)}{\det F},$$

where the volume is the Euclidean $(n-k+1)$-dimensional volume in $V$ and $\det F$ is the
covolume of $F$ in $V$. In particular $K_\rho$ does not depend on the choice of free
variables.

**Step 3 (the lattice).** $\det F=\sqrt{\tau(G_\rho)}$. This is the classical fact that the
lattice of integer flows of a connected graph has determinant equal to the number of
spanning trees (Bacher, de la Harpe and Nagnibeda, *The lattice of integral flows and the
lattice of integral cuts on a finite graph*, Bull. Soc. Math. France 125 (1997)); here
"determinant" is the Gram determinant, the square of the covolume. Loops do not affect
$\tau$ and contribute a free coordinate each.

**Step 4 (the section).** The point $(\tfrac12,\dots,\tfrac12)$ lies in $V$, because every
block $B_i$ has $|B_i|$ edges in and $|B_i|$ edges out. So $V\cap[0,1]^n$ is a section of
the unit cube by a subspace through its centre. By Vaaler's theorem (*A geometric inequality
with applications to linear forms*, Pacific J. Math. 83 (1979)), every central section of
the unit cube has volume at least 1. With Steps 2 and 3,

$$K_\rho\ \ge\ \tau(G_\rho)^{-1/2}.$$

**Step 5 (counting trees).** Fix a vertex $w$ and let $d_v$ be the number of non-loop edges
at $v$. Orient each spanning tree towards $w$ and send it to the choice, for each $v\ne w$,
of the tree edge leaving $v$. This map is injective, so $\tau\le\prod_{v\ne w}d_v$. Each
$j\in B_v$ contributes at most the two edges $e_{j-1},e_j$ at $v$, so $d_v\le2|B_v|$. Taking
$w$ to be a largest block,

$$\tau(G_\rho)\le\prod_{j=1}^{k-1}2n_j\le\left(\frac{2(n_1+\dots+n_{k-1})}{k-1}\right)^{k-1}\le\left(\frac{2n}{k-1}\right)^{k-1}$$

by the inequality of arithmetic and geometric means. $\blacksquare$

## A consequence

Let $m_n=\sum_{\rho}K_\rho$, the $n$-th asymptotic moment, and $B_n$ the $n$-th Bell number.
Tucci and Whiting (Theorem 9) derive

$$\lim_{n\to\infty}\left(\frac{m_n}{B_n}\right)^{1/n}=1$$

from their Conjecture 1. Their argument uses the conjecture only through the bound
$K_\rho\ge L(k,n)=[3(k-1)/(\pi n)]^{(k-1)/2}$, and it goes through unchanged with
$L(k,n)=[(k-1)/(2n)]^{(k-1)/2}$: by Harper's theorem the number of partitions with
$J_n\sim n/(e\log n)$ blocks is of order $B_n/\sigma_n$, and
$L(J_n,n)^{1/n}\to1$. So the limit holds unconditionally. We have not written this out
beyond following their proof with the new constant.

## Examples

| $\rho$ | $G_\rho$ | $K_\rho$ | $\tau^{-1/2}$ |
|---|---|---|---|
| $\{\{1,3\},\{2,4\}\}$ | 2 vertices, 4 parallel edges | $2/3$ | $1/2$ |
| $\{\text{odds},\text{evens}\}$, $n=6$ | 2 vertices, 6 parallel edges | $11/20$ | $0.408$ |
| $\{\{1,4\},\{2,5\},\{3,6\}\}$ | doubled triangle | $1/2$ | $12^{-1/2}\approx0.289$ |

## Prior work checked

The question has no answers or comments. The source paper states Conjecture 1 as open,
proved for 2 and 3 blocks; the follow-up
[arXiv:1202.3184](https://arxiv.org/abs/1202.3184) does not return to it. Web searches for
the conjecture together with Vaaler's theorem, cube slicing or spanning trees found nothing.
We did not go through every paper citing Tucci and Whiting, so a later proof could exist.

## Check

`check.py` enumerates every partition of $\{1,\dots,n\}$ for $n\le7$, counts spanning trees,
estimates $K_\rho$ by Monte Carlo and compares. No violation; the smallest value of
$K_\rho\sqrt{\tau}$ seen is about 1.33. It also prints the exact values for
$\{\text{odds},\text{evens}\}$ against the bound stated in the post. The check is numerical;
the theorem rests on the proof above and the two cited theorems.

    python3 check.py        # needs numpy
