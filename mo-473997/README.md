# Frankl's conjecture for infinite lattices with the descending chain condition

> **Priority.** A counterexample to the statement for lattices without infinite descending
> chains was given before us: a Lean 4 disproof by the GitHub user MBMMurad, using a
> different lattice built from iterated power sets, was merged into the Left to Solve
> project on 29 November 2026 ([file](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-473997.lean)). We learned of it on 6 December 2026, after publishing this note on 5 December; our first version did not mention it.
> What this note adds is Theorem A (the statement is true at regular cardinals) and a
> second, different counterexample at ℵ_ω.

A partial answer to [MathOverflow question 473997](https://mathoverflow.net/questions/473997)
(Evan Bailey, June 2024, no answers).

Frankl's union-closed sets conjecture is equivalent to: in every finite lattice $L$ with more
than one element there is a nonempty meet-irreducible ideal $I$ with $|I|\le|L\setminus I|$.
Here "ideal" means a nonempty down-set closed under finite joins, and an ideal is
meet-irreducible if it is not the intersection of two strictly larger ideals.

**Question, statement (2).** Does the same hold for every lattice $L$ with the descending
chain condition (DCC)? The asker notes that the known infinite counterexamples to statements
of this kind all contain an infinite descending chain.

**Answer.** It depends on the cardinality of $L$.

- **Theorem A.** If $L$ is an infinite DCC lattice and $|L|$ is a regular cardinal (for
  instance $L$ countable, or $|L|=\aleph_1$), then (2) holds for $L$.
- **Theorem B.** There is a DCC lattice of size $\aleph_\omega$ in which every nonempty
  meet-irreducible ideal $I$ has $|I|=\aleph_\omega>|L\setminus I|$. So (2) is false. The
  same construction works for every singular cardinal of countable cofinality.

So an infinite counterexample needs no descending chain, but it must have singular size.
Not settled here: singular cardinals of uncountable cofinality, and the asker's statement
(3) about chains of meet-irreducible ideals (the lattice of Theorem B satisfies (3), see the
last section). Finite $L$ is Frankl's conjecture itself.

Throughout, $\downarrow$ and $\uparrow$ denote down-sets and up-sets. A DCC lattice has a
least element $0$, and every nonzero element lies above an atom.

## Theorem A: regular cardinals

**Lemma 1.** Let $J_0$ be an ideal of a lattice and $x\notin J_0$. Then there is an ideal
$I\supseteq J_0$ that is maximal among ideals not containing $x$, and every such $I$ is
meet-irreducible.

*Proof.* Unions of chains of ideals are ideals, so Zorn's lemma gives $I$. If
$I=J_1\cap J_2$ with both $J_i$ strictly larger, then both contain $x$ by maximality, so
$x\in I$. $\square$

**Theorem A, slightly more generally.** Let $L$ be a DCC lattice with $|L|=\kappa$ infinite,
and suppose some atom $a$ has $|{\uparrow}a|=\kappa$ or $|{\uparrow}a|<\operatorname{cf}\kappa$.
Then there is a proper meet-irreducible ideal $I$ with $|L\setminus I|=\kappa$, and hence
$|I|\le|L\setminus I|$. For regular $\kappa$ the hypothesis holds for every atom.

*Proof.*

*Case 1: $|{\uparrow}a|=\kappa$.* Apply Lemma 1 with $J_0=\{0\}$ and $x=a$. The ideal $I$ is
a down-set that misses $a$, so it misses ${\uparrow}a$.

*Case 2: $|{\uparrow}a|<\operatorname{cf}\kappa$.* Put $P={\uparrow}a$, a sublattice with
least element $a$, and $\varphi(z)=z\vee a$ for $z\in L$.

- The fibres $\varphi^{-1}(w)$, $w\in P$, partition $L$ into fewer than
  $\operatorname{cf}\kappa$ pieces, so some fibre $\varphi^{-1}(w)$ has size $\kappa$. Since
  $\varphi^{-1}(a)=\{0,a\}$, we have $w\ne a$.
- By Lemma 1 inside $P$ (with $J_0=\{a\}$), take an ideal $R$ of $P$ maximal with
  $w\notin R$. Put $I={\downarrow}R$, the down-set of $R$ in $L$. It is an ideal of $L$, and
  $I\cap P=R$.
- $I$ is meet-irreducible in $L$. Suppose $I=J_1\cap J_2$. Both $J_i$ contain $a$, so
  $J_i\cap P$ are ideals of $P$ with intersection $R$. As $R$ is meet-irreducible in $P$,
  say $J_1\cap P=R$. Every $z\in J_1$ satisfies $z\le z\vee a\in J_1\cap P=R$, so
  $J_1\subseteq{\downarrow}R=I$.
- If $z\vee a=w$ and $z\in I$, then $z\le r$ for some $r\in R$, so $w=z\vee a\le r$ and
  $w\in R$, which is false. So $L\setminus I\supseteq\varphi^{-1}(w)$ has size $\kappa$.
  $\blacksquare$

## Theorem B: a counterexample of size $\aleph_\omega$

**The tree.** Let $T$ be a rooted tree with these properties, where $T_n$ is the set of nodes
of depth $n$ and the root has depth $0$:

1. $|T|=\kappa$ and $|T_n|<\kappa$ for every $n$;
2. $T$ has no infinite branch;
3. below every node other than the root, the tree has finite height.

For $\kappa=\aleph_\omega$ one can take: the root has children $c_1,c_2,\dots$; below $c_k$
hangs a path of $k$ nodes starting at $c_k$, and the last node of the path has $\aleph_k$
children, which are leaves. Then $|T_n|\le\aleph_{n-1}$ for $n\ge1$. (Property 1 forces
$\operatorname{cf}\kappa=\omega$, and with property 2 it forces $\kappa$ to be uncountable. For
another singular $\kappa$ of countable cofinality, use infinite cardinals
$\lambda_k<\kappa$ with supremum $\kappa$ in place of $\aleph_k$.)

For a node $x$ of depth $m$ and $n\le m$, write $\operatorname{anc}_n(x)$ for its ancestor of
depth $n$, and for $B\subseteq T_n$ write $D(B)$ for the set of all nodes at depth $\ge n$
with depth-$n$ ancestor in $B$.

**The lattice.** $L=\{0\}\cup\{(n,F): n\ge0,\ F\text{ a nonempty finite subset of }T_n\}$,
with $0$ least and

$$(m,G)\le(n,F)\iff n\le m\ \text{ and }\ \operatorname{anc}_n(G)\subseteq F.$$

This is a partial order of size $\kappa$. For $n\le m$:

- $(n,F)\vee(m,G)=(n,\ F\cup\operatorname{anc}_n(G))$. An upper bound $(l,H)$ has $l\le n$
  and $H\supseteq\operatorname{anc}_l(F)\cup\operatorname{anc}_l(G)$, which says exactly
  that it lies above this element.
- $(n,F)\wedge(m,G)=(m,G_0)$ with $G_0=\{x\in G:\operatorname{anc}_n(x)\in F\}$, or $0$ if
  $G_0$ is empty. A lower bound $(l,H)$ has $l\ge m$, $\operatorname{anc}_m(H)\subseteq G$
  and $\operatorname{anc}_n(H)\subseteq F$, which says $\operatorname{anc}_m(H)\subseteq G_0$.

So $L$ is a lattice. **DCC:** along a strictly descending chain the depth never decreases,
and at a fixed depth the sets strictly shrink, so the depth is unbounded. Each node in a
later set has its ancestor in each earlier set, and the sets are finite, so König's lemma,
applied to these finite sets, gives an infinite branch of $T$, contradicting property 2.

**The ideals.** Let $I\ne\{0\}$ be an ideal and $S_n$ the union of all $F$ with $(n,F)\in I$.
At a fixed depth, $I$ is closed under unions and nonempty subsets, so $(n,F)\in I$ exactly
when $F\subseteq S_n$. Moreover:

- if $x\in S_n$ then every descendant of $x$ is in the corresponding $S_m$, because
  $(m,\{z\})\le(n,\{x\})$ for a descendant $z$;
- if $x\in S_m$, $n<m$ and $S_n\ne\emptyset$, then $\operatorname{anc}_n(x)\in S_n$, because
  $(n,\{y\})\vee(m,\{x\})=(n,\{y,\operatorname{anc}_n(x)\})$.

Let $n$ be the least depth with $S_n\ne\emptyset$ and $B=S_n$. The two facts give
$\bigcup_m S_m=D(B)$. Conversely, for any $n$ and nonempty $B\subseteq T_n$,

$$I(n,B)=\{0\}\cup\{(m,F): F\subseteq D(B)\}$$

is an ideal. So the ideals other than $\{0\}$ are exactly the $I(n,B)$, and
$I(n,B)\subseteq I(n',B')$ iff $D(B)\subseteq D(B')$. The ideal $I(0,\{\text{root}\})$ is
$L$ itself.

**Meet-irreducible ideals are huge.** Let $I$ be a nonempty meet-irreducible ideal.

- $I\ne L$ may be assumed, since $I=L$ fails $|I|\le|L\setminus I|$ anyway.
- $I\ne\{0\}$: take two nodes $u\ne v$ of depth 1; then $\{0\}=I(1,\{u\})\cap I(1,\{v\})$.
- So $I=I(n,B)$ with $n\ge1$. If two nodes $u\ne v$ of $T_n$ were missing from $B$, then
  $I(n,B)=I(n,B\cup\{u\})\cap I(n,B\cup\{v\})$ with both strictly larger. Hence at most one
  node $A\in T_n$ is missing from $B$.

If no node is missing ($B=T_n$), every element outside $I$ has depth less than $n$; put
$h=0$. Otherwise $(m,F)\notin I$ forces $m<n$, or $F$ to contain $A$ or a node below $A$,
and below $A$ the tree has finite height $h$ (property 3). In both cases every element
outside $I$ has depth at most $n+h$:

$$|L\setminus I|\le\bigl|\{(m,F): m\le n+h\}\bigr|<\kappa$$

by property 1, since finitely many levels are involved. Therefore $|I|=\kappa>|L\setminus I|$ for every nonempty meet-irreducible
ideal, and (2) fails for $L$. $\blacksquare$

This is consistent with Theorem A: every atom $a=(m,\{x\})$ of $L$ has
$\aleph_0\le|{\uparrow}a|<\kappa$.

## What this does not settle

- **Statement (3)** asks for a chain $C$ of nonempty meet-irreducible ideals with
  $|\bigwedge C|\le|L\setminus\bigwedge C|$. The lattice above satisfies it: choose leaves
  $A_1,A_2,\dots$ of strictly increasing depths $n_1<n_2<\cdots$, each with a sibling. The
  ideals $I(n_i,T_{n_i}\setminus\{A_i\})$ decrease, and their intersection is $\{0\}$.
  Each is meet-irreducible: a strictly larger ideal either contains $(n_i,\{A_i\})$, or is
  $I(n',B')$ with $n'<n_i$ and $\operatorname{anc}_{n'}(A_i)\notin B'$, which is impossible
  because the sibling of $A_i$ has the same ancestors and lies in the ideal. So any two
  strictly larger ideals both contain $(n_i,\{A_i\})$. Hence (3) remains open.
- **Singular cardinals of uncountable cofinality.** Theorem A does not cover them, and the
  construction of Theorem B uses the depths $0,1,2,\dots$ in an essential way.

## Prior work checked

The question has no answers; its three comments discuss only the formulation. The two posts
it links ([MO 230270](https://mathoverflow.net/questions/230270),
[Math.SE 4107126](https://math.stackexchange.com/questions/4107126)) give counterexamples
with infinite descending chains. Colbert, [arXiv:2412.18740](https://arxiv.org/abs/2412.18740),
treats union-closed families with chain conditions, not general lattices or this cardinality
question. We found nothing on the DCC lattice version.

## Check

`check.py` builds the lattice for 299 random finite trees and confirms by brute force that it
is a lattice with the join and meet above, and that every meet-irreducible element other than
the top misses at most one node of its level. This guards the construction against slips;
the infinite statements rest on the proofs above.

    python3 check.py
