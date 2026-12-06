# Unfragmented sets stay unfragmented when an element is added

> **Priority.** This was proved before us, by the same observation that fragmented sets are
> closed under taking subsets: a Lean 4 proof by the GitHub user rexmhall09 was merged into
> the Left to Solve project on 28 November 2026 ([file](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-488756.lean)). We learned of it on 6 December 2026, after publishing this note on 5 December; our first version did not mention it.
> What follows is an independent written proof; it is not the first.

An answer to [MathOverflow question 488756](https://mathoverflow.net/questions/488756)
(Yu-Fu Shen, March 2025, no answers).

**Setup.** A set $A$ has $k$ elements $a_1,\dots,a_k$. Every pair has a weight
$b_{ij}=b_{ji}=a_i\otimes a_j$, and the weights can be compared with each other. Run this
process:

1. Sort the $k(k-1)/2$ weights and take the $k-1$ smallest. They carry $2k-2$ indices.
2. Let $s$ be the index that occurs most often. If $s$ occurs $k-1$ times, remove $a_s$ and
   start again with the remaining $k-1$ elements. Otherwise stop.

$A$ is called **fragmented** if the process removes every element, and **unfragmented**
otherwise.

**Conjecture (Shen).** If $A$ is unfragmented, then $A\cup\{x\}$ is unfragmented for every
new element $x$, whatever its weights to the old elements are.

**Answer: true.** Equivalently, every subset of a fragmented set is fragmented. The proof
is short and elementary.

We assume first that the weights are pairwise distinct, so that "the $k-1$ smallest" is well
defined. Ties are treated at the end. A single remaining element has no weights; we count it
as removed. (If the process is instead taken to stop there, no set is ever fragmented and
the conjecture holds trivially.)

## Proof

Think of the elements as vertices of a complete graph with the weights on the edges. For a
vertex $s$ of a vertex set $S$, the *star* at $s$ is the set of edges from $s$ to the other
vertices of $S$.

**Step 1 (what a removal means).** Let $|S|=m\ge 2$. The index $s$ occurs $m-1$ times among
the $m-1$ smallest edges exactly when every one of those edges contains $s$. There are only
$m-1$ edges at $s$, so this happens exactly when the $m-1$ smallest edges are the star at
$s$. In other words:

> $P(S,s)$: every edge of $S$ at $s$ is smaller than every edge of $S$ not at $s$.

So the process removes $s$ from $S$ exactly when $P(S,s)$ holds.

**Step 2 ($P$ passes to subsets).** If $P(S,s)$ holds and $s\in T\subseteq S$, then
$P(T,s)$ holds: both sides of the comparison only lose edges.

**Step 3 (the removed vertex is forced).** For $m\ge3$ at most one $s$ satisfies $P(S,s)$.
If $s\ne t$ both did, the $m-1\ge2$ smallest edges would all contain both $s$ and $t$, but
only one edge does. For $m=2$ either vertex may be removed, and both choices leave a single
element.

**Step 4.** Suppose $A'=A\cup\{x\}$ is fragmented, and let $v_1,v_2,\dots,v_{k+1}$ be the
order in which its elements are removed. Put $T_i=\{v_i,\dots,v_{k+1}\}$. By Step 1,
$P(T_i,v_i)$ holds whenever $|T_i|\ge2$.

Delete $x$ from this order to get $w_1,\dots,w_k$, and put $W_j=\{w_j,\dots,w_k\}$. If
$w_j=v_i$ then $W_j=T_i\setminus\{x\}$, so $P(W_j,w_j)$ holds by Step 2. By Steps 1 and 3
the process on $A$ must therefore remove $w_1$, then $w_2$, and so on until one element is
left. So $A$ is fragmented.

Hence a fragmented $A'$ has a fragmented $A$, which is the conjecture. $\blacksquare$

## Ties

If weights can be equal, "the $k-1$ smallest" may be ambiguous, and the question does not say
how to break ties. The statement holds under both natural readings.

- *Fragmented if some way of breaking ties empties the set.* The proof above goes through
  with "smaller than" replaced by "at most" in $P$, following the removal order of one
  successful run.
- *Fragmented if every way of breaking ties empties the set.* Induct on $m=|A'|$; sizes up
  to 3 are immediate. For $m\ge4$, if the choice of the $m-1$ smallest edges were ambiguous,
  two admissible choices would differ in exactly one edge. Both must be stars, and two
  different stars with $m-1\ge3$ edges share only one edge, so they differ in at least two.
  So the choice is unique: the star at some $s$ lies strictly below all other edges. If
  $x=s$, then $A=A'\setminus\{s\}$ is fragmented by definition. Otherwise $A$ is forced to
  remove $s$ first, and $A\setminus\{s\}$ is a subset of the fragmented set
  $A'\setminus\{s\}$ with one element fewer, so induction applies.

## Remarks

- Every set with at most 3 elements is fragmented, since any two edges of a triangle share
  a vertex. Unfragmented sets first appear with 4 elements.
- A set is fragmented exactly when its elements can be ordered $v_1,\dots,v_k$ so that each
  $v_i$ is closer to all later elements than any two later elements are to each other.

## Check

`check.py` simulates the process literally and tests the statement for every ordering of
distinct weights on up to 5 elements (all $10!$ orderings for 5). It finds no violation.
The proof does not depend on it.

    python3 check.py
