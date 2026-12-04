# Exactly tuple-uniform permutations whose matching union has only small components

An answer to part (a) of [MathOverflow question 286057](https://mathoverflow.net/questions/286057) (H. A. Helfgott, 2017).

Harald Helfgott asks whether a graph with no isolated vertices and its image under an approximately tuple-uniform permutation must have a giant component with positive probability. His condition tests every pair of ordered tuples of distinct vertices, for all tuple lengths up to a fixed bound such as 100. [Original question, part (a)](https://mathoverflow.net/questions/286057/when-is-the-union-of-a-graph-and-a-random-permutation-thereof-connected)

**Answer to (a): no.** Fix $k\ge1$, an even $N\ge k$, and a perfect matching $M$ on $N$ vertices. There is a distribution on permutations $\pi$ with these two properties:

1. For any $j\le k$ and any ordered distinct $j$-tuples $a,b$, $\Pr(\pi a=b)=1/(N)_j$, where $(N)_j=N(N-1)\cdots(N-j+1)$.
2. Every component of $M\cup\pi M$ has at most $4\lfloor k/2\rfloor+2$ vertices, for every outcome.

For example, take $k=100$ and $N=404$, or any larger even $N$. Every test involving at most 100 vertices has exactly its uniform probability, yet the largest possible component has at most 202 vertices.

## Checked in Lean 4

The theorem is proved in Lean 4 with Mathlib, in [lean/](lean/) (about 1,650 lines, no `sorry`, no `native_decide`). The statement, in [lean/MO286057/Statement.lean](lean/MO286057/Statement.lean), reads:

```lean
def MainStatement : Prop :=
  ∀ (k N : ℕ), 1 ≤ k → Even N → k ≤ N →
  ∀ M : SimpleGraph (Fin N), IsPerfectMatchingGraph M →
    ∃ μ : Perm (Fin N) → ℚ,
      IsProbabilityWeight μ ∧ TupleUniform k μ ∧
      ∀ π, μ π ≠ 0 → ComponentsBounded M π (4 * (k / 2) + 2)
```

Here `IsPerfectMatchingGraph M` says every vertex has exactly one neighbour, `TupleUniform k μ` says that for every `j ≤ k` and injective `a b : Fin j → Fin N` the total weight of the permutations with `π ∘ a = b` is exactly `1/(N)_j`, and `ComponentsBounded` says every connected component of `M ⊔ π(M)` has at most the stated number of vertices. The proof is `MO286057.main`:

```
'MO286057.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

To check it: `cd lean && lake exe cache get && lake build` (Lean v4.33.1; under a minute once Mathlib is downloaded). The Lean proof was also submitted to isitsolved and accepted there: [receipt](https://isitsolved.com/lean/receipts/a79f7d857075).

One difference from the written proof below: the Lean proof does not cut individual long cycles. It regroups all alternating cycles with at least $b$ red edges into cycles with between $b$ and $2b-1$ red edges. The theorem is the same; the invariance argument only needs every changed cycle to have more than $k$ vertices before and after.

## Construction

Color the edges of $M$ red. Start with a genuinely uniform permutation $\sigma$ and color the matching $\sigma M$ blue. Keep both colors when they occupy the same edge. The resulting graph is a disjoint union of even alternating cycles, counting a doubled edge as a cycle of length two.

Put $b=\lfloor k/2\rfloor+1$. In any alternating cycle containing $L\ge 2b$ red edges, cut the cyclic list of red edges into blocks of sizes between $b$ and $2b-1$. Such a partition exists: take blocks of size $b$ and add the remainder to the last block. Within each block, retain the red edges and close the alternating path with a blue edge. Leave all other cycles intact. Any deterministic convention for the first red edge and orientation works. Call the new blue matching $B$. The altered cycles, both before and after cutting, have more than $k$ vertices. The new graph has at most $2(2b-1)$ vertices per component.

Fix a permutation $g$ carrying $M$ to $B$ (for instance order each matching's edges and each edge's endpoints lexicographically and match corresponding entries). Independently sample two uniform elements $U,V$ of the automorphism group $H$ of the red matching. Output $\pi=UgV$. The components of $M\cup\pi M$ are a relabeling by $U$ of those of $M\cup B$.

## Why all tuple probabilities survive the cut

On an ordered tuple, its red pattern lists exactly which pairs of positions are red partners. Define its blue pattern in the same fashion. For any $j\le k$ the joint histogram of these two patterns over all ordered distinct $j$-tuples is exactly the same before and after cutting.

To prove this, first count all color-preserving graph homomorphisms from any pattern graph $F$ on at most $j$ labeled vertices to the red-blue graph. For connected $F$, choose a root and a spanning tree. Once the root image is specified, all tree images are forced: every target vertex has exactly one neighbor of each color. A remaining edge gives a compatibility check along the tree path between its endpoints followed by that edge, a closed word of length at most $j$. This argument also allows parallel edges and loops. To test closure, cancel consecutive equal colors in the word, since each color acts as an involution. A remaining nonempty alternating word of length at most $j$ walks in one direction along its alternating cycle and cannot close on any cycle longer than $j$. The empty word always closes. Thus all vertices lying in changed cycles give identical outcomes to every check, and their total number is preserved. All unaltered cycles are identical. This proves equality of homomorphism counts; for a disconnected $F$ multiply the counts of its components.

To enforce distinct tuple entries, apply inclusion–exclusion to pairwise vertex equalities. Each resulting count is a homomorphism count from a quotient of $F$ with at most $j$ vertices. To impose the exact red and blue patterns, also exclude unwanted colored edges by inclusion–exclusion. Every term is of the type just proved invariant. This establishes the histogram assertion, including tuples that meet several different cycles.

Finally, $H$ acts transitively on tuples of each red pattern: any prescribed correspondence extends by matching whole red edges, filling in unused partners and then the remaining edges. Write $D_P$ for the number of tuples of pattern $P$ in one matching. It is the same for every perfect matching. Let $P$ be the red pattern of input $a$, and $Q$ the red pattern of output $b'$. Conditional on $g$, the tuple $gVa$ is uniform on the $D_P$ tuples of blue pattern $P$. The left factor $U$ can send one of these to $b'$ with probability $1/D_Q$ precisely when its red pattern is $Q$. Consequently
$$
 \Pr(UgVa=b'\mid g)=
 \frac{\#\{\text{ordered distinct tuples with red pattern }Q,\ \text{blue pattern }P\}}
 {D_P D_Q}.
$$
By histogram invariance, this conditional probability is unchanged if we use $\sigma$ in place of $g$ with its original blue matching. Average over $\sigma$: the product $U\sigma V$ is genuinely uniform, giving exactly $1/(N)_j$. This proves the theorem.

## Explicit finite check

For $N=8$, $k=3$, fix the consecutive-pair red matching. Give permutations weight zero if the union is an eight-cycle, weight five if it consists of two four-cycles, and weight one otherwise, all divided by $8!$. The verifier enumerates all 40,320 permutations. Each allowed output triple receives total weight 120 for each input red-pattern representative, so its probability is $120/40320=1/336$. Separately it counts the joint induced patterns directly on alternating polygons, comparing the eight-cycle with two four-cycles and checking splits at tuple lengths four and five. Both checks passed. Run the verifier with Node.js. [Verifier](verify-286057.js). A second, independent script, [check_n8_k3.py](check_n8_k3.py), enumerates all 40,320 permutations with the same weights and confirms that every image triple has weight exactly 120.

## Scope and prior work

Aaron Meyerowitz's answer analyzes a genuinely uniform matching. Will Sawin's comment gives a vector-space obstruction under a relaxation that only controls most tuples. Both are relevant predecessors. The theorem above controls every tuple, with zero error. The question in part (b) concerns several independent images of the graph; this construction settles part (a) only. [Thread and discussion](https://mathoverflow.net/questions/286057/when-is-the-union-of-a-graph-and-a-random-permutation-thereof-connected)

Prior-art checks covered the source thread, GitHub issue and code search, the open-math agent repositories, and web searches by problem number, author and mathematical description (including the literature on k-wise independent permutations). We found no earlier solution of part (a). If there is one, please open an issue and we will credit it.

The bound $4\lfloor k/2\rfloor+2$ does not depend on $N$, so the construction defeats every threshold $\delta|\Omega|$, not only the $0.9|\Omega|$ in the question. Helfgott wrote that his intuition for (a) was "no"; this confirms it.

**How far it has been checked.** The theorem is machine-checked in Lean 4 (see above), which settles correctness of the statement as formalised; the formal statement is 50 lines and is meant to be read. In addition: a written proof checked by hand by a second reader, and two independent exhaustive computations for $N=8$, $k=3$. Not yet read by a human specialist.

Produced with AI assistants: Codex (OpenAI) found and wrote the proof; Claude (Anthropic) refereed it.
