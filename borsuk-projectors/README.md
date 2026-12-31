# The Borsuk number of the projector set of R⁵, and bounds for the projector sets of Rᵏ

Dev Pratap Singh · 31 December 2026 · [Paper](Projectors.pdf) · [LaTeX](Projectors.tex)

Borsuk asked whether every bounded set in d-dimensional space can be cut into d + 1 parts of smaller diameter. Write b(Y) for the least number of parts a set Y needs.

Let X_k be the set of rank-one orthogonal projectors of Rᵏ. It is a copy of real projective space in a Euclidean space of dimension d = k(k+1)/2 − 1, and two of its points are at the greatest distance exactly when the corresponding lines are orthogonal. OpenAI's paper [*A nine-dimensional counterexample to Borsuk's covering assertion*](https://github.com/openai/math/tree/main/preprints/A-nine-dimensional-counterexample-to-Borsuks-covering-assertion-September-23-2026) (23 September 2026) shows that X₄ cannot be covered by 10 = d + 1 such parts.

## Results

1. **Lower bound.** Given the theorems of that paper, X_k needs at least d + 2 parts for every k ≥ 4. This is new for 5 ≤ k ≤ 8. For k = 9 measure bounds give the same number, and from k = 10 on they give more.
2. **Sixteen parts in dimension 14.** X₅ is covered by 16 explicit sets of squared diameter at most 6032/3025, which is less than 2. The sets are the cells of a nearest-line partition of projective four-space by 16 lines with the symmetry of the symmetric group on six letters.
3. **Exact value.** Given the source's theorems, b(X₅) = 16 = d + 2.
4. **Dimension 20.** 22 ≤ b(X₆) ≤ 31, with an explicit cover by 31 sets. The lower bound is again given the source's theorems.
5. **Triangulations.** A nearest-line partition with K lines whose cells contain no two orthogonal lines yields a triangulation of projective space with at most K vertices. So such partitions of projective five-space need at least 24 lines, by Chang's bound for triangulations.

The values b(X_k) = 3, 6, 11, 16 for k = 2, 3, 4, 5 equal the least numbers of vertices of triangulations of the corresponding projective spaces. The two quantities differ for large k.

## Earlier work

- The lower bound for k = 4 is OpenAI's theorem. The upper bound b(X₄) ≤ 11 was first proved in October 2026 (erdosproblemaday entry 505; supsup/new_math_review; acprk/openai-math-followups) and later formalized by continuable-intelligence.
- b(X₃) = 6: arXiv:2611.08198, Torjusen, and Kolpakov (Hexagon 2612.08201).
- The 16 lines are, with unit weights, the vertices of Datta's polytope as quoted by Balagopalan. The nerve of the cover is isomorphic to Lutz's 16-vertex triangulation of projective four-space.
- The October bundle already has the triangulation argument for covers by caps. The proposition here extends it to nearest-line partitions.
- Measure bounds for k ≥ 9: arXiv:2610.27523 with arXiv:2612.36563, and Kolpakov (Hexagon 2612.08623).

## Verification

`cert/` holds the scripts, the configurations and the saved outputs.

- `certify.py R5 3 7` enumerates every extreme ray of the 16 cells in exact integer arithmetic and checks that all pairs have positive inner product.
- `certify_bfs.py` does the same for the covers in six dimensions by an exact search of each cell.
- `ref_rp4.py`, `ref_lutz_iso.py` and `ref_walkup_iso.py` are a second exact implementation and the isomorphism checks.

A separate AI review recomputed both covers with its own exact code, including an exhaustive check of the 31-set cover, compared the printed ray lists entry by entry, and checked the induction against the source. It found no error. The lower bounds rest on the source's written proofs, which are formalized in Lean only for k = 4. No specialist has reviewed the paper.
