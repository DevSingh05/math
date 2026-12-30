# A chain inequality in the asymptotic spectrum of tensors, upper triangular 2×2 matrices, and the 3×3×3 tensors of asymptotic rank three

Dev Pratap Singh · 31 December 2026 · [Paper](Rank-Three.pdf) · [LaTeX](Rank-Three.tex)

Strassen's asymptotic rank conjecture says that a concise n×n×n tensor has asymptotic rank n. With the announced value ω = 9/4 of the matrix multiplication exponent it fails already for 3×3×3 tensors; that failure is known from Tomar and Wang. This paper says exactly where it fails in that format and by how much.

## Results

1. **A general inequality.** At every point φ of the asymptotic spectrum, over every field, and for a sum of four blocks whose shared legs form a path with three different shared legs or a star,

       log₂ φ(T) ≥ Σ c_ℓ log₂ φ(T_ℓ) + θ₁H₁(c) + θ₂H₂(c) + θ₃H₃(c) + θ₀H(c)

   for every probability vector c on the blocks. Here θ_i = 1 − p_i, θ₀ = p₁ + p₂ + p₃ − 2 and p_i is the logarithm of the value of a rank-two pairing on the two legs other than i. The statement holds for every block pattern satisfying two combinatorial hypotheses (Theorem 3.3). No assumption on ω is used.
2. **Upper triangular 2×2 matrices.** For the structure tensor U₂, over every field, (2 + 2^{3/ω})^{ω/3} ≤ R̃(U₂) ≤ 2 + 2^{(ω−1)/2}. If ω ≥ 9/4 then R̃(U₂) ≥ 3.0998, so the bilinear complexity of multiplication in the incidence algebra of the Boolean lattice of an n-set is at least 3.0998ⁿ. The rate of conversion of U₂ into matrix multiplication is at least 1/2 + 1/(2ω).
3. **A unit tensor plus one term.** If ω ≥ 9/4 then e₀₀₀ + e₁₁₁ + e₂₂₂ + e₀₁₂ has asymptotic rank above 3.1497.
4. **Classification.** If ω > 2.1507, a complex 3×3×3 tensor has asymptotic rank at most 3 if and only if its border rank is at most 3. If ω ≥ 9/4, every other tensor of this format has asymptotic rank at least 3.0998: no value lies strictly between 3 and 3.0998.

## What the results rest on

- Superadditivity of spectral points on partial direct sums: Amanov, van den Berg and Zuiddam, [arXiv:2610.30054](https://arxiv.org/abs/2610.30054), Lemma 4.6.
- The lower bound ω ≥ 9/4: OpenAI, *The matrix multiplication exponent is nine fourths*, 24 November 2026. Each theorem states the inequality on ω it uses.
- The orbit classification of 3×3×3 tensors (Nurmiev; Di Trani, de Graaf and Marrani) and the border-rank table of [the small-tensor paper](https://devsingh05.github.io/math/results/small-tensor-spectrum/).

## Earlier work

- A working draft of 28 December 2026 on incidence algebras ([ACopt/incidence-algebra-asymptotic-rank](https://github.com/ACopt/incidence-algebra-asymptotic-rank)) states R̃(U₂) ≥ 3.0679 using the rectangular exponent formula. The strict inequality R̃(U₂) > 3 is therefore not first here. The bound above is larger, uses only ω ≥ 9/4 and has a different proof.
- The upper bound 3.4982 for U₂ and the question whether its asymptotic rank exceeds three are from the incidence-multiplication packages listed in [ProveIt](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md).
- The bound 3·2^{1/12} for the small Coppersmith–Winograd family and the 3×3 determinant is due to Tomar (Hexagon 2612.00226) and Wang.

## Verification

`cert/` holds the scripts and their saved outputs.

- `verify_structures.py` (Python standard library) checks the two combinatorial hypotheses for all 30 sub-patterns of the path and the star.
- `certify.py` (needs python-flint) checks every numerical constant in ball arithmetic, and the face weights and incidence ranks used in the classification.
- `s1_degeneration.py` (standard library) checks the explicit degeneration of the generic family exactly at eleven rational parameter triples.
- The `sanity_*.py` scripts compare the inequality with independent upper bounds in floating point. They are consistency tests and no proof depends on them.

A separate AI review read every proof, re-implemented the exact checks, recomputed the constants and the classification table, and tried to break the inequality on 130 block patterns and on matrix-multiplication structures, where it is exactly tight. It found no error in the proofs. No specialist has reviewed the paper.
