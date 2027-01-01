# An explicit isogeny criterion for elliptic curves over the rationals

Dev Pratap Singh · 31 December 2026 · [Paper](Isogeny.pdf) · [LaTeX](Isogeny.tex)

Two elliptic curves over the rationals are isogenous exactly when they have the same number of points modulo every prime of good reduction. If they are not isogenous, how far must one look to see a difference?

## Results

Let E and E′ be non-isogenous elliptic curves over the rationals with conductors N and N′, and put D = (NN′)³/gcd(N,N′)². Curves with complex multiplication and all reduction types are allowed.

1. **Small conductors.** If D ≤ 10⁴⁸ there is a prime p not dividing NN′ with a_p(E) ≠ a_p(E′) and p < (log D)². For two curves of the same conductor N ≤ 10¹² this is p < 16 (log N)².
2. **All conductors.** In general p < (log D + 4 log((1/3) log D))².
3. **Surjectivity.** For an elliptic curve without complex multiplication of conductor N ≤ 10¹¹, the mod ℓ Galois representation is surjective for every prime ℓ > max(37, 8 log N + 16.64).
4. **Data.** Among all 2,342,009,591,670 pairs of isogeny classes of conductor below 500,000, the largest value of the least good prime at which the traces differ is 109. It occurs once, for y² = x³ + 3025x and y² = x³ − 15129x.

## What is taken as given

The Riemann hypothesis for the three Rankin–Selberg L-functions of the pair, which is contained in Theorem 9.17 of OpenAI's preprint of 25 December 2026 on the Birch and Swinnerton-Dyer conjecture for abelian varieties. Without that input the statements hold under the generalized Riemann hypothesis for these three L-functions.

## Earlier work

- Serre (1981) proved a bound of the shape (log rad NN′)² (log log)¹² under GRH, without explicit constants.
- The best earlier explicit bounds under GRH are due to Chen and Swidinsky (arXiv:2501.00202), with constant 124 under a mod 2 condition, and Mayle and Wang, with constant 482 for curves without complex multiplication.
- Result 3 would follow from Serre's uniformity conjecture, of which a proof was announced on 21 December 2026 (Hexagon 2612.05154). The paper does not rely on it.
- The conductor bound used is due to Bushnell and Henniart.

## Verification

`cert/` holds the scripts and their logs; `cert/README.txt` gives the commands and the source of the tables of elliptic curves.

- `certify.py` checks every numerical constant and the 2,446 cells of Result 1 in ball arithmetic.
- `allpairs.c` compares all pairs of isogeny classes of conductor below 500,000; `check_allpairs.py` checks it against a slow reference.
- `sanity_ef.py` evaluates the explicit-formula inequality from point counts on sample pairs.

A separate AI review re-derived the explicit formula, checked it against computed zeros on nine pairs including complex multiplication and twists, recomputed the certified cells, and reran all pairs with its own program, obtaining the same histogram and the same maximum. It found no error. No specialist has reviewed the paper.
