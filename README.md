# Math collection

Open conjectures and questions from research papers, the OEIS and MathOverflow, each settled by a proof or a counterexample you can check yourself.

**Website:** https://devsingh05.github.io/math/

## Results in this repository

Each folder holds one result: a README with the statement, the proof and its status, plus any programs.

| Folder | Result | Status |
|---|---|---|
| [arxiv-2611.10624](arxiv-2611.10624/) | Kawamura's density conjecture for pinwheel scheduling fails for shortest period 6, 7, 8 | Disproved |
| [mo-485791](mo-485791/) | Minimum subcover of the circle by random shrinking arcs | Answered |
| [mo-499047](mo-499047/) | Range of a planar random walk before its first return: P(R = n) ~ π/(n log² n) | Answered |
| [mo-286057](mo-286057/) | Exactly tuple-uniform permutations whose matching union has only small components | Answered, part (a) |
| [mo-427292](mo-427292/) | Hamilton cycles in random graphs at the minimum admissible edge count | Answered |
| [mo-302273](mo-302273/) | Signed descent count of two-row permutation tables: generating function | Answered, part (a) |
| [mo-347210](mo-347210/) | A Pólya urn with delayed reinforcement | Partial answer |
| [mo-456826](mo-456826/) | Coupons drawn until repeats catch up with new types | Partial answer |
| [mo-128796](mo-128796/) | Infinitely many planets on a line: time of the first collision | Answered, timing |
| [mo-35701](mo-35701/) | Characteristic subgroups of finite direct powers: the square test | Answered, finite groups |
| [oeis-a281648](oeis-a281648/) | OEIS A281648: Bernoulli numerators mod n, conjecture false at n = 3330 | Disproved |
| [oeis-a269400-a272084](oeis-a269400-a272084/) | OEIS A269400 and A272084: conjectured lists are incomplete | Disproved |

## Lean proofs in their own repositories

These are machine-checked in Lean 4. Each keeps its own repository because it carries large generated certificates and a pinned toolchain.

| Repository | Result |
|---|---|
| [oeis-a234360](https://github.com/DevSingh05/oeis-a234360) | OEIS A234360: three of Sun's four assertions are false (plus a single-file proof of the fourth) |
| [oeis-a234388](https://github.com/DevSingh05/oeis-a234388) | OEIS A234388: part (ii) of Sun's conjecture is false, first at 9144 |
| [oeis-a234309](https://github.com/DevSingh05/oeis-a234309) | OEIS A234309: Sun's conjecture (i) fails at n = 43295 |
| [oeis-a346149](https://github.com/DevSingh05/oeis-a346149) | OEIS A346149: a 21-digit counterexample with a covering system |
| [oeis-a349787](https://github.com/DevSingh05/oeis-a349787) | OEIS A349787: two conjectures of Sun are false |
| [oeis-a189409](https://github.com/DevSingh05/oeis-a189409) | OEIS A189409: not always squarefree |

## How to read the status

Every README says how far the result has been checked: a Lean proof, a computer check, or a written proof read by a second reader. Written proofs here have not been read by a human specialist unless the README says so. If you find an error or earlier work, please open an issue.

The proofs were done with the assistance of AI (Fable and Astra).

Code and text are under the MIT licence (see LICENSE).
