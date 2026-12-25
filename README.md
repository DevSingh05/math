<div align="center">

# Open problems, solved.

**A collection of conjectures and open questions from research papers, the OEIS and MathOverflow,<br>each settled by a proof or a counterexample you can check yourself.**

### [devsingh05.github.io/math →](https://devsingh05.github.io/math/)

`45 problems` · `15 conjectures disproved` · `16 questions answered or proved` · `15 partial results` · `7 checked in Lean 4`

</div>

---

## Results in this repository

Each folder is one result: a README with the statement, the proof and how far it has been checked, plus any programs to rerun.

### Probability & combinatorics

| | Question | What we show |
|---|---|---|
| [`mo-499047`](mo-499047/) | How many sites does a planar random walk visit before first returning home? | P(R = n) ~ π / (n log² n) |
| [`mo-485791`](mo-485791/) | How many random shrinking arcs does it take to cover a circle? | m − 1 ≤ E[N] ≤ (2e − 1)m + 2 |
| [`mo-286057`](mo-286057/) | Does a shuffle that looks random on every 100 points force a giant component? | No: pieces of at most 202 points *(part a)* · **Lean 4** |
| [`mo-427292`](mo-427292/) | How likely is a Hamilton cycle in the sparsest admissible random graph? | P ~ C/√n, and uniqueness fails |
| [`mo-302273`](mo-302273/) | Even against odd descents in a two-row table | Exact generating function *(part a)* |
| [`mo-431075`](mo-431075/) | Is Stanley's coefficient-count generating function always rational? | No: fails for G = 1, 1, 2, 3, 4, 9, 8, 27, … *(earlier different counterexample: RiverMint78, 28 Nov 2026)* |
| [`mo-486548`](mo-486548/) | Which pairs (descent set of w, descent set of w⁻¹) occur? (Stanley) | Almost all: f(n) ∼ 4ⁿ⁻¹ |
| [`mo-78829`](mo-78829/) | Fewest arrows so every k points have a common successor | 3n for pairs (n ≥ 7), 9n for triples (n ≥ 19) |
| [`mo-488756`](mo-488756/) | Does adding an element keep an "unfragmented" weighted set unfragmented? | Yes: subsets of fragmented sets are fragmented *(not first: rexmhall09, 28 Nov 2026)* |
| [`mo-473997`](mo-473997/) | Does Frankl's conjecture extend to infinite lattices with no infinite descending chain? | Yes at regular sizes, no at size ℵ_ω *(the chain version stays open)* *(earlier different counterexample: MBMMurad, 29 Nov 2026)* |
| [`mo-59634`](mo-59634/) | Is the volume K of the partition polytopes of random Vandermonde matrices bounded below in terms of n and k? | Yes: K ≥ τ^(−1/2) ≥ ((k−1)/2n)^((k−1)/2), τ = number of spanning trees *(sharp constant open)* *(not first: lozeio, 1 Dec 2026)* |
| [`mo-347002`](mo-347002/) | Do all Cayley–Dickson algebras from the sedenions on satisfy the same equations? | No: a 17-variable identity holds in the sedenions and fails in every larger one *(not first: alireza-karimi, 28 Nov 2026)* |
| [`mo-309660`](mo-309660/) | Largest dimension of the set of real n × n matrices with a symmetric k-th power | n² − n + 1, reached exactly for k ≥ n (n ≥ 3) *(conjecture first proved by ignacio-rocco, 2 Dec 2026)* |
| [`mo-195900`](mo-195900/) | Is there a noncommutative C*-algebra whose elements all have path connected spectrum? | Yes *(first question; the simple case stays open)* |
| [`mo-481060`](mo-481060/) | Random chords in a circle: which polygons cover the most area? | Limit formula; pentagons ≈ 34.4% *(partial)* |
| [`mo-347210`](mo-347210/) | A Pólya urn where the extra ball arrives late | Var ≈ 1.785·p(1−p)/d *(partial)* |
| [`mo-456826`](mo-456826/) | Collecting coupons until the repeats catch up | Sharp transition at mass ½ *(partial)* |

### Dynamics & algebra

| | Question | What we show |
|---|---|---|
| [`mo-128796`](mo-128796/) | Infinitely many planets on a line: when is the first collision? | T = (ln 1/ε + ½ ln ln 1/ε)/√(7ζ(3)) + c, c ≈ −0.0971 |
| [`tensor-geometry`](https://github.com/DevSingh05/tensor-geometry) | How fast does the W-tensor convert into matrix multiplication? | 0.4271 ≤ r(W) ≤ 4/9 over every field assuming ω = 9/4 (over C, OpenAI's Sep 2026 paper already gives r(W) ≥ 0.4427); r(W) ≥ 0.4142 unconditionally |
| [`tensor-geometry`](https://github.com/DevSingh05/tensor-geometry) | Conversion rates of small tensors | Null algebra: rate exactly 1/2 + (log₂ q)/4, unconditionally; equal ranks do not fix the rate (under the rectangular exponent) |
| [`hypergraph-ghz-epr`](hypergraph-ghz-epr/) | GHZ states on a 3-uniform hypergraph to the shadow EPR network: what is the rate? | Exactly 8/9 for every 3-uniform hypergraph, and edge-by-edge is optimal for 4-uniform ones too (corollary of Chen's Fano proof; conditional on OpenAI's ω = 9/4 papers) |
| [`mse-2922967`](mse-2922967/) | Lyapunov equation: is ‖P‖ = 1/(−2 tr A) always attainable? | Yes, and it is the minimum of ‖P‖ |
| [`mo-267191`](mo-267191/) | Can a and b be inverted by one conjugation if [a,b] moves ≤ 4 points? | Yes, for all n (short proof via genus-2 curves) |
| [`mo-26799`](mo-26799/) | Polynomials with roots of all derivatives in convex position | Real quartics: exactly 8 components *(partial)* |
| [`mo-35701`](mo-35701/) | Is Hⁿ characteristic in Gⁿ if H² is characteristic in G²? | Yes, for finite groups |

Code for the tensor results: [`lasertensor`](https://github.com/DevSingh05/lasertensor) (`pip install lasertensor`), the laser method and matrix-multiplication rates with exact certificates.

### Scheduling & number theory

| | Conjecture | What we show |
|---|---|---|
| [`arxiv-2611.10624`](arxiv-2611.10624/) | Kawamura's density conjecture for pinwheel scheduling | False for shortest period 6, 7, 8 |
| [`prime-digits-151413`](prime-digits-151413/) | The 15:14:13 conjecture (new): for a prime p, how often is its last digit prime in the three bases ⌊√p⌋ + 3m + a, with m the fourth root over 3, rounded? | Open conjecture: limiting ratio 15 : 14 : 13 (15.015 : 13.996 : 12.989 over all primes below 10¹¹). Proved: at most 3.220 times the predicted count; lower bound 1.6 for digits with at most three prime factors; asymptotic for semiprime inputs *(AI-refereed, not yet read by a number theorist)* |
| [`mse-886041`](mse-886041/) | Sieve of Eratosthenes collision identity S(k) = T(k) (OEIS A126959) | True for every k |
| [`mo-310301`](mo-310301/) | Sun: is minus a Legendre-symbol determinant always an odd square for p ≡ 1 (mod 4)? | Yes: square (Wu 2021, new short proof here) and odd (new) *(not first: romechenko, 28 Nov 2026)* |
| [`oeis-a376842`](oeis-a376842/) | Ripà: phase shifts of integer tetration lie in a set of 21 values (OEIS A376842) | True, but proved earlier by NOELOO6 (30 Nov 2026); independent proof here |
| [`oeis-a139394`](oeis-a139394/) | Seidov: the n-th prime 6k+1 always comes after the n-th prime 6k−1 (OEIS A139394) | False, but shown earlier by samyycX (30 Nov 2026); we add the first failure n = 11669295395 |
| [`oeis-a192820`](oeis-a192820/) | Noe: derived Ramanujan primes satisfy π(a(n)) ≤ 7n (OEIS A192820) | True, but proved earlier by diptobiswas (30 Nov 2026); independent proof here |
| [`oeis-a276465`](oeis-a276465/) | Krizek: 16450 is the only n with integral decimal divisor sum (OEIS A276465) | No other solution with ≤ 64 divisors, extending minimumnz's 48 *(partial)* |
| [`oeis-a301776`](oeis-a301776/) | Barylski: only seven Goldbach endpoints (OEIS A301776) | At most x·exp(−c√log x) up to x *(partial)* |
| [`oeis-a330445`](oeis-a330445/) | Kotěšovec: a(n) ~ (n−1)!/(log 2)ⁿ⁻¹ (OEIS A330445) | True, but proved earlier by xor2k (4 Dec 2026); independent proof with error O(n^(−1/6) log n) here |
| [`oeis-a016729`](oeis-a016729/) | Recurrence for best additive self-dual codes over GF(4) (OEIS A016729) | False: predicts a(102) = 36, but a(102) ≤ 35 |
| [`oeis-a227569`](oeis-a227569/) | Krizek's question in OEIS A227569: can two complementary Engel series add to exactly 2? | Partial: six representations near 2 for almost every total; survivors through depth 10^20 |
| [`mse-4818235`](mse-4818235/) | Math.SE 4818235: prime sites hit by a 3D random walk | Variance, central limit theorem and iterated-logarithm law for the count |
| [`arxiv-2205.06033`](arxiv-2205.06033/) | Binner, Gupta and Upreti (2022), Questions 4, 11, 12 on partitions with perfect-power frequencies | Q12 yes (Lean-checked injection); Q4 sharp cutoff 2t+1; Q11 classified for t = 3 |
| [`arxiv-2209.09843`](arxiv-2209.09843/) | Letac's unfair dice problem (Ghidelli 2022): must two dice with uniform sum be fair? | Partial: yes when the sum polynomial is squarefree with cube-free discriminant, or a product of primitive trinomials with distinct top degrees; a die with four equal labels and one lighter never works; with one lighter label, span × first gap < 9t² *(not yet independently reviewed; the last two rely on an unreviewed Dec 2026 preprint)* |
| [`arxiv-2510.00020`](arxiv-2510.00020/) | Karapetyan and Hambardzumyan (2025), Question 1.2: is xⁿ + (1−x)ⁿ + aⁿ irreducible for rational a ∉ {0, ±1}? | Partial: yes for n = 2–21, 26, 39; finitely many exceptions for each n ≥ 5 *(not yet independently reviewed)* |
| [`oeis-a228993`](oeis-a228993/) | Kimberling's conjecture in OEIS A228993: every irrational x in (3,4) has the same limit under the continued-fraction transform | Partial: all starts agree to 160 decimals after 8 steps; transform injective |
| [`oeis-a399325`](oeis-a399325/) | Sharma's conjecture in OEIS A399325: odd numbers ≤ X reaching 1 under 7x+1 number X^(0.3735…+o(1)) | Partial: at least c·X^(1/4) |
| [`iis-n-00003`](iis-n-00003/) | Is It Solved IIS-N-00003: a prime in (k/2, k/2+√k log k] divides C(n,k) for 2k ≤ n < k² | Partial: true for a density-one set of k; worst case ~ √k/2 primes |
| [`iis-n-00002`](iis-n-00002/) | Is It Solved IIS-N-00002: a prime in (k/2, k] divides C(n,k) for 2k ≤ n < k² | Partial: min ~ k/(6 log k), max ~ 5k/(24 log k) prime divisors |
| [`oeis-a234963`](oeis-a234963/) | Sun's conjecture in OEIS A234963: a(n) > 0 for all n ≥ 180 | False: fails at n = 28113 (checked in Lean 4) |
| [`oeis-a234359`](oeis-a234359/) | Sun's conjecture in OEIS A234359 with a = 8, claimed to hold for all n > 5 | False: fails at n = 35408 and n = 39280 |
| [`oeis-a281648`](oeis-a281648/) | Bernoulli numerators mod n (OEIS A281648) | False at n = 3330 — now cited in the OEIS entry |
| [`oeis-a269400-a272084`](oeis-a269400-a272084/) | Two conjectured lists (OEIS A269400, A272084) | Both incomplete |

## Machine-checked in Lean 4

These keep their own repositories: each carries large generated certificates and a pinned toolchain.

| Repository | Result |
|---|---|
| [`oeis-a234360`](https://github.com/DevSingh05/oeis-a234360) | Three of Sun's four assertions are false (least counterexamples 4722, 7588, 3998) — now in the OEIS entry |
| [`oeis-a234388`](https://github.com/DevSingh05/oeis-a234388) | Part (ii) of Sun's conjecture is false, first at 9144 |
| [`oeis-a234309`](https://github.com/DevSingh05/oeis-a234309) | Sun's conjecture (i) fails at n = 43295 |
| [`oeis-a346149`](https://github.com/DevSingh05/oeis-a346149) | A 21-digit counterexample, by a covering system — now in the OEIS entry |
| [`oeis-a349787`](https://github.com/DevSingh05/oeis-a349787) | Two conjectures of Sun are false; 60104967 is least |
| [`oeis-a189409`](https://github.com/DevSingh05/oeis-a189409) | Not always squarefree |

## How far is each result checked?

Every README says so plainly. There are three levels:

- **Lean 4** — the proof is verified by the Lean kernel, with only the standard axioms.
- **Computer-checked** — independent programs reproduce the counterexample or the numbers.
- **Written proof** — read line by line by a second reader, often with numerical checks. Unless a README says otherwise, these have not yet been read by a human specialist.

Found an error, or earlier work we missed? Please [open an issue](https://github.com/DevSingh05/math/issues) and we will fix or credit it.

---

<sub>The proofs were done with the assistance of AI (Fable and Astra). Code and text are under the MIT licence.</sub>
