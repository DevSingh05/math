# Distinguishing primitive characters on components and at primes

Dev Pratap Singh · Eighth edition · 30 December 2026

[Paper](Characters.pdf) · [LaTeX](Characters.tex)

How often must two inequivalent primitive irreducible characters of degree $n$ differ? Write $d_n$ for the least fraction of elements on which their traces disagree, allowing the finite group to vary. This is the primitive constant of [Kimball Martin and Nahid Walji](https://doi.org/10.4064/aa170120-1-5), whose notation distinguishes it from the unrestricted constant with a superscript.

## What must fail after base change?

Choose pairs attaining the sharp non-twist disagreement before seeing the extension. An index fails if a prescribed pair at that index loses its required properties or stops attaining the minimum after restriction. Replacing that pair by a new example over the larger field is a different problem.

**Theorem 18.1** characterizes the sets of prime indices that can be forced to fail against every initial choice. The criterion is divisibility. Choose one permitted subgroup index at each target. Their product must divide the degree of the extension. Section 18 gives the lists, including how they change when the normal closure has prescribed nonabelian composition factors.

One independent family minimizes the worst loss for every degree at once. This works for the prime and square ranks in Section 17, separately for traces and polynomials. The Galois representation theorem is unconditional. The extension to cusp forms assumes the parameter, Frobenius and base change rules stated in the paper.

For example, take polynomial disagreement over $\mathbb Q$ and extension degree $47^2\cdot12529=27676561$. **Corollary 18.3** gives three different answers.

| Extensions allowed | Smallest possible worst loss |
| --- | --- |
| Abelian, Galois or towers of Galois extensions | 0 |
| Extensions with solvable normal closure | 1 |
| All extensions | 2 |

**Attribution correction.** Earlier editions missed [Mack Grenfell, *Trace disagreement in fixed degree*](https://hexagonmath.org/2612.11456v1), published on 29 December 2026 before the first edition. His Theorem A gives finite attainment, the primitive compact and Galois trace spectra and their minima, including the infinite projective case. His Sections 2–4 give strict divisibility, the tensor argument and the finite multiplicity reduction. His Section 9 gives the conditional rank-three bound and handles unequal normalizing twists. The current paper credits those arguments and distinguishes the extra assumptions for arithmetic sharpness. All archived editions are preserved.

[Seventh edition](https://github.com/DevSingh05/math/tree/71289359b54e9b031cd5c014d56f428afc72df89/primitive-characters/v7)

## A larger range for the sieve

**Theorem 16.1** counts primes in a fixed reduced class modulo a multiple $W$ of six. At each sieving prime outside $W$, choose the indicated number of distinct nonzero residue classes to exclude. The choices can vary with $X$. Sieve primes in $(X/2,X]$ up to $X^\theta$.

| Exclusions per prime | Proved exponent $\theta$ | Order of the count |
| --- | --- | --- |
| Two | $0.11725$ | $X/\log^3 X$ |
| One | $0.250035$ | $X/\log^2 X$ |

The new two-class exponent replaces $1/(2\beta_2)+10^{-10}$, about $0.1171934435$, in both the uniform sieve and all five power-width counts. The one-class version improves on the direct linear sieve threshold $1/4$. Neither exponent is asserted optimal.

The proof orders the prime factors of a potential divisor at random, choosing each with probability proportional to its logarithm among those remaining. Two groups of factors along the chain can certify the larger divisor even when no two individual primes do so. Counting successful orderings gives a lower bound without counting a divisor more than once. See [D. Elboim and O. Gorodetsky](https://arxiv.org/abs/1909.00601v3) for the limiting process and [J. Maynard](https://arxiv.org/abs/2006.08250v1) for the distribution estimate.

## Independent examples over the rationals

**Theorem 17.1** attains the sharp disagreement of characteristic polynomials for pairs unrelated by twists over $\mathbb Q$ in every prime degree $p$ of Theorem 4.1 and in degree $p^2$ with infinite projective image. The indicators for all power traces agree between the two ranks at each good place. Across any finite set of distinct prime indices, the matching patterns are independent in natural density. A separate family attains the trace minimum.

Passing to a number field of degree $d$ costs at most $\Omega(d)$ indices, where prime factors are counted with multiplicity. **Theorem 17.2** gives the exact worst loss at each $d$ for these families. At $d=47^2$ it is one in the polynomial family and zero in the trace family. The field may even vary in the prime counts of **Corollary 17.3**.

The Galois and sieve results are unconditional. The transfer to primitive unitary cusp forms assumes the parameter and common Frobenius hypotheses of Sections 6, 12 and 17. The arithmetic argument builds on [N. Walji](https://arxiv.org/abs/1501.07343), [H. B. Daniels, J. Hatley and J. Ricci](https://doi.org/10.4064/aa8275-7-2016), [L. M. Gaudet and S. Wong](https://arxiv.org/abs/2506.21522v1), [A. Fehm and F. Legrand](https://doi.org/10.5802/jtnb.1215) and [M. Giudici](https://arxiv.org/abs/math/0703685).

[Sixth edition](https://github.com/DevSingh05/math/tree/89d9b7a37506751720766bd16c542a72d651edd5/primitive-characters/v6)

## How many degrees approach the endpoints?

**Theorem 14.1** counts the prime degrees up to $X$ for which the sharp non-twist polynomial disagreement lies within $u$ of its lower endpoint in each of the five rows of Theorem 13.1. For $L=\log(1/u)$ tending to infinity with $L=o(\log X)$, the number in row $m$ is asymptotic to $C_m\pi(X)/L^2$. The constants count each row among all primes. Section 14 gives the expansion to any fixed relative order $N\ge 2$ under the additional condition $L^N=o(\log X)$.

For the much smaller widths $X^{-\delta}$, **Theorem 15.2** gives upper and lower bounds of order $X/\log^3 X$ for every fixed exponent in the range

$$
0<\delta\le\frac1{2\beta_2}+10^{-10}.
$$

Here $\beta_2$ is the dimension-two sifting limit of Diamond, Halberstam and Richert. Using their sieve directly at level one half gives the range below $1/(2\beta_2)$. The increase is small and strict.

**Theorem 15.1** allows two arbitrary distinct nonzero residue classes to be forbidden at each sieving prime. It counts primes in a prescribed reduced class modulo a fixed multiple of six. The key is to add divisors to a Selberg upper bound in the last step of Buchstab's identity, using [James Maynard's distribution theorem](https://arxiv.org/abs/2006.08250v1). The abstract sifting limit is unchanged.

For related results see [G. Tenenbaum and V. Toulmonde](https://doi.org/10.7169/facm/1229442631) on the totient endpoint and [V. S. Sehrawat](https://arxiv.org/abs/2603.11196v19) on shifted primes. [Julia Stadlmann](https://arxiv.org/abs/2608.31126v1) used extra sieve support in the bounded gap problem. The statements in Sections 14 and 15 are unconditional. The hypotheses on the earlier automorphic applications remain in force.

[Fifth edition](https://github.com/DevSingh05/math/tree/85edafe15eaa5193962dbc044fc012e80320277c/primitive-characters/v5)

## Five atoms in the limiting law

For pairs unrelated by a character twist, minimize the fraction of elements with different characteristic polynomials. Give equal weight to each prime degree in the set of relative density one from Theorem 4.1 up to a growing cutoff.

**Theorem 13.1** determines the limiting distribution. The minima accumulate on $[31/48,7/8]$. Every exact value occurs only finitely often, yet five points carry positive mass in the limit.

$$
\frac23,\quad \frac34,\quad \frac45,\quad \frac67,\quad \frac78.
$$

The atomless part has support equal to the entire interval and is concentrated on Liouville numbers. Each of the two competing constructions from Theorem 10.1 wins with positive relative density in each of five specified classes. **Corollary 13.2** gives the exact leading term for the mass close to $31/48$ after taking the limit over the primes.

The fourth edition gave the individual minima in square degrees $p^2$ with at least one infinite projective image. They have the same distribution as $p$ varies. The arithmetic applications retain the hypotheses of Sections 5, 6 and 12. In particular, the application to cusp forms is conditional.

Section 13 discusses earlier results on shifted primes by [P. D. T. A. Elliott](https://arxiv.org/abs/math/9210214) and [J.-M. De Koninck and I. Kátai](https://doi.org/10.1007/s40316-018-0101-x). The proof of singularity uses ideas of [R. Peled, Y. Peres, J. Pitman and R. Tanaka](https://arxiv.org/abs/1505.06428) and [S. R. Garcia](https://arxiv.org/abs/2612.21505v1).

[Fourth edition](https://github.com/DevSingh05/math/tree/3c3399c3c7145d6e191a9a0d4221aafd04849857/primitive-characters/v4)

## Matching several powers at once

**Theorem 11.1** assumes at least one infinite projective image and prescribes the degree. Given any finite list of positive exponents, record which traces of powers vanish and which traces agree. Two finite group constructions give all possible joint laws for these tests. The same finite data work for every fixed list of powers.

The result is unconditional for compact groups and for the Galois representations of Section 5. Every law occurs over some number field. The application to primitive unitary cusp forms assumes the parameter and distribution statements in Sections 6 and 12, including full unramified spectral matching and normalization for finite determinants.

**Corollaries 11.3 and 11.4** give criteria for potential equivalence with disconnected monodromy allowed. [Wenxuan Chen](https://hexagonmath.org/2612.04878v1) established related component and weight arguments for abelian varieties. The paper explains the difference in hypotheses and uniformity.

**Corollary 12.1** treats degree $p^2$ with $p$ as in Theorem 4.1. For example, in degree 2,209 and with at least one infinite projective image, the minimum polynomial disagreement for pairs unrelated by a character twist is exactly $67758/103823$. The third edition already gave the same constant in finite degree 47. The new result transfers the entire smaller polynomial comparison and realizes the minimum in square degree.

[Third edition](https://github.com/DevSingh05/math/tree/2b69c6e7a552277b26fb107b8bdf824526c565a4/primitive-characters/v3)

## The sharp answer when twists are excluded

In Section 10 we consider the same prime degrees but exclude any pair where one representation is a character twist of the other. Theorem 10.1 gives exact minima for disagreement of traces and for disagreement of characteristic polynomials.

The trace minimum is strictly above one half and equals $1/2+1/p+O(p^{-2})$ at large qualifying prime degrees $p$. For whole characteristic polynomials the optimum switches between two constructions. A Galois conjugate pair wins in degree 47. In degree 67 two projective-line actions with matching determinant square classes win. The sharp polynomial disagreement probabilities are respectively $67758/103823$ and $1-6394670281/22604521104$.

Corollary 10.2 treats compact groups and Galois representations, with the application to cusp forms conditional on the hypotheses stated in the paper. The earlier minimum for pairs allowing twists is unchanged.

[Second edition](https://github.com/DevSingh05/math/tree/ea4c384c7013a6c334b09b78b6b1fc3c5297903e/primitive-characters/v2)

## Agreement on half the group

For every prime in Theorem 4.1, **Theorem 7.1** shows that agreement of at least half the traces forces a finite-order twist. Two inequivalent primitive representations have different characteristic polynomials on at least half the group. Equality holds exactly for nontrivial quadratic twists.

**Theorem 8.1** lists every trace disagreement below one half. For example, precisely three values are smaller than one third. These distinctions matter because a twist can preserve a zero trace while changing the determinant.

**Corollary 9.1** gives the compact and Galois consequences and a conditional transfer to primitive cusp forms. The latter assumes the hypotheses of Section 6 and, for whole local polynomials, recovery of the full normalized local spectra. The Euler-polynomial conclusion in rank three in Section 6 has been made explicit as a lower-density statement.

[First edition](https://github.com/DevSingh05/math/tree/24cfc2a745bb9298de8fb6c6fe41b49a75f672f6/primitive-characters) · [Edition history](https://devsingh05.github.io/math/results/primitive-characters/#history)

## The prime degrees

After Corollary 1.5, Martin and Walji suggest that the primitive minimum might tend to zero. Theorem 4.1 determines the minimum exactly on an explicit set of primes of relative density one. On this set, writing $D_p$ for the number of derangements on $p$ letters,

$$
d_p=\frac12\left(1-\frac{D_p+p-1}{p!}\right).
$$

Corollary 4.3 gives the limit superior $(1-e^{-1})/2$ and limit inferior zero. The minimum still tends to zero in density over the positive integers. The prime-degree analysis uses the classification of [J. D. Dixon and A. E. Zalesskii](https://doi.org/10.1112/S0024610798005778) with their [correction](https://doi.org/10.1112/jlms/jdm103).

## Compact groups and primes of number fields

Theorem 1.1 recalls Grenfell’s equality of the compact and finite minima and gives a quantitative divisibility estimate. If at least one projective image is infinite and $n>1$, the sharp minimum is the smallest $d_{n/p}$ over prime divisors $p$ of $n$.

Corollary 5.1 concerns Galois representations. Theorem 6.1 **assumes** the parameter, induction, component and distribution hypotheses stated in Section 6. Under those assumptions the trace disagreement bound of $2/7$ from Grenfell’s conditional comparison is sharp in rank three for distinct unitary cuspidal representations not induced from characters. The finite and compact theorems require no automorphic hypothesis.

## Verification

- Run `python3 -B Counts.py` for the exact finite rotation, permutation and projective group counts.
- Run `python3 -B Prime.py` with SymPy 1.14.0 for the prime filters and checks on sample degrees. Finite computations illustrate the formulas. The density and limit proofs are analytic.
- Run `lake env lean -DwarningAsError=true /absolute/path/to/Support.lean` from a Mathlib checkout at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` with Lean 4.37.0. Only the four numerical inequalities in this file are formalized.
- Run `python3 -B Spectrum.py` for finite checks of the listed possible values and the exceptional subgroup constructions through degree 1,000. The uniform classification is proved on paper.
- Run `python3 -B Collision.py` with Python 3.10 or later. It counts cycles of fractional linear permutations in degrees 47 and 67, checks the two collision calculations and compares the two formulas on the indicated primes through 1,000.
- Run `python3 -B Powers.py` with Python 3.10 or later for exact checks of the curve invariants, weight examples and the comparison in degree 2,209. These examples do not prove the general distribution theorem.
- Run `python3 -B Distribution.py` with Python 3.10 or later for exact checks of the five rows on all 20,160 invertible classes modulo 88,200 and of the divisor products through 25,000. The limiting distribution and endpoint asymptotic are proved in the manuscript.
- Run `python3 -B Windows.py` for the maximizing residue classes in the five rows, then `python3 -B Coefficients.py` with SymPy 1.14.0 for the first terms of the coefficient formula.
- Run `python3 -B Sieve.py` for rational checks of the enlarged divisor ranges, gain, and a finite example of the Selberg identities. The program takes the cited enclosure for the sifting limit as input. The prime distribution and sieve arguments are analytic.
- Run `python3 -B Cuts.py` with Python 3.10 or later for the exact lower sums and upper costs in Section 16. The sieve theorems and the cited enclosures for their parameters are inputs. All divisions in the inner sums round down at the indicated scales.
- Run `python3 -B Examples.py` and `python3 -B Loss.py` for the arithmetic of the field construction, the quaternion matrices and examples of the loss formula.
- Run `lake env lean -DwarningAsError=true /absolute/path/to/Blocks.lean` with the same Mathlib checkout as above. This checks four algebraic implications used in Section 16. The limiting process, integral estimates and group constructions are outside the formalization.
- Run `python3 -B Minimax.py` alongside `Loss.py` with Python 3.10 or later to compare the divisibility lists in Section 18 and reproduce 72 weighted comparisons. The group and field arguments are proved in the paper.
- Verify the distributed files using `shasum -a 256 -c SHA256SUMS`. Compile in a fresh directory with three passes of `pdflatex -no-shell-escape -halt-on-error Characters.tex`.

The manuscript and exposition are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
