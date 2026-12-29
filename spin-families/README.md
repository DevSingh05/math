# One ramified prime in cyclic extensions of 2-power degree

Dev Pratap Singh · 29 December 2026 · Preprint

Theorem 1 constructs a sequence of elliptic curves over the rationals with different j-invariants and the same cyclic cubic 2-division field. With at most one exception, every fixed member works for every power q of two greater than one and every finite set of places required to split. A set of primes of positive upper density gives cyclic fields of degree q with that prime as conductor, rank zero and full 2-primary Tate–Shafarevich group (ℤ/qℤ)² with trivial action. All the lower layers work too.

The last subsection gives two explicit curves. At least one has the property for all specifications. The proof leaves open which member succeeds and whether both do. The prime set may change with q and the splitting conditions. The conclusion uses upper density among all rational primes. Corollary 7 gives relative natural density 15/32 for a difference of twist dimensions on the common splitting set. Corollary 8 establishes simultaneous realization on any finite list of distinct curves after a finite deletion. Proposition 6 supplies a set of positive natural density for the paired alternative.

Corollary 2 allows additional partial ramification indices. With one full pair and m − 1 smaller pairs, exactly m ramified primes suffice for these curves under the stated splitting and action requirements. The [earlier general construction](https://devsingh05.github.io/math/results/paired-sha/) used at most m + 1 in this case. The proof applies the [first-layer criterion](https://devsingh05.github.io/math/results/sharp-support/), the quadratic descent description of [Friedlander, Iwaniec, Mazur and Rubin](https://arxiv.org/abs/1110.6331) and a [prime-values theorem of Heath-Brown and Moroz](https://doi.org/10.1112/S0024611503014497).

## Reproduction

Run pdfLaTeX three times on Spin-Families.tex. For the finite checks use Python 3.8 or later, without optimization.

    python3 Check-Spin.py

The script uses the standard library. It verifies two disjoint sets of auxiliary primes, including all designated local symbols, the two larger primality certificates, dyadic exclusions, the finite spin correction and the identities for 192 pairs of determinant-one lifts modulo eight. The assertions concern arithmetic inputs and finite identities. The infinite conclusions and group identifications use the mathematical arguments in the paper. No formal verification is claimed.
