# Joint Selmer dimensions of quadratic twists

Dev Pratap Singh · 29 December 2026 · Preprint

[Paper](Joint-Twists.pdf) · [LaTeX](Joint-Twists.tex) · [Joint checks](Check-Joint.py) · [Spectrum checks](Spectrum.py)

The curves in this paper have the same cyclic cubic 2-division field and zero initial 2-Selmer group. Choose an integer d that is the product of N distinct primes, then twist every curve on a finite list by d. The paper determines the resulting vectors of 2-Selmer dimensions in two prime families.

## The same twist on several curves

Under the splitting conditions in (3), the dimensions are even, lie between 0 and 2N and differ by at most four. After excluding finitely many curves, every vector satisfying these restrictions occurs on infinitely many disjoint supports. The proof does not specify the exceptional set. The minimum support size for a nonzero allowed vector is half its largest entry. Theorem 2 prescribes the dimensions on all finite subproducts by a single Hermitian matrix. Corollary 6 applies this to full 2-primary Tate–Shafarevich groups over cyclic fields.

In the second family, primes satisfy fixed ray and congruence conditions. Theorem 9 allows every vector of even dimensions between 0 and 2N, without excluding any curves. Requiring complete splitting on every curve's 4-torsion restores the sharp spread of four for lists and supports of size at least two.

## The exact maximum for one curve

Fix the second family and let t count the supporting primes that fail to split completely in the 4-division field. [Mazur and Rubin, Proposition 3.3](https://arxiv.org/abs/0904.3709) gives an upper bound of 2N in this setting. By Theorem 10 the maximum is the largest even integer at most the smaller of 2N and 2N − t + 3. Every even value from zero up to the maximum occurs.

For ten primes, all ten failing to split on 4-torsion, the bound drops from 20 to 12 and 12 occurs. The residual 2-torsion still splits at all ten primes. These are Selmer dimensions. They do not by themselves give ranks of rational points.

## Reproduction

Compile Joint-Twists.tex with pdfLaTeX three times. Run both scripts with Python 3.10 or later, using the standard library and leaving assertions enabled.

    python3 Check-Joint.py
    python3 Spectrum.py

The first script checks the circulants, binary sign maps, dependence on earlier choices, local correction and rank constructions. The second exhausts the matrix data for one and two primes and tests the spectrum construction through N = 30. These are finite checks. The prime selections and the global arithmetic arguments are proved in the paper. No formal verification is claimed.
