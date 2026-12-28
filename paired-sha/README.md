# Prescribing the full p-primary Tate–Shafarevich group in cyclic extensions

Dev Pratap Singh · 28 December 2026 · Preprint

Fix a global field and an elliptic curve whose mod-p representation is irreducible and whose p-Selmer group is zero. The prime must differ from the characteristic. Fix a cyclic extension degree q that is a positive power of p.

For every finite abelian p-group B killed by q, Theorem 1 constructs infinitely many fields of that degree with full p-primary Tate–Shafarevich group B ⊕ B, trivial Galois action and rank zero. At intermediate degree d, replace B by (q/d)B.

## How many ramified places?

Let m be the minimum number of generators of B. Count how many cyclic factors in its elementary divisor decomposition have order q.

- Two or more such factors give a construction with m places, the minimum.
- No such factors give a construction with m + 1 places. Proposition 2 proves optimality with the enlarged splitting condition.
- Exactly one such factor leaves a gap. The lower bound is m and the construction uses m + 1.

These minima concern the split family in Proposition 2. The argument gives no general bound on discriminants.

## Reproduction

Compile Paired-Sha.tex three times with pdfLaTeX. The PDF is the typeset article. Run the finite checks with Python 3 and assertions enabled.

    python3 Check-Ramification.py

The checks test finite algebra used in the proof. They do not construct number fields or calculate the Tate–Shafarevich group of a particular curve. The paper uses written proofs and has no Lean formalization.
