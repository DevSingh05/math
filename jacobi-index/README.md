# A sharp index bound for signed Jacobi sums

Dev Pratap Singh · 28 December 2026

Theorem 1 gives the sharp uniform bound and divisibility. Proposition 3 identifies the missing divisor classes. Theorem 4 describes variation with Frobenius and Theorem 5 gives a criterion at odd prime levels. Theorem 6 gives the complete level-23 classification.

Jacobi-Index.tex is a standalone AMS LaTeX article with an inline bibliography. Build three times with pdflatex. The PDF is the typeset version. The following programs run with Python 3 and assertions enabled. SymPy is required for the exact algebra.

- Index691.py checks the lattice and the norm certificate for the example.
- Check691Independent.py uses a second computation, including the mod-3 witness.
- JacobiPrincipal161.py checks signed principal values on six small levels.
- Level23.py checks the projected lattice and compares two classical splitting tests through 100,000.

These are finite checks. The proofs and their hypotheses are given in the article.
