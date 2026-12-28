# Minimal ramification for prescribed Tate–Shafarevich groups

Dev Pratap Singh · 28 December 2026 · Preprint

Let E be an elliptic curve over a global field of characteristic different from p. Assume E[p] is irreducible and the base p-Selmer group is zero. Fix a cyclic extension of degree q, a positive power of p, split at the archimedean and bad places and those over p.

Theorem 1 gives necessary and sufficient conditions for rank zero and trivial action on the entire p-primary Tate–Shafarevich group with two cyclic factors of order e for each ramification index e. The tests concern local e-torsion, unique prolongation and one isogeny Selmer group over the base field. The conclusion includes all intermediate groups and the restriction and corestriction maps.

## One full place

The [earlier paper](https://devsingh05.github.io/math/results/paired-sha/) leaves a gap of one ramified place when exactly one of the prescribed indices equals q. The following cases attain the lower bound.

- Theorem 2 treats constant curves with irreducible E[2] over a rational function field in odd characteristic for every power of two q greater than one. Any prescribed finite set may split. The field count includes infinity among the splitting conditions.
- Theorem 3 treats elliptic curves over the rationals with cyclic cubic 2-division field whose totally positive units are squares. It covers degree two with one ramified prime and degree four with one full prime and at least one partial prime. The quadratic case uses Friedlander, Iwaniec, Mazur and Rubin.

For the curve in equation (17), the quartic field of conductor 19993 gives one ramified prime and full 2-primary group (ℤ/4ℤ)². This is an individual example. Infinitude for quartic fields with one ramified prime over the rationals remains outside these results.

## Reproduction

Compile Sharp-Support.tex three times with pdfLaTeX. Run the examples with Python 3.8 or later and assertions enabled.

    python3 Check-Support.py

The script uses only the standard library. It checks the cubic arithmetic, dyadic exclusions, two quartic examples and the degree-twelve polynomial over the field with seven elements. The proofs give the global group identifications. The script does not compute Selmer groups. There is no formal proof assistant verification.
