# Signed Jacobi indices in prime-power cyclotomic towers

Dev Pratap Singh · 28 December 2026 · Preprint

At level 49, a prime congruent to 1 modulo 49 can give four indices. The values 4214, 602, 98 and 14 have relative frequencies 1, 6, 42 and 252 out of 301. The two factors in the denominator of the index formula come from a relative ideal class and a power residue symbol.

## Reading the result

- Theorem 1 gives the index and its distribution in each progression at every odd prime-power level. Lemma 4 identifies the entire torsion intersection.
- Theorem 6 treats the joint law, eventual stabilization after normalization and independence across distinct base primes.
- Theorem 7 proves a limiting law. The limiting random variable has infinite moments of every order greater than one.

The earlier [uniform bound](https://devsingh05.github.io/math/results/jacobi-index/) still applies. In particular its projected estimate already implies 186 at level 31 for residue degree 15. The unrestricted maximum 558 concerns a larger set of primes.

## Reproduction

Compile Jacobi-Towers.tex three times with pdfLaTeX. The PDF is the typeset article. With Python 3.10 or newer and SymPy installed, run both commands with assertions enabled.

    python3 check_jacobi_towers.py
    python3 check_nonsplit.py

The first script checks 16 projected lattices and nine signed-product identities by direct counts over prime fields. The second checks two identities over cubic extensions of finite fields. These are finite tests. The distribution and limit statements depend on the written proofs.
