Exact central values for "Prescribed valuations of twisted central values
in cyclic towers of prime power degree" (31 December 2026)

Files
  mslib.py               exact normalized central values theta_psi from modular symbols
  certify_quartic.py     Table 1: the two quartic fields (conductors 19993 and 110249)
  certify_quadratic.py   Proposition 11(2): 60 quadratic twists, primes l = 1 mod 168, l < 30000
  certify_cubic.py       Table 2 and Proposition 11(3),(4): cubic twists of four curves
  certify_quartic.log, certify_quadratic.log, certify_cubic.log
                         output of the three scripts as run for the paper

Requirements
  Python 3.10 or later (run for the paper with Python 3.15.3)
  the Python package cypari2, version 2.2.9, which contains the PARI library, version 2.19.1
  no other packages; no network access is needed after installation
  memory: each script asks PARI for a stack of 3 GB and uses far less

Commands, from this folder
  python3 -m venv venv
  venv/bin/pip install cypari2==2.2.9
  venv/bin/python certify_quartic.py   > certify_quartic.log
  venv/bin/python certify_quadratic.py 30000 > certify_quadratic.log
  venv/bin/python certify_cubic.py     > certify_cubic.log

  Run with assertions enabled (do not pass -O). Each script ends with the line
  "ALL ASSERTIONS PASSED" and stops with an error otherwise. PARI prints one
  line about its stack size; the logs here omit it.

Approximate running times on a laptop
  certify_quartic.py     10 seconds
  certify_quadratic.py   1 minute
  certify_cubic.py       6 minutes

What is checked
  All values theta_psi are computed in exact arithmetic as elements of Q[zz]/Phi_d(zz),
  zz a primitive d-th root of unity. The normalization of the modular symbol is checked
  against numerical values of g(psibar) L(E,psi,1)/Omega at conductors 13 and 17 (20 digits)
  and through the quadratic twists at conductors 2689 and 19993.
  certify_quartic.py asserts the 2-adic valuations (2,2) and (2,4) of Table 1 and the
  splitting of 2, 3, 7 in both quartic fields.
  certify_quadratic.py asserts, for each prime, that theta is an integer, that theta = 0 or
  v_2(theta) is even and at least 2, and that v_2(theta) = 2 exactly when the 2-Selmer group
  of the quadratic twist is zero. The Selmer rank is r_2 + s in the output of ellrank.
  certify_cubic.py asserts, for every prime: theta = 0 or nu >= r + c; nu = r mod 2; and for
  r = c = 0 that nu >= delta with nu = 0 exactly when delta = 0. It also asserts irreducibility
  of E[3], surjectivity of the mod 3 representation, the value of L(E,1)/Omega for the curves
  of rank zero, for the curve of conductor 37 that L'(E,1) = Omega * h(P) for P = (0,0) and that
  P is not divisible by 3, and the
  one-ramified-prime examples (conductors 523, 4483, 8011 for the curve of conductor 11 and
  2287 for the curve of conductor 17).

The computations are exact but rely on the correctness of the PARI library. They assume
none of the theorems taken as given in the paper. The conclusions about Tate-Shafarevich
groups drawn from them in Section 6.2 of the paper do assume those theorems.
