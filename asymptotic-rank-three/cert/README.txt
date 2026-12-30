Verification material for "A chain inequality in the asymptotic spectrum of tensors, upper triangular 2x2
matrices, and the 3x3x3 tensors of asymptotic rank three" (31 December 2026).

Exact checks (part of the paper's finite verifications)
  verify_structures.py   pure Python 3.            python3 -I verify_structures.py   -> verify_structures.out, structures_cert.json
  certify.py             needs python-flint.       python  -I certify.py             -> certify.out
  s1_degeneration.py     pure Python 3.            python3 -I s1_degeneration.py     -> s1_degeneration.out

Floating-point consistency tests (not used in any proof; need numpy and scipy)
  sanity_bt.py, sanity_tomar.py, sanity_adversarial.py (import gideal.py), sanity_inc.py (imports potentials.py)
  outputs: sanity_*.out

In weight vectors printed by certify.py the nine entries are (x0,x1,x2,y0,y1,y2,z0,z1,z2).
