# Cyclic Selmer stability ordered by conductor

Dev Pratap Singh · 29 December 2026 · Preprint

Fix an elliptic curve over a number field, an odd prime p with irreducible residual representation and a degree q = pᵏ. Count cyclic fields by absolute conductor norm, omitting extensions ramified at p or at the bad places. Stability means that restriction on the p-Selmer group is onto.

Theorem 1 gives an asymptotic with an explicit positive leading constant. For a surjective residual image over the rationals, the stable proportion is asymptotic to

    C (log X)^(−kp/(p²−1)) (log log X)^s

where s is the base p-Selmer dimension. The proof includes arbitrary residual images subject to irreducibility and treats the case with a quadratic commutant separately. For a zero base group and prime degree over the rationals under the assumptions of [Pathak and Ray](https://arxiv.org/abs/2504.15945), the exponents agree with theirs. The positive-base calculation requires the joint distribution of localization rows. The paper credits [Wood](https://arxiv.org/abs/0811.3774) and [Tavernier](https://arxiv.org/abs/2407.14341) for abelian field counting and [Shaibat](https://hexagonmath.org/pdf/2612.03059v1) for the Frobenius commutator method.

Theorem 2 gives the limiting distribution of the abelian group (σ − 1)Y for a generator σ acting on the full primary group Y, conditional on stability. It requires a residual transvection over K(μ_q). When p is at least five and the base primary group is finite with c cyclic factors, the probability of trivial action tends to p^((1−k)c). Stability implies constant rank. Failure of stability alone says nothing conclusive about a rank jump.

## Reproduction

Compile Selmer-Conductors.tex three times with pdfLaTeX. Run the finite checks with Python 3.10 or later and assertions enabled.

    python3 Check-Conductors.py

The tests enumerate residual types, lifts of trace digits, inert partially ramified rows and rank events over a quadratic coefficient field. They count 454,896 surjections from (ℤ/9ℤ)³ to (ℤ/9ℤ)² and 314,928 surjections from (ℤ/27ℤ)² to itself. The action test uses the indicated model trace weights at 3. It checks the counting formula and assumes no arithmetic universality of those weights at 3. The tests do not compute Selmer groups or verify the asymptotic formally.
