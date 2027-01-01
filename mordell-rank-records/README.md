# The smallest Mordell curves of rank 8 and 9

Dev Pratap Singh · 1 January 2027 · [Paper](Mordell.pdf) · [LaTeX](Mordell.tex)

For a nonzero integer k let E_k be the Mordell curve y² = x³ + k. What is the smallest k for which E_k has a given rank?

## Results

1. **No hypothesis.** E_k has rank at least 8 for k = 925219837, 1546290924 and 2396616764. The smallest previously published positive k of rank 8 was 1632201497. Five new values of rank at least 9 are also given.
2. **Minima for rank 8.** Assuming the two results below, the smallest k > 0 of rank 8 is 925219837, and the smallest k > 0 with E_{−k} of rank 8 is Womack's 2520963512.
3. **Minima for rank 9.** Under the same assumptions, the values 105464265721 and −44865147851 found by Elkies in 2009 are the minima for rank 9.
4. **Census.** All 730 sixth-power-free k with |k| ≤ 2520963512 and rank at least 7, with their ranks.

## What is taken as given

The Riemann hypothesis for L(E, s) and the inequality rank E(Q) ≤ ord_{s=1} L(E, s) for elliptic curves over the rationals, from OpenAI's preprints of 19 December 2026. Both are unrefereed. Result 1 does not use them.

## Earlier work

- Gebel, Pethő and Zimmer settle ranks 0 to 5; Womack's 2-descents settle rank 6 and give the earlier records for ranks 7 to 12.
- Guillochon (September 2026) proved without hypothesis that Womack's rank 7 values are the minima.
- Elkies (Number Theory List, 30 December 2009) found the rank 9 values above; see also Sutherland's table in Kim and Murty.
- The method is the explicit-formula bound of Mestre, as used by Bober.

## Verification

`cert/` holds the scan program, the point certificates, all logs and the commands to rerun them; `cert/README.txt` says which file proves which statement.
