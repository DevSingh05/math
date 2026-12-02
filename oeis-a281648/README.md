# A counterexample to the conjecture in OEIS A281648

[OEIS A281648](https://oeis.org/A281648) (Seiichi Manyama, 2017): a(n) is the numerator of the
Bernoulli number B(2n), reduced mod n. The entry conjectures:

> a(n) ≡ n − 1 (mod n) if and only if n = 6, 10 or n = 2^k for k ≥ 0. This is true for n ≤ 1024.

**The conjecture is false.** For n = 3330 = 2 · 3² · 5 · 37,

    numerator(B(6660)) ≡ 3329 (mod 3330),

and 3330 is not 6, 10 or a power of 2. It is the smallest counterexample: for every other
n ≤ 3400 the conjecture holds.

## Check it

    pip install sympy
    python verify.py          # about 6 minutes; pass a larger limit as an argument to go further

The script computes each B(2n) exactly as a fraction, reproduces the 31 terms listed in the OEIS
entry, and prints every n ≤ 3400 with a(n) = n − 1:

    n <= 3400 with a(n) = n - 1: [2, 4, 6, 8, 10, 16, 32, 64, 128, 256, 512, 1024, 2048, 3330]
    predicted by the conjecture:   [2, 4, 6, 8, 10, 16, 32, 64, 128, 256, 512, 1024, 2048]
    extra: [3330]  missing: []

The numerator of B(6660) has 17,287 digits. A second program, which builds the Bernoulli numbers
from the integer tangent numbers instead of using a library routine, gives the same residue, and
finds no other counterexample for n ≤ 31680.

There is no Lean proof here: the statement is a single exact computation with a 17,000-digit
integer, and the script above is the verification.

## Prior work

On 2026-11-27 I looked for an earlier report and found none in the OEIS entry and its revision
history, on GitHub, or by web search. If one exists, please open an issue and I will credit it.

## Credits

Found on 2026-11-27 by Dev Pratap Singh in a computational screen of open OEIS conjectures. The
search and the checks were produced with AI assistance (Claude, Anthropic). MIT license.
