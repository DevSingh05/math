# Two of Sun's "a(n) = 1 only for …" lists are incomplete (OEIS A269400, A272084)

Both entries (Zhi-Wei Sun, 2016) refine Lagrange's four-square theorem and conjecture exactly
which n have a unique representation. Each list misses a number.

| Entry | Conjectured: a(n) = 1 only for | Missing |
|---|---|---|
| [A269400](https://oeis.org/A269400) | n = 3, 15, 31, 39, 71, 79, 195, 311, 319, 403, 559, 591, 683, 719, 1031, 1439, 1643, 2519, 6879, 2^k, 2^(2k+1)·39 | **n = 231** |
| [A272084](https://oeis.org/A272084) | n = 2^k·q (q = 1, 3, 7) and 4^k·m (m = 21, 30, 38, 62, 70, 77, 142, 217, 237, 302, 382, 406, 453, 670) | **n = 3013** |

- A269400 counts ordered (w, x, y, z) with w, x, y ≥ 0, z > 0, n = w² + x² + y² + z² and
  6w²x² + 12x²y² + 52y²z² + 27z²w² a square. The only one for n = 231 is
  231 = 5² + 11² + 2² + 9², where the form equals 95481 = 309².
- A272084 counts ordered (x, y, z, w) ≥ 0 with z < w, n = x² + y² + z² + w² and
  4x² + 5y² + 20zw a square. The only one for n = 3013 is 3013 = 22² + 48² + 0² + 15², where
  the form equals 13456 = 116².

So the statement "a(n) = 1 only for n in the list" is false in both entries as written. The other
half of each conjecture, a(n) > 0 for all n > 0, is not affected: nothing here contradicts it.

Both numbers lie inside the range of the author's own tables (n ≤ 10000), so these are omissions
from the printed lists. For n < 3100 they are the only ones. The pattern of A272084's list
suggests that m = 3013 belongs with the 4^k·m family; that is an observation, not a claim.

## Check it

    python verify.py          # 20 seconds, no dependencies

The script reproduces the first 20 terms of each entry and prints every n < 3100 with a(n) = 1
outside the conjectured list: `[231]` and `[3013]`.

## Prior work

On 2026-11-27 I looked for an earlier report and found none in the two OEIS entries and their
revision histories, in Sun's paper *Refining Lagrange's four-square theorem* (arXiv:1604.06723,
which does not contain these lists), on GitHub, or by web search. If one exists, please open an
issue and I will credit it.

## Credits

Found on 2026-11-27 by Dev Pratap Singh in a computational screen of open OEIS conjectures. The
search and the checks were produced with AI assistance (Claude, Anthropic). MIT license.
