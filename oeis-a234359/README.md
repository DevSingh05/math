# A234359: N(8) = 5 fails at n = 35408 and n = 39280

**Status: disproved by computer search. Every case has a recorded reason; not checked in Lean.**

## The conjecture

Zhi-Wei Sun, in [OEIS A234359](https://oeis.org/A234359) (2013), with $\varphi$ Euler's totient function:

> For any integer $a > 1$ there is a positive integer $N(a)$ such that if $n > N(a)$ then $a^{\varphi(k)} + a^{\varphi(n-k)/2} - 1$ is prime for some $2 < k < n-2$. Moreover, we may take $N(2) = N(3) = \dots = N(6) = N(8) = 5$ and $N(7) = 17$.

## What is shown

The "moreover" part fails for $a = 8$:

**For $n = 35408$ and for $n = 39280$, the number $8^{\varphi(k)} + 8^{\varphi(n-k)/2} - 1$ is composite for every $2 < k < n-2$.**

So $N(8) = 5$ is false, and any valid $N(8)$ is at least $39280$. The first sentence of the conjecture (that some $N(8)$ exists) is not touched by this.

No claim is made that $35408$ is the least counterexample. The search ran over $n$ up to about 40,000 and for the other $n$ it stopped at the first probable prime; the large ones are not proved prime.

## Why each number is composite

The number depends only on the pair of exponents $(x, y) = (\varphi(k), \varphi(n-k)/2)$, and many $k$ give the same pair.

| | $n = 35408$ | $n = 39280$ |
|---|---|---|
| values of $k$ | 35403 | 39275 |
| distinct numbers | 34848 | 38596 |
| a prime factor below $2^{20}$ is given | 24783 | 27093 |
| an algebraic factor is given | 739 | 978 |
| fails a Fermat test (composite, no factor known) | 9326 | 10525 |
| largest number | about 32,000 digits | about 35,400 digits |

- **Prime factor.** The file gives a prime $f$ with $8^x + 8^y \equiv 1 \pmod f$.
- **Algebraic factor.** $t^5 + t - 1 = (t^2 - t + 1)(t^3 + t^2 - 1)$, and more generally $t^2 - t + 1$ divides $t^u + t^v - 1$ when $\{u, v\} \equiv \{1, 5\} \pmod 6$. With $g = \gcd(x, y)$ and $t = 8^g$ this gives a proper factor.
- **Fermat test.** For the rest, $2^{N-1} \not\equiv 1 \pmod N$, which proves $N$ composite without giving a factor. Each of these numbers was tested twice with different bases: a strong test to base 3 in the search, then a plain Fermat test to base 2 in a separate run. Seven of them have $x = y$ and are Mersenne numbers $2^{3x+1} - 1$ with $3x+1$ prime ($3x+1$ = 12097, 13921, 14401, 15121, 17137, 23761, 29401). Those pass any base-2 test whether prime or not, so they were retested to bases 5 and 7 and fail both; none of these exponents is in the list of Mersenne primes either.

## Checking it

[n35408.txt](n35408.txt) and [n39280.txt](n39280.txt) list every pair `x y` with its reason.

```
python check.py            # under a minute, plain Python
python check.py --fermat   # repeats all 19851 Fermat tests; many core-hours, needs gmpy2
```

The first command recomputes the pairs from the definition, checks that the files list exactly those pairs, and checks every prime factor and every algebraic factor. Those cover 72% of the numbers. The other 28% rest on the Fermat tests, which the second command repeats.

## Is this surprising?

Not very. A random number of this size and shape is prime with probability about 1 in 1000, and about 10 primes would be expected among the candidates for each of these $n$. Getting none has probability about $e^{-10}$, and the search went through tens of thousands of values of $n$, so a couple of such $n$ are about what chance predicts. The same reasoning suggests there are more further out.

## Prior work

The OEIS entry (checked December 2026) has no comment on $a = 8$ beyond the conjecture itself, and we found no paper or post reporting a failure. Earlier counterexamples from the same family of Sun's conjectures: [A234309](https://github.com/DevSingh05/oeis-a234309), [A234360](https://github.com/DevSingh05/oeis-a234360), [A234388](https://github.com/DevSingh05/oeis-a234388).

The search code is in [DevSingh05/calc](https://github.com/DevSingh05/calc) (`hunt2.py`, `exhaust.py`, `verify_exhaust.py`).
