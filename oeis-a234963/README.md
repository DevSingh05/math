# A234963: the conjecture a(n) > 0 for n ≥ 180 fails at n = 28113

**Status: disproved, and checked in Lean 4.** The whole argument, including all 5964 Fermat tests, is kernel-checked: [Lean proof](https://github.com/DevSingh05/calc/tree/main/lean-a234963), built on GitHub Actions ([run 47769709848](https://github.com/DevSingh05/calc/actions/runs/47769709848)); `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`.

## The conjecture

Zhi-Wei Sun, in [OEIS A234963](https://oeis.org/A234963) (2014), with $\sigma$ the sum of divisors and $\varphi$ Euler's totient function:

> $a(n)$ is the number of ways to write $n = k + m$ with $k > 0$ and $m > 2$ such that $\binom{2\sigma(k) + \varphi(m)}{\sigma(k) + \varphi(m)/2} - 1$ is prime. Conjecture: $a(n) > 0$ for all $n \ge 180$.

The entry says the conjecture was verified for $n$ up to 10000.

## What is shown

**$a(28113) = 0$: for every $k$ with $1 \le k \le 28110$ and $m = 28113 - k$, the number $\binom{2\sigma(k) + \varphi(m)}{\sigma(k) + \varphi(m)/2} - 1$ is composite.**

No claim is made that 28113 is the least counterexample. For smaller $n$ the search stopped at the first probable prime, and the large ones are not proved prime.

## Why each number is composite

With $N = \sigma(k) + \varphi(m)/2$ the number is $\binom{2N}{N} - 1$, so it depends only on $N$, and many $k$ give the same $N$.

| | $n = 28113$ |
|---|---|
| values of $k$ | 28110 |
| distinct $N$ | 16137, from 3272 to 112450 |
| a prime factor is given | 10173 |
| fails a Fermat test (composite, no factor known) | 5964 |
| largest number | about 67,700 digits |

- **Prime factor.** The file gives a prime $p$ dividing $\binom{2N}{N} - 1$.
- **Fermat test.** For the rest, with $B = \binom{2N}{N} - 1$, we have $b^{B-1} \not\equiv 1 \pmod B$, which proves $B$ composite without giving a factor. Each of these was tested twice by separate programs: base 3 in C with GMP's binomial, then base 2 in Python with `math.comb`.

The whole list of $N$ was also recomputed from the definition by three separate programs (C, plain Python, sympy), with the same result.

## Checking it

[n28113.txt](n28113.txt) lists every $N$ with its reason.

```
python check.py            # about 6 minutes, plain Python
python check.py --fermat   # repeats all 5964 Fermat tests; about 15 core-hours, needs gmpy2
```

The first command recomputes the $N$ from the definition, checks that the file lists exactly those, and checks every prime factor. That covers 63% of the numbers. The other 37% rest on the Fermat tests, which the second command repeats.

## Relation to the known primes of this form

The $N$ with $\binom{2N}{N} - 1$ prime are [OEIS A066726](https://oeis.org/A066726), searched there up to $N = 100000$. None of its terms is among the 16137 values above. The check here does not rely on that list: every one of the 16137 numbers is shown composite directly, including the three with $N > 100000$ (100914, 104170, 112450).

## Is this surprising?

Not very. Only 53 values of $N$ below 100000 give a prime, and $n = 28113$ supplies about 16000 values of $N$ spread up to 112000, so primes among them are scarce. The conjecture needs at least one for every $n$, and for this $n$ there is none.

## Prior work

The OEIS entry (checked 6 December 2026) has no comment beyond the conjecture and the range checked by its author. The problem is listed as open on [Left to Solve](https://lefttosolve.com/p/oeis-a234963), with no proof, disproof or counterexample recorded there on that date. A web search found no report of a failure. Earlier counterexamples from the same family of Sun's conjectures: [A234309](https://github.com/DevSingh05/oeis-a234309), [A234359](../oeis-a234359), [A234388](https://github.com/DevSingh05/oeis-a234388).
