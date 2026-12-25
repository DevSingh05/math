# The 15:14:13 conjecture: prime last digits in three neighbouring bases

Dev Pratap Singh, 25 December 2026. Paper: [Prime-Digits.pdf](Prime-Digits.pdf) (32 pages), source [Prime-Digits.tex](Prime-Digits.tex). Also on Hexagon as [hexagon:2612.07640](https://hexagonmath.org/2612.07640).

**Status: the conjecture is open.** The paper states it, proves partial results towards it, and reports counts over every prime below $10^{11}$.

## The question

Take a prime $p$. Put $n=\lfloor\sqrt p\rfloor$ and $m=\lfloor p^{1/4}/3+\tfrac12\rfloor$, and look at the three consecutive bases

$$b_a=n+3m+a,\qquad a=0,1,2.$$

The last digit of $p$ in base $b_a$ is the remainder $d_a=p \bmod b_a$. How often is that digit itself a prime?

Example: $p=107$ has bases $13,14,15$ and digits $3,9,2$, so two of the three digits are prime. For $p=113$ the same bases give $9,1,8$, so none is.

## The conjecture

Let $C_a(X)$ be the number of primes $p\le X$ whose digit $d_a$ is prime, and let

$$C=\prod_{\ell\ge5\text{ prime}}\Bigl(1+\frac1{\ell(\ell-1)}\Bigr)=1.110626\ldots,\qquad (v_0,v_1,v_2)=(15,14,13).$$

**Conjecture.** For each $a$, as $X\to\infty$,

$$C_a(X)\sim M_a(X),\qquad M_a(X)=\frac{C\,v_a}{4}\cdot\frac{X}{(\log X)^2}.$$

So the three counts should be in limiting ratio $15:14:13$, that is, shares $15/42$, $14/42$, $13/42$.

Where the numbers come from: each interval between consecutive squares splits into two halves according to a carry $K\in\{1,2\}$. Parity doubles the weight of the half with $K$ odd, and a repeated root modulo 3 gives a factor $5/4$ unless $K\equiv 2a \pmod 3$. The two halves contribute $(10,10,8)$ and $(5,4,5)$, which add to $(15,14,13)$.

## What the paper proves

All of these are at the bases exactly as defined above.

| Result | Statement |
|---|---|
| Upper bound (Theorem 1.2) | $\limsup C_a(X)/M_a(X)\le 2/\gamma_*<3.220$. A shorter sieve argument gives $4$. |
| Almost-prime digits (Theorem 1.2) | The number of primes $p\le X$ whose digit has at most three prime factors is at least $1.6\,M_a(X)$ in the limit. |
| Rough digits (Theorem 1.2) | An asymptotic for the number of primes whose digit has no prime factor below $(\log X)^2$. |
| Semiprime inputs (Theorem 1.3) | If the input is a product of two primes, one of them between $N^\alpha$ and $N^\beta$ with $0<\alpha<\beta<1/8$, the count of inputs with prime digit has an asymptotic with the conjectured constants $C v_a/4$. |
| Perturbed bases (Theorem 1.4) | If $3m$ is shifted by a slowly growing offset, or $p^{1/4}$ is scaled by $\lambda$, the corresponding asymptotic holds for almost every choice of the parameter. Neither statement reaches the original bases. |
| Conditional | The conjecture follows from the multivariable Bateman-Horn conjecture of Destagnol and Sofos (their Conjecture A.3), and separately from a fourth-moment hypothesis on prime pairs. That hypothesis is strong: it implies a zero-free half-plane for the zeta function. |

The upper bound $3.220$ and the semiprime theorem both rest on a bilinear (Type II) estimate over the rounding cells, Theorem 6.1 of the paper.

**Not proved:** the conjecture itself, and even a lower bound of the right order for $C_a(X)$.

## Numerical evidence

Write $\widehat v_a=42\,H_a/(H_0+H_1+H_2)$ for hit counts $H_a$; the conjecture predicts $(15,14,13)$.

| Range | $\widehat v_0$ | $\widehat v_1$ | $\widehat v_2$ | Source |
|---|---|---|---|---|
| all 4,118,054,813 primes below $10^{11}$ | 15.0152 | 13.9959 | 12.9889 | paper, Table 1 |
| all primes below $3\times10^{8}$ (independent recount) | 15.071 | 13.968 | 12.960 | [checks/count_primes.py](checks/count_primes.py) |
| semiprimes $uv\le10^{11}$, $v$ a fixed prime from 5 to 31 | 15.040 | 14.002 | 12.958 | [checks/count_semiprimes.py](checks/count_semiprimes.py) |

The ratios settle faster than the absolute size: at $3\times10^8$ the counts are still about 26% above $M_a(X)$, and that excess shrinks slowly as $X$ grows.

## How this was checked

- The proofs in Sections 3 to 11 and the appendix were checked by independent AI referees. Each reported the arguments correct as written. Most of the small corrections they listed are in this version; a notation clean-up and a few optional remarks are not.
- The cited theorems the proofs depend on (Koukoulopoulos, Matomäki and Zuniga Alterman) were read in the original papers and are used within their stated hypotheses.
- The constants were recomputed: $2/\gamma_*=3.21903$, and the lower-bound constant is $1.69$ (the paper states the safe value $1.6$).
- A search for earlier work found no previous statement of this three-base prediction. Related results are discussed in Section 1.3 of the paper.
- **No number theorist has read the proofs yet.** Treat the theorems as unrefereed.
- The large runs behind the paper's tables were not rerun here. The two scripts in `checks/` are independent recounts, and the full programs for the tables are not in this folder yet.

Astra was involved in the heavy computation and drafting of this paper.

## Files

- `Prime-Digits.pdf`, `Prime-Digits.tex`: the paper.
- `checks/count_primes.py`, `checks/count_primes_3e8.txt`: recount over all primes below $3\times10^8$ (a few seconds).
- `checks/count_semiprimes.py`, `checks/count_semiprimes_1e11.txt`: semiprime count to $10^{11}$ (about two minutes).
