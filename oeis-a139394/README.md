# The 6k+1 primes do overtake the 6k−1 primes: OEIS A139394 goes negative

A disproof of the conjecture in [OEIS A139394](https://oeis.org/A139394) (Zak Seidov, 2008),
which is also the [Left to Solve](https://lefttosolve.com/p/oeis-a139394) problem
`oeis-a139394`.

**Setup.** List the $k\ge1$ for which $6k-1$ is prime ($1,2,3,4,5,7,\dots$,
[A024898](https://oeis.org/A024898)) and the $k$ for which $6k+1$ is prime
($1,2,3,5,6,7,\dots$, [A024899](https://oeis.org/A024899)). Let

$$a(n)=(\text{$n$-th }k\text{ with }6k+1\text{ prime})-(\text{$n$-th }k\text{ with }6k-1\text{ prime}).$$

So $a(n)>0$ says the $n$-th prime of the form $6k+1$ comes later than the $n$-th prime of
the form $6k-1$.

**Conjecture (Seidov).** $a(n)>0$ for all $n$ except $n=1,2,3,6,24$, where $a(n)=0$.

**Answer: false.**

> **Counterexample.** For $n=11669295395$,
>
> - the $n$-th prime $6k+1$ is $608981813017$, with $k=101496968836$;
> - the $n$-th prime $6k-1$ is $608981813123$, with $k=101496968854$;
>
> so $a(n)=-18$. This is the least $n$ at which the conjecture fails.

Both halves of the conjecture fail. $a(n)<0$ for the 17 values
$n=11669295395,\dots,11669295411$, and $a(n)=0$ at $n=11669295412$ and $11669295413$ (the
twin primes $608981813927,929$ and $608981813939,941$). Up to $k=1.02\cdot10^{11}$ there are
$5855093$ values of $n$ with $a(n)<0$ and $1068$ with $a(n)=0$.

## Why

$a(n)<0$ means that when the $n$-th prime $\equiv1\pmod 6$ arrives, fewer than $n$ primes
$\equiv5\pmod6$ have appeared. This is the prime number race modulo 3. Primes
$\equiv2\pmod3$ lead for a very long time (Chebyshev's bias), but not for ever: Bays and
Hudson (*Details of the first region of integers x with π₃,₂(x) < π₃,₁(x)*, Math. Comp. 32
(1978)) found that the first $x$ at which the primes $\equiv1\pmod3$ are ahead is
$x=608981813029$. The count for $2\pmod3$ includes the prime 2, which is not of the form
$6k-1$, so in terms of $6k\pm1$ the $6k+1$ primes get ahead one prime earlier, at
$608981813017$. That is the counterexample. The conjecture is a statement about this race
that predates anyone connecting the entry to it.

## How it was checked

All steps use exact integer arithmetic.

1. **Exhaustive sieve** (`sieve.c`): a segmented sieve over all $k\le1.02\cdot10^{11}$,
   tracking both counts and reporting every $n$ with $a(n)\le0$. It reproduces
   $\pi(10^{9})$, $\pi(10^{10})$, $\pi(10^{11})$, finds exactly the five known zeros and no
   negative value before $n=11669295395$. This is the basis for "least". The run was done
   twice (by the helper agent and again by the referee).
2. **Independent count, no sieve of the range** (`count.py`): a combinatorial
   (Lucy–Hedgehog) computation of $\pi(x)$ and of $\pi(x;3,1)-\pi(x;3,2)$ gives

   | $x$ | $\pi(x)$ | primes $6k+1\le x$ | primes $6k-1\le x$ |
   |---|---|---|---|
   | $608981813017$ | $23338590791$ | $11669295395$ | $11669295394$ |
   | $608981813123$ | $23338590793$ | $11669295396$ | $11669295395$ |

   So $608981813017$ is the $n$-th prime $6k+1$ and $608981813123$ is the $n$-th prime
   $6k-1$ for $n=11669295395$.
3. **Agreement with the literature.** [A297005](https://oeis.org/A297005) records that the
   prime $608981813029$ has index $23338590792$ and is the first prime at which
   $\pi(x;3,2)-\pi(x;3,1)=-1$, matching the table.

       cc -O2 -o sieve sieve.c && ./sieve 102000000000   # about 7 min
       python3 count.py 608981813017 608981813123  # needs numpy; about 20 s

## Credit and prior work

Found by a Claude helper agent; refereed by Claude. The OEIS entry has only the conjecture.
No other OEIS entry refers to it, the Left to Solve repository has no proof or reduction for
it, and a web search found nothing. The underlying phenomenon is the known mod 3 prime race;
what is new here is only the observation that it refutes this conjecture, and the exact
first failure. Not formalized: a Lean proof would need prime counts to $6\cdot10^{11}$.
