# Goldbach endpoints are rare: a bound for OEIS A301776

A partial result on the conjecture in [OEIS A301776](https://oeis.org/A301776)
(Marcin Barylski, 2018), which is also the
[Left to Solve](https://lefttosolve.com/p/oeis-a301776) problem `oeis-a301776`.

**Setup.** Call a prime $p$ a *Goldbach endpoint* if every even number $n$ with
$2<n\le2p$ is a sum of two primes that are both at most $p$. The known ones are

$$2,\ 3,\ 5,\ 7,\ 13,\ 19,\ 109.$$

**Conjecture (Barylski).** There are no others. Left to Solve asks for the weaker statement
that there are finitely many.

**What is shown here.** Not finiteness. Only that endpoints are very rare:

> **Theorem.** Let $E(x)$ be the number of Goldbach endpoints up to $x$. There is an
> absolute constant $c>0$ with
>
> $$E(x)\ll x\,\exp\bigl(-c\sqrt{\log x}\bigr).$$

This is smaller than $x/(\log x)^A$ for every $A$. For comparison, a fixed number $j$ of
forced primes just below $p$ (as in the earlier Left to Solve reduction) gives
$x/(\log x)^{j+1}$.

## Idea

The even numbers just below $2p$ can only be written using primes just below $p$. For
example $2p-2=q+s$ with odd primes $q,s\le p$ forces $\{q,s\}=\{p,p-2\}$, so an endpoint
$p>3$ is the larger of a pair of twin primes. Going down $H$ steps, the $H+1$ even numbers
$2p,2p-2,\dots,2p-2H$ need at least $\sqrt{H+1}$ primes in the short interval $[p-2H,p]$.
With $H$ a small multiple of $\log x$, that many primes in an interval of that length is
far more than usual, and a sieve bounds how often it happens.

## Proof

Fix a small $\varepsilon>0$, let $H=\lfloor\varepsilon\log x\rfloor$ and consider endpoints
$p$ with $\sqrt x<p\le x$.

**Step 1 (a cluster of primes).** If $q+s=2p-2t$ with $0\le t\le H$ and $q,s\le p$, then
$q,s\ge p-2H$. If $[p-2H,p]$ contains $T$ primes, they give at most $T^2$ ordered pairs,
and the $H+1$ targets need different pairs. So $T^2\ge H+1$. Put
$k=\lfloor\sqrt H\rfloor$: there are $k$ distinct offsets $d\in[0,2H]$ with $p-d$ prime.

**Step 2 (a sieve bound, uniform in the dimension).** Let $A$ be a set of integers in an
interval of length $N$ that avoids at least $k$ residue classes modulo every prime $\ell$
with $y<\ell\le z$, where $y\ge\max(k,2)$ and $z=N^{1/(Dk)}>y$ for a large absolute
constant $D$. Then

$$|A|\le C\,N\left(\frac{Ck\log(2y)}{\log N}\right)^{k}\tag{1}$$

with $C$ absolute. Proof: Montgomery's large sieve gives $|A|\le(N+Q^2)/L$ with
$L=\sum_{d\le Q}g(d)$, where $g$ is supported on squarefree products of these primes and
$g(\ell)=k/(\ell-k)$. Let $V=\sum_dg(d)=\prod_{y<\ell\le z}(1-k/\ell)^{-1}$. Under the
probability measure $g(d)/V$ each prime divides $d$ independently with probability
$k/\ell$, so by Mertens

$$\mathbb E\log d=\sum_{y<\ell\le z}\frac{k\log\ell}{\ell}\le C_0k\log z\le\tfrac18\log N.$$

By Markov, at least half of the mass has $d\le\sqrt N$, so $L\ge V/2$ at $Q=\sqrt N$ and
$|A|\le4N/V$. Finally $(1-k/\ell)^{-1}\ge(1-1/\ell)^{-k}$ and Mertens' product give
$V\ge\bigl(c_0\log z/\log(2y)\bigr)^k$, which is (1).

**Step 3 (which offsets are possible).** Let $W$ be the product of the primes up to $2H$.
By Chebyshev $W\le e^{C_1H}$, so $W\le\sqrt x$ once $\varepsilon$ is small. Fix a residue
$r$ mod $W$ and consider endpoints $p\equiv r$. Each $p-d$ is a prime larger than $2H$, so
$d$ lies in

$$U_r=\{0\le d\le2H:\gcd(r-d,W)=1\}.$$

By (1) with $k=1$, $|U_r|\ll H/\log H$ uniformly in $r$. So the number of ways to choose
the $k$ offsets is at most $\binom{|U_r|}{k}\le\bigl(C_2H/(k\log H)\bigr)^k$.

**Step 4 (count for fixed offsets).** Fix offsets $d_1,\dots,d_k$ and write $p=r+Wm$; $m$
runs over an interval of length $N\le x/W+2$, and $\log N\gg\log x$. For a prime $\ell$
with $2H<\ell\le N^{1/(Dk)}$, the numbers $r+Wm-d_i$ are primes larger than $\ell$, so $m$
avoids $k$ residue classes mod $\ell$; they are distinct because $W$ is invertible and the
$d_i$ differ by less than $\ell$. By (1) with $y=2H$ the number of such $m$ is at most

$$C\,N\left(\frac{C_3k\log H}{\log x}\right)^{k}.$$

**Step 5 (sum up).** Multiplying by the number of offset choices and summing over the $W$
residues, with $WN\ll x$,

$$E(x)\le\sqrt x+C_4\,x\left(\frac{C_5H}{\log x}\right)^{k}\le\sqrt x+C_4\,x\,(C_5\varepsilon)^k.$$

Choose $\varepsilon$ with $C_5\varepsilon\le\tfrac12$. Since $k\asymp\sqrt{\log x}$, the
theorem follows. $\blacksquare$

The proof uses only the $H+1$ even numbers nearest $2p$, so the same bound holds for primes
satisfying just that part of the condition.

## What was checked, and how

- **Proof.** Written proof above; found by Codex, refereed by Claude. It relies on two
  standard tools: Montgomery's arithmetic large sieve and the Chebyshev–Mertens estimates.
- **Step 1 in Lean.** `TerminalPrimes.lean` proves $H+1\le T^2$ from the Left to Solve
  definition. It imports that statement (`OMAStatements.S_oeis_a301776`) and builds inside
  the [Left to Solve repository](https://github.com/lefttosolve2/open-math-agents).
- Steps 2 to 5 are not formalized.

## Prior work checked

The OEIS entry states the conjecture, checked there for the first $10^5$ primes. The Left
to Solve repository has a reduction (`oeis-a301776.R1`) restricting $p$ to three residue
classes mod 210 with several forced primes below $p$, and no proof. Bounds of this type for
many primes in a short interval are standard (Gallagher, *On the distribution of primes in
short intervals*, Mathematika 23 (1976)); we found no statement of such a bound for this
sequence. Finiteness remains open.
