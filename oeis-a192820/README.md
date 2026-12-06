# Derived Ramanujan primes: Noe's bound π(a(n)) ≤ 7n (an independent proof; not the first)

> **Priority.** This conjecture was proved before us, by the GitHub user diptobiswas on
> 30 November 2026 (links under "Credit and prior work"). We learned of it on 6 December
> 2026, after publishing this note; our first version wrongly said no proof existed. What
> follows is an independent proof by the same route and adds nothing to the status of the
> conjecture.

A proof of the conjecture in [OEIS A192820](https://oeis.org/A192820) (T. D. Noe, 2011),
which is also the [Left to Solve](https://lefttosolve.com/p/oeis-a192820) problem
`oeis-a192820`.

**Setup.** Let $\pi(x)$ count the primes up to $x$ and put $h(x)=\pi(x)-\pi(x/2)$, the
number of primes in $(x/2,x]$.

- The $k$-th *Ramanujan prime* $R_k$ is the least $m$ such that $h(y)\ge k$ for all
  $y\ge m$: $2, 11, 17, 29, 41,\dots$
- Repeat the construction with Ramanujan primes in place of primes. The $n$-th *derived
  Ramanujan prime* $a(n)$ is the least $m$ such that $(x/2,x]$ contains at least $n$
  Ramanujan primes for all $x\ge m$: $11, 41, 59, 97, 149,\dots$

**Conjecture (Noe).** $\pi(a(n))\le7n$ for all $n$; that is, $a(n)\le p_{7n}$, the $7n$-th
prime.

**What was known.** Paksoy ([arXiv:1210.6991](https://arxiv.org/abs/1210.6991)) proved
$p_{4n}<a(n)<p_{9n}$ for all $n$, and $a(n)<p_{8n}$ for $n\ge5315$.

**Answer: true.**

> **Theorem.** $a(n)\le p_{7n}$ for every $n\ge1$, with equality at $n=5$ ($a(5)=149=p_{35}$)
> and $n=7$ ($a(7)=227=p_{49}$).

## Proof

**Step 1 (counting Ramanujan primes).** Since $h(x)-h(x-1)\le1$, we have $h(R_k)=k$ and
$R_1<R_2<\cdots$. So the number of Ramanujan primes up to $x$ is

$$\mu(x)=\min_{y\ge x}h(y),$$

and the number in $(x/2,x]$ is $r(x)=\mu(x)-\mu(\lfloor x/2\rfloor)$.

**Step 2 (reduction).** It suffices to prove

$$r(x)\ \ge\ \pi(x)/7\quad\text{for all }x\ge170000,\qquad
r(x)\ \ge\ \lfloor\pi(x)/7\rfloor\quad\text{for all }x.\tag{$*$}$$

Indeed, if $x\ge p_{7n}$ then $\pi(x)\ge7n$, so $r(x)\ge n$. Hence $p_{7n}$ has the property
defining $a(n)$, and $a(n)\le p_{7n}$.

**Step 3 (large $x$).** We use two bounds of Dusart
([arXiv:1002.0442](https://arxiv.org/abs/1002.0442), Theorem 6.9):

$$\pi(y)\ge\frac{y}{\ln y-1}\ \ (y\ge5393),\qquad
\pi(y)\le\frac{y}{\ln y-1.1}\ \ (y\ge60184).$$

Let $x\ge170000$, $t=\ln x\ge12$, $c_1=1.1+\ln2$, $c_2=1+\ln4$.

- For $y\ge x$ (so $y/2\ge60184$): $h(y)\ge g(y):=\dfrac{y}{\ln y-1}-\dfrac{y/2}{\ln y-c_1}$.
- $g$ is increasing for $\ln y\ge5$: with $s=\ln y$,
  $g'(y)=\dfrac{s-2}{(s-1)^2}-\dfrac{s-c_1-1}{2(s-c_1)^2}\ge\dfrac{s^2-(2+2c_1)s+4c_1-1}{2(s-1)^2(s-c_1)}>0$.
  So $\mu(x)\ge g(x)$.
- $\mu(\lfloor x/2\rfloor)\le h(\lfloor x/2\rfloor)=\pi(x/2)-\pi(x/4)\le\dfrac{x/2}{t-c_1}-\dfrac{x/4}{t-c_2}$,
  using the upper bound at $x/2\ge85000$ and the lower bound at $x/4\ge42500$.
- $\pi(x)/7\le\dfrac{x}{7(t-1.1)}$.

Together, $r(x)-\pi(x)/7\ge x\,E(t)$ with

$$E(t)=\frac1{t-1}-\frac1{t-c_1}+\frac1{4(t-c_2)}-\frac1{7(t-1.1)}.$$

Now $\dfrac1{4(t-c_2)}-\dfrac1{7(t-1.1)}\ge\dfrac{3t-7.7}{28\,t\,(t-1.1)}$ and
$\dfrac1{t-1}-\dfrac1{t-c_1}=-\dfrac{c_1-1}{(t-1)(t-c_1)}$ with $c_1-1<0.7932$. The ratio
$\dfrac{(t-1)(t-c_1)}{t(t-1.1)}$ is increasing and at least $0.858$ at $t=12$, and
$3t-7.7\ge28.3$. Since $28.3\times0.858>24.2>28\times0.7932$, we get $E(t)>0$ for $t\ge12$.

**Step 4 (small $x$).** For $x\le400000$, $(*)$ is checked by exact computation: sieve the
primes to $10^7$, compute $h$, take suffix minima for $\mu$, and compare. No violations. The
part of the minimum beyond $10^7$ does not matter: there $h(y)\ge g(10^7)>312000$, while
$h\le15877$ on $[0,400000]$. $\blacksquare$

## Remarks

- The constant 7 is forced by small cases only. For large $x$ the ratio $r(x)/\pi(x)$ tends
  to $1/4$ (consistent with Paksoy's $a(n)\sim p_{4n}$), and already exceeds $0.2$ from
  $x=10^4$ on.
- The proof depends on Dusart's explicit bounds, which we cite and did not re-derive. We
  checked both numerically on their stated ranges up to $10^7$.

## Check

`check.py` computes $\mu$ and $r$ by the suffix-minimum formula, and separately builds $R_k$
and $a(n)$ directly from the definitions. The two agree for all $x\le400000$; the second
reproduces the OEIS terms and gives $\max_n\pi(a(n))/n=7$ over $n\le2999$.

    python3 check.py        # needs numpy; a few seconds

## Credit and prior work

**First proof: diptobiswas, 30 November 2026**, in the Left to Solve project
([write-up](https://github.com/diptobiswas/open-math-agents/blob/c987dd209b519e6b4e9439ccaf84bfc868b55644/research/sharp-derived-ramanujan/Research.md)):
the same strategy (Dusart's Theorem 6.9 above a threshold, an exact sieve below), with
equality exactly at n = 5 and 7. A Lean formalization by NOELOO6 followed on 1 December 2026
([pull request](https://github.com/lefttosolve2/open-math-agents/pull/170785)). The proof
here was found independently by a Claude helper agent on 6 December 2026 and refereed by
Claude. Our prior-work search covered the OEIS entry, Paksoy's paper and the web, but missed
the Left to Solve problem page where the earlier proof was recorded.
