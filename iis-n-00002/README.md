# IIS-N-00002 · Sharp extremal counts for primes dividing binomial coefficients

**Status: partial result** (sharp asymptotics for the minimum and maximum counts; the conjecture for every k ≥ 239 stays open). The near-centre identity is checked in Lean 4; the asymptotics are written mathematics. Found with AI assistance (Codex, then checked by Claude: scripts rerun, Lean file compiled with only the standard axioms). No independent priority confirmation yet.

For $2k\le n<k^2$ put
$$
 D_k(n)=\#\{p\text{ prime}: k/2<p\le k,\ p\mid {n\choose k}\}.
$$
The Is It Solved conjecture asserts $D_k(n)>0$ for every $k\ge239$ in this range. A previous review already deduced $\min_n D_k(n)\gg k/\log k$ from published equidistribution estimates. Here we determine both sharp constants and locate the extremizers. [Conjecture](https://isitsolved.com/conjectures/IIS-N-00002) · [Earlier review](https://isitsolved.com/conjectures/IIS-N-00004)

**Theorem.** As $k\to\infty$,
$$
 \min_n D_k(n)\sim\frac{k}{6\log k},\qquad
 \max_n D_k(n)\sim\frac{5k}{24\log k}.
$$
Every sequence of minimizing indices has $n/k\to2$. Every sequence of maximizing indices has $n/k\to5/2$. In fact for every $\varepsilon>0$ every minimizer satisfies $n-2k\ll_\varepsilon k^{7/12+\varepsilon}$. Nevertheless $D_k(2k)-\min_nD_k(n)$ is unbounded. These quantitative statements do not verify the finite cutoff 239.

## A uniform formula

For real $u\ge2$ and $1/2<x\le1$ define
$$
 B(u,x)=\lfloor u/x\rfloor-\lfloor(u-1)/x\rfloor-\lfloor1/x\rfloor,\qquad
 F(u)=\int_{1/2}^1 B(u,x)\,dx .
$$
The floor difference takes only the values zero and one. Uniformly in the stated range of $n$ we have, for each fixed $A>0$,
$$
 D_k(n)=\int_{k/2}^k B(n/k,t/k)\frac{dt}{\log t}
       +O_A(k/\log^A k).                                                \tag{1}
$$

To see this, first count only carries in the units place, using Legendre's formula for the prime valuation of a factorial. Their indicator at $p$ is exactly $B(n/k,p/k)$. For all sufficiently large $k$, $p^3>k^2$. A higher-place carry requires a multiple $j p^2$ in $(n-k,n]$ with $1\le j\le3$. For each $j$ this confines $p$ to $(\sqrt{(n-k)/j},\sqrt{n/j}]$. If this interval meets $(k/2,k]$, its length is at most $k/(j\sqrt{n/j})<2/j$. Hence the higher-place test changes the count by $O(1)$, uniformly.

The identity $\lfloor a+b\rfloor-\lfloor a\rfloor-\lfloor b\rfloor=\{a\}+\{b\}-\{a+b\}$ reduces the units-place estimate to three sawtooth sums over primes with numerators $N=k,n-k,n$. Use Proposition 1.13(ii) of Matomäki, Radziwiłł, Shao, Tao and Teräväinen (1.12(ii) in the preprint). For a smooth periodic $f$, $P=k/2$, and $k\le N\le k^2$, it replaces $\sum_{P<p\le2P}f(N/p)$ by $\int_P^{2P} f(N/t)\,dt/\log t$ with error $O_B(\|f\|_{C^3} k/\log^B k)$ for every fixed $B$. Its growth restriction on $N$ contains this entire polynomial range. [Published paper](https://doi.org/10.1093/qmath/haac006) · [Preprint, Proposition 1.12](https://arxiv.org/pdf/2106.03335)

For clarity, sandwich the fractional part between smooth periodic functions agreeing with it outside a $\delta$-neighborhood of the integers, bounded there by an absolute constant, with $C^3$ norms $O(\delta^{-3})$. Such envelopes follow by smooth cutoff to constant upper and lower values in a smaller neighborhood. In the integral, the exceptional $t$ occupy $O(\delta k)$ length uniformly. Indeed $v=N/t$ ranges in $[N/k,2N/k]$, meets $O(N/k)$ integer neighborhoods, and $|dt/dv|\le k^2/N$. Take $\delta=(\log k)^{-A-1}$, then choose $B>4A+5$. This gives (1), including the discontinuity points in the prime sum. In particular,
$$
 D_k(n)=\frac{k}{\log k}F(n/k)+O(k/\log^2 k)                           \tag{2}
$$
uniformly, since $0\le B\le1$ and $1/\log(kx)=1/\log k+O(1/\log^2 k)$ throughout the interval.

## Computing the extrema

Set $J(s)=\int_{1/2}^1\lfloor s/x\rfloor\,dx$ and $H_m=\sum_{j=1}^m 1/j$. Summing the lengths of the level sets gives, for $s\ge1$,
$$
 J(s)=\lfloor s\rfloor-\tfrac12\lfloor 2s\rfloor
      +s(H_{\lfloor2s\rfloor}-H_{\lfloor s\rfloor}),\qquad
 F(u)=J(u)-J(u-1)-\tfrac12.
$$
These functions are continuous and linear between consecutive half-integers. For integer $m\ge2$, direct subtraction gives
$$
 F(m)=H_{2m-2}-H_{m-1}-\frac{m-1}{2m-1},\qquad
 F(m+1/2)=F(m)+\frac1{4m(2m-1)}.
$$
The integer values increase by $1/[2m(2m-1)(2m+1)]$ from $m$ to $m+1$. The half-integer values decrease by $1/[4m(m+1)(2m+1)]$ from $m+1/2$ to $m+3/2$. Both tend to $\log2-1/2$. Thus the unique global minimum is $F(2)=1/6$, and the unique global maximum is $F(5/2)=5/24$. Both are isolated from values outside any fixed neighborhood of the extremum, including at infinity. Apply (2), using $n=2k$ and $n=\lfloor5k/2\rfloor$ as comparison points, to obtain both asymptotics and the assertions about $n/k$.

## Distance from the center

For $k\ge10$ and integer $0\le h\le k/2$ the two contributing prime intervals for $n=2k+h$ are
$$
 (k/2,(2k+h)/4]\quad\text{and}\quad ((k+h)/2,(2k+h)/3].
$$
Indeed $n<p^2$ throughout the window, and the units-place carry occurs exactly if $4p\le2k+h$ or if $k+h<2p$ and $3p\le2k+h$. This equivalence is [checked in Lean](LocalIntervals.lean). Writing $\pi(a,b]$ for the number of primes in $(a,b]$, subtraction at $h=0$ gives
$$
 D_k(2k+h)-D_k(2k)
 =\pi(2k/3,2k/3+h/3]-\pi(k/2+h/4,k/2+h/2].                          \tag{3}
$$
At every minimizing index we already know $h=o(k)$. If $h\ge k^{7/12+\varepsilon}$, Huxley's prime number theorem in short intervals gives the two counts in (3) as $(1+o(1))h/(3\log k)$ and $(1+o(1))h/(4\log k)$ respectively. Apply it with exponent $7/12+\varepsilon/2$ to absorb the constant width factors. The difference is positive for large $k$, contradicting minimality. This proves the asserted localization. [Short-interval prime number theorem](https://www.math.princeton.edu/events/primes-and-other-interesting-sequences-short-intervals-2020-05-27t170000)

## Why the central coefficient can lose by arbitrarily many primes

Fix an integer $L\ge2$. Take $K$ large enough for the Maynard–Tao theorem to give at least $L$ primes in an admissible tuple of $K$ distinct linear forms. Let $P$ be the product of the primes at most $\max(K,3)$. Take an integer $H$ large enough to choose $K$ distinct integers $d_i\equiv1\pmod P$ in $(H/4,H/2]$. We will take $k=6m$ and $h=H$ in (3).

For every integer $1\le j\le H/3$, choose a distinct prime $r_j>4H$. By the Chinese remainder theorem choose a nonnegative $m_0$ satisfying $4m_0\equiv-j\pmod{r_j}$ for all $j$. Put $W=\prod_j r_j$ and let $m=m_0+Wt$. For sufficiently large $t$, every integer $4m+j$ in the gain interval is composite. The loss interval contains the $K$ forms $3Wt+3m_0+d_i$.

These forms are admissible. At a prime $r_j\mid W$, multiplication of a constant term by 4 gives $4d_i-3j$ modulo $r_j$, strictly between 0 and $r_j$. At 3 the constants are 1 modulo 3. At every other prime $\ell\le K$ the offsets coincide modulo $\ell$, so at most one class is forbidden. Any remaining prime exceeds $K$ and at most $K$ classes are forbidden. The forms are distinct, with common positive leading coefficient, and have nonzero pairwise determinants. The Maynard–Tao theorem supplies infinitely many $t$ with at least $L$ primes among them. Formula (3) then gives $D_k(2k)-D_k(2k+H)\ge L$. In particular the gap to the true minimum is unbounded. [Admissible linear-forms theorem as stated by Banks, Freiberg and Turnage-Butterbaugh](https://arxiv.org/abs/1311.7003)

## Verification and scope

The [exact checker](verify.py) compares the digit criterion with divisibility of actual binomial coefficients throughout $3\le k\le32$, checks the local intervals for $10\le k<260$, and tests the harmonic identities with rational arithmetic. Run `python3 verify.py`. The local interval theorem was compiled with Lean 4.33.1 and Mathlib. The analytic results and the application of the prime-tuple theorem are written proofs.

Earlier work of Erdős, Lacampagne and Selfridge counted primes in this window in a subrange. The Is It Solved review cited above already covers the full range up to unspecified absolute constants. I did not find the two sharp constants, localization, or unbounded gap in the sources inspected. Independent priority confirmation and review are pending. [Erdős, Lacampagne and Selfridge, 1993](https://www.maths.tcd.ie/EMIS/classics/Erdos/cit/78111008.htm)
