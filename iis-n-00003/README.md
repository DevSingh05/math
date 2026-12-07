# IIS-N-00003 · Prime divisors in shrinking windows above k/2

**Status: partial result.** Proved for a density-one set of k, not for every k ≥ 239. The divisibility criterion is checked in Lean 4; the analytic estimates are written mathematics, not machine-checked. Found with AI assistance (Codex, then checked by Claude: scripts rerun, Lean file compiled with only the standard axioms). No independent priority confirmation yet.

Let $D(k,n;H)$ count primes $k/2<p\le k/2+H$ dividing $\binom nk$, and set $m(k,H)=\min_{2k\le n<k^2}D(k,n;H)$. The conjecture posed by 0kwas is that $m(k,\sqrt{k}\log k)\ge1$ for every $k\ge239$. We prove the following partial results. [Original Is It Solved problem](https://isitsolved.com/conjectures/IIS-N-00003)

* At the proposed width, $m(k,\sqrt{k}\log k)\sim\sqrt{k}/2$ on a set of integers $k$ of natural density one. The density-one qualifier applies only to $k$. At each included $k$ the lower bound holds for **every** eligible $n$.
* For every sufficiently large $k$, $m(k,20 k^{0.525})\gg k^{0.525}/\log k$.
* For each fixed $1/6<\theta\le3/5$, $m(k,k^\theta)\sim k^\theta/(2\log k)$ in density. For $7/12<\theta\le3/5$ this equivalence holds for all sufficiently large $k$.

The factor $1/2$ is sharp. One explicit near-central binomial coefficient loses essentially the right half of the prime window. The conclusions do not settle the proposed width for every $k$, or certify the cutoff 239.

## An integer estimate uniform in the binomial coefficient

Let $I=(k/2,k/2+H]$ and $L=\log k$. Uniformly for $L^6\le H\le k^{3/5}$, and all sufficiently large $k$, one of the following applies.

1. For $2k\le n\le kL^2$, all primes of $I$ outside a single interval of length at most $H/2$ divide $\binom nk$.
2. For $kL^2<n<k^2$, all primes of $I$ divide $\binom nk$ with at most $o(H/L)$ exceptions, uniformly in $H,n$.

Indeed, $p$ in this window satisfies $p\le k<2p$. Failure of the units-place carry is $n\bmod p\ge k-p$. Equivalently, for some integer $j$,
$$
 n<jp\le n+2p-k\le n+2H.                                                \tag{1}
$$
Every nondividing prime must satisfy (1) by Kummer's theorem. Extra carries can only help divisibility. The [Lean file](ShortWindow.lean) proves this implication for the exact binomial coefficient. We now count integer abscissas $p$ when appropriate, allowing composites.

**Small $n$.** In (1), all the possible $j$ lie between $n/(k/2+H)$ and $(n+2H)/(k/2)$. The difference is $O(nH/k^2+H/k)=o(1)$ for $n\le kL^2$. Thus at most one integer $j$ occurs. It is at least 4 since $n\ge2k$ and $H=o(k)$. The abscissas then lie in $(n/j,(n+2H)/j]$, of length at most $H/2$.

**Intermediate $n$.** For $kL^2<n\le k^2/L^2$, the same interval for $j$ contains $O(1+nH/k^2)$ integers. Each yields $O(1+Hk/n)$ possible integer abscissas. Their product is
$$
 O(1+nH/k^2+Hk/n+H^2/k)=o(H/L)
$$
throughout the specified range.

**Large $n$.** Suppose $k^2/L^2<n<k^2$. With $f(x)=n/x$, the points $(p,j)$ from (1) have vertical distance at most $\delta=4H/k$ from the graph, and on $I$ we have
$$
 c/(kL^2)\le f''(x)\le C/k
$$
for absolute $c,C>0$. Split $I$ into $O(1+H/k^{1/3})$ pieces of length at most $T=c_0 k^{1/3}$, with $c_0$ a sufficiently small absolute constant. On each piece, subtract the affine tangent at its left endpoint. Every lattice point in the strip is now at height $O(T^2/k+\delta)$ above or below the horizontal axis. This shear preserves triangle determinants. Three such points have absolute determinant $O(T^3/k+T\delta)<1$, since $H\le k^{3/5}$ and $c_0$ was chosen small. The original determinant is an integer, so every triple is collinear.

For large $k$, (1) gives at most one ordinate for each abscissa. If there are two or more points, write their common line as $y=ax+b$ and put $g(x)=f(x)-ax-b$. The set $|g|\le\delta$ has at most two interval components by convexity. On each, the midpoint lies below the chord by at least $c\ell^2/(8kL^2)$ for any two endpoints at distance $\ell$, by the lower bound on $g''$. The drop is at most $2\delta$, so each component has length $O(\sqrt H L)$. Counting integer abscissas on all pieces gives
$$
 O((1+H/k^{1/3})(1+\sqrt H L))=o(H/L).
$$
For the last comparison the two potentially large ratios are $L^2/\sqrt H\le1/L$ and $L^2\sqrt H/k^{1/3}\le L^2 k^{-1/30}$. This completes the uniform estimate.

## Exact reduction to the list of primes in the window

There is a stronger consequence in prime-rich windows. Write $x=k/2$, let $P$ be the primes of $I$, and put
$$
 C(P)=\max_{q\in P}\#\{p\in P:(q+x)/2<p\le q\},
$$
with $C(\varnothing)=0$. For sufficiently large $k$ in the stated width range,
$$
 \min_{2k\le n\le kL^2}D(k,n;H)=|P|-C(P).
$$
To prove this, if any primes are missed, let $q$ be the largest one missed and use the unique $j\ge4$ in (1). For each missed $p$ write $v=p-x$, and let $G=q-x$ and $s=n-jx$. The exact inequalities at $p$ give $(j-2)v\le s<jv$. At $q$ they give $s\ge(j-2)G$. Hence $v>(1-2/j)G\ge G/2$. All misses lie in the shell counted at $q$. Conversely, choose any $q\in P$ and take the integer $n=2k+2(q-x)=k+2q$. Every prime in its shell is missed: for such a prime $0<4p-n\le2p-k$, and $p^2>n$ excludes a higher carry. Thus the largest shell is realized exactly at a near-central row.

In particular, for nonempty $P$ this restricted minimum is positive exactly when $\max P-x\ge2(\min P-x)$. Consequently the full conjecture at $k=2r$ for prime $r$ would force the next prime after $r$ to be within $\tfrac12\sqrt{2r}\log(2r)$ of $r$ for all sufficiently large $r$. This factor of two follows from the choice of row, beyond the necessary prime-existence condition obtained just by taking $n=2k$.

Whenever (2) below holds, the right half of the window alone has $(1/2+o(1))H/L$ primes, which fit in the shell ending at their largest member. By the integer estimate, the upper range $n>kL^2$ cannot miss that many. Thus in these windows the same exact formula holds for the **global** minimum over all $2k\le n<k^2$.

## How the prime input enters

Suppose at a given sequence of $k,H$ in this range the primes in subintervals $J\subset I$ satisfy
$$
 \sup_J\big|\#\{p\in J\}-|J|/\log k\big|=o(H/\log k).                   \tag{2}
$$
Then $m(k,H)=(1/2+o(1))H/\log k$. For the lower bound, the first case above discards an interval of length at most $H/2$, and the second discards $o(H/\log k)$ individual integers. For the upper bound take $h=\lfloor H\rfloor$ and $n=2k+2h$. Inside $(k/2,k/2+h]$ the prime divisors are exactly those at most $k/2+h/2$. This follows from the two-interval identity for $2k+s$ with $s=2h$ and $4h\le k$: its second interval starts strictly above $k/2+h$. Enlarging the window by $H-h$ changes the count by at most one. [Proof of the two-interval identity](../iis-n-00002/)

For the everywhere lower bound, use the Baker–Harman–Pintz lower bound $\gg y^{0.525}/\log y$ for the number of primes in a short interval of length $y^{0.525}$ at $y$. With $H=20k^{0.525}$, after any one interval of length at most $H/2$ is removed, a surviving interval has length at least $H/4$. This easily contains a full Baker–Harman–Pintz interval at scale $k/2$. In the large and intermediate cases apply the prime bound in $I$ and subtract $o(H/L)$. [Baker–Harman–Pintz](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf) · [Count formulation in Matomäki's survey slides](https://math.mit.edu/~drew/MITNT/KaisaMatomakiSlides.pdf)

For $H=k^\theta$, $7/12<\theta\le3/5$, Huxley's short-interval PNT gives (2). To handle very short subintervals, first partition the window into a fixed number of equal pieces. Each piece satisfies the PNT with exponent strictly greater than $7/12$. Bracket each subinterval by grid endpoints, and then let the mesh fraction tend to zero. [Short-interval PNT](https://www.math.princeton.edu/events/primes-and-other-interesting-sequences-short-intervals-2020-05-27t170000)

For the density-one results use the classical almost-all short-interval PNT at lengths $\ge X^{1/6+\varepsilon}$. Here are details of the uniformity needed for the minimum over $n$. Work on $K\le k<2K$, with $H_0=K^\theta$ or $H_0=\sqrt K\log K$. For large $K$, $H_0\le H(k)\le2H_0$. For fixed $0<\eta<1$ cover $[k/2,k/2+2H_0]$ by a grid of $O(1/\eta)$ intervals of length $\eta H_0$ starting at $k/2+j\eta H_0$. For each fixed grid shift the almost-all theorem gives the expected count with relative error tending to zero in measure. It applies at these translated half-integer starting points: shifting a real start by less than $1/4$ changes a prime count by at most two, and disjoint intervals about the half-integer starts convert the exceptional measure $o(K)$ into $o(K)$ exceptional indices. One may take a fixed smaller positive exponent margin to absorb the factor $\eta$. A finite union handles the grid; bracketing arbitrary subintervals costs $O(\eta H_0/\log K)$ outside this exceptional set. Letting $\eta$ tend to zero gives (2) in density. Equivalently, for any fixed error tolerance the bad indices have density zero, and a diagonal choice gives a single density-one set along which the relative error tends to zero. Substitution of $H=\sqrt k\log k$ gives the constant $1/2$ multiplying $\sqrt k$. [Zaccagnini, *Primes in almost all short intervals*](https://matwbn.icm.edu.pl/ksiazki/aa/aa84/aa8432.pdf)

## Scope and checks

The full-interval review already gives $\gg k/\log k$ divisors in $(k/2,k]$. Erdős–Lacampagne–Selfridge also treated windows near $k/2$ in restricted ranges. The argument here covers the proposed shrinking interval for almost all $k$, treats every $n$ at once, and determines the worst-case leading constant. No proof for all $k\ge239$ at this width, or independent priority confirmation, is claimed. [Earlier review](https://isitsolved.com/conjectures/IIS-N-00004) · [Erdős–Lacampagne–Selfridge](https://doi.org/10.1090/S0025-5718-1993-1199990-6)

Run `python3 verify.py` for the [independent finite checks](verify.py). The [Lean proof](ShortWindow.lean) formalizes the divisibility-to-strip step. The lattice geometry, prime distribution estimates and asymptotic conclusions are given as written mathematics.
