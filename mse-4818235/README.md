# Gaussian fluctuations of the prime sites visited by a three-dimensional random walk

**Status: new result beyond the original question.** The question itself (does the walk visit the prime axis infinitely often?) was settled by McKean and Erdős in 1961, and is solved on Left to Solve by PrimordialAA (PR 67226). New here: the variance of the number of distinct prime sites hit, a central limit theorem and a law of the iterated logarithm for it. The two-site covariance algebra is checked in Lean 4 (`TwoSites.lean`, standard axioms only); the sieve, coupling and limit-law arguments are written proofs and have had only a light check. Found with AI assistance (Codex, then checked by Claude). No independent priority confirmation yet.

Let $S$ be simple symmetric nearest-neighbor random walk from 0 in $\mathbb Z^3$. Write $Z(x)$ for the number of **distinct** sites $(0,0,p)$ with $p\le x$ prime visited at some time in the entire walk. Write $G$ for the discrete Green function and put
$$
 c=\frac{3}{2\pi G(0)},\qquad L=\log\log x,\qquad
 V(x)=cL+4c^2\sum_{p<q\le x}\frac1{q(q-p)},
$$
where both indices in the sum are prime.

**Theorem.** As $x\to\infty$,
$$
 \mathbb E Z(x)=cL+O(1),\qquad \operatorname{Var} Z(x)=V(x)+O(1),
 \qquad V(x)\asymp L,
$$
and
$$
 \frac{Z(x)-cL}{\sqrt{V(x)}}\ \Longrightarrow\ \mathcal N(0,1).
$$
Almost surely the limsup and liminf of
$$
 \frac{Z(x)-cL}{\sqrt{2V(x)\log\log V(x)}}
$$
are $1$ and $-1$, respectively. This uses a deterministic arithmetic normalization and requires no prime-pair asymptotic.

**Context.** The [Left to Solve problem](https://lefttosolve.com/p/mse-4818235) asks for infinite visits. McKean and Erdős settled that in 1961. Erdős also considered precisely this distinct-site count and stated its strong law. The results developed here concern the variance and fluctuations around that law. The earlier work and the source discussion receive credit for the underlying recurrence result. [Original question](https://math.stackexchange.com/questions/4818235) · [McKean](https://doi.org/10.1215/ijm/1255629834) · [Erdős, especially (10)](https://www.renyi.hu/~p_erdos/1961-01.pdf) · [Existing Lean proof of infinite visits](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-4818235.lean)

## Prime estimates used below

Write $h(r)$ for the probability of ever hitting a fixed site at axial distance $r$ from the start. By the strong Markov property and the simple-walk Green function asymptotic,
$$
 h(r)=G(re_3)/G(0)=c/r+O(r^{-2})\qquad(r\ge1).
$$
The expectation follows from Mertens' theorem. We use the Green function estimate in [Lawler and Limic, Theorem 4.3.1](https://www.math.uchicago.edu/~lawler/srwbook.pdf) and the [classical Mertens estimates](https://wiki.math.ntnu.no/_media/ma3150/2019v/chebyshev_mertens.pdf).

For $s=2,3$, distinct shifts $d_1=0,d_2,\ldots,d_s$ of size $O(Y)$ and $\Delta=\prod_{i<j}|d_i-d_j|$, the number of integers $b\in[Y,2Y)$ for which all $b+d_i$ are primes in $[Y/4,8Y]$ is
$$
 \ll \frac{Y}{(\log Y)^s} F(\Delta),\qquad
 F(d)=\prod_{\ell\mid d,\ \ell\text{ prime}}(1+10/\ell).           \tag{1}
$$
For completeness apply Montgomery's arithmetic large sieve at level $\lfloor\sqrt Y\rfloor$, excluding $s$ classes at primes $2s<\ell\le z=Y^\delta$ that do not divide $\Delta$, and zero classes elsewhere. For fixed small $\delta>0$ all target primes exceed $z$. The unrestricted squarefree weight sum is $W=\prod(1-s/\ell)^{-1}$ over these sieving primes. Under the normalized weights each prime is included with probability $s/\ell$. The mean log of the product is $\le s\log z+O(1)$ by Mertens, hence at least half the weight lies below the level for sufficiently small $\delta$ and large $Y$. Also $W\gg (\log Y)^s/F(\Delta)$ by the Mertens product theorem and $(1-s/\ell)^{-1}\le 1+10/\ell$ for $\ell>2s$. The sieve gives (1). [Croot and Elsholtz, Theorem 1](https://www.math.tugraz.at/~elsholtz/WWW/papers/papers16actamathhungarica.pdf)

For every fixed positive integer $b$, $\sum_{d\le T}F(d)^b\ll_b T$. Indeed expand $F(d)^b$ over squarefree divisors with nonnegative multiplicative coefficients $g(\ell)=(1+10/\ell)^b-1=O_b(1/\ell)$ and use $\prod_\ell(1+g(\ell)/\ell)<\infty$. Thus $\sum_{d\le T}F(d)^b/d\ll_b\log(2T)$. We will also use
$$
 \sum_{0<|u|,|v|\le T,\ u+v\ne0}
 \frac{F(|uv(u+v)|)}{|uv|}\ll\log^2(2T).                              \tag{2}
$$
Bound the numerator by $F(|u|)F(|v|)F(|u+v|)$ and apply Hölder with exponents 3 under the weight $1/|uv|$. The first two cubic sums follow from the harmonic estimate. For the third, on $|v|\ge |u|$, split $|v|$ into dyadic ranges $[B,2B)$. For each $u$ in this region, $0<|u+v|\le4B$, so the sum over $v$ of $F(|u+v|)^3/|v|$ is bounded absolutely. Summing the ranges and then $1/|u|$ proves the claim, with the other region symmetric.

## The variance

For $p<q$ let $a=h(p),b=h(q),d=h(q-p)$. Denote by $l,r$ the probabilities that the first visit to the two-site set is at $p,q$, respectively. Then $a=l+rd$, $b=r+ld$ and the probability of visiting both is $(l+r)d=(a+b)d/(1+d)$. Consequently the covariance of the two hit indicators is
$$
 bd+a(d-b)-(a+b)d^2/(1+d).
$$
The [Lean calculation](TwoSites.lean) verifies the algebra of this identity and the main term. With $t=q-p$, substituting the Green asymptotic gives
$$
 \frac{2c^2}{qt}+O\left(\frac1{pt^2}+\frac1{pqt}\right).
$$
In the second product use $d-b=cp/(qt)+O(t^{-2})$ before replacing $a$, to retain cancellation when $q$ is much larger than $p$.

The second error is summable even over all positive integers $p,t$, by summing first at fixed $p+t$. For the first, $t>p$ is summable by comparison with $\sum p^{-2}$. For $t\le p$ apply (1) on $Y\le p<2Y$ and sum $F(t)/t^2$, obtaining $O((\log Y)^{-2})$ per dyadic block. This is summable too. The diagonal contributes $cL+O(1)$, proving the variance formula. For the main pair sum with $t\le p$, replacing $1/t^2$ by $1/t$ in the dyadic argument gives $O(1/\log Y)$ per block. For $t>p$, use $1/(qt)\le 2/q^2$ and the prime counting upper bound $\pi(q)\ll q/\log q$. Thus $V(x)\asymp L$. The same estimates give $O(1)$ growth of $V$ on $[R,R^2]$.

## Uniform third moments on a logarithmic scale

Let $Z_R$ count hits in $R\le p<R^2$. We claim $\sup_{R\ge3}\mathbb E Z_R^3<\infty$. The first moment is bounded by Mertens. For the third factorial moment, order three distinct sites by first visit and use the strong Markov property, dropping the restrictions on earlier visits. It suffices to bound
$$
 \sum_{p,q,r}\frac1{p|q-p||r-q|},                                     \tag{3}
$$
where the sum is over ordered distinct primes in this band. The analogous two-site estimate follows from the same argument below.

Call adjacent entries comparable when their ratio is in $[1/2,2]$. At each noncomparable step to a new site $r$, replace $1/|r-q|$ by $2/r$. The bound now factors, upon dropping cross-block distinctness, over consecutive runs of comparable sites. A singleton costs $O(1)$. For a comparable pair, group its first prime in $[Y,2Y)$, apply (1) and sum $F(|u|)/|u|$ over offsets of size at most $2Y$. This gives $O(1/\log Y)$ per block. For three comparable neighbors, take $u=q-p,v=r-q$ and group $p$ the same way. All sites lie in $[Y/4,8Y]$. Equations (1) and (2) give $O(1/\log Y)$ again. Summing over dyadic $Y$ meeting $[R,R^2]$ costs $O(1)$. This proves the claim.

## Independent copies with summable error

Run the walk in continuous time with total jump rate one. Its successive sites are the original walk. Its three coordinates are independent rate-$1/3$ symmetric walks. Put $R_j=\exp(2^j)$, $B_j=\exp(\sqrt{\log R_j})$, $T_j=R_j^2$ and consider the disjoint bands $[R_j,R_{j+1})$, starting at a fixed sufficiently large $j_0$. Let $X_j$ be the total number of distinct prime sites hit in band $j$. We construct independent $Y_j$ with the respective laws of $X_j$ such that
$$
 \sum_{j\ge j_0}\|X_j-Y_j\|_2<\infty.                                  \tag{4}
$$

At time $T_j$ start a fresh walk at zero. For each coordinate run it independently of the original coordinate until the two meet, then copy that coordinate's subsequent increments through $T_{j+1}$. After $T_{j+1}$ use fresh independent randomness for the replica forever. Conditional on the entire original past through $T_j$ and all previous replicas (including their independent extensions), this replica is an ordinary walk started at zero. This follows coordinate by coordinate from the strong Markov property of the pair at meeting, with independent randomness across coordinates. In particular the replica counts $Y_j$ are mutually independent.

Restrict attention to the core $[R_j B_j,R_{j+1}/B_{j+1}]$ of the band and times $[T_j B_j,T_{j+1}]$. The probability of any discrepancy in the two full-band counts is bounded by the sum of the following probabilities.

* Either walk hits a site of the discarded boundary bands at any time. Their combined expected count is $O((\log R_j)^{-1/2})$ by partial summation of $\pi(x)\ll x/\log x$ and $h(p)\ll1/p$.
* Either walk reaches the core before $T_j B_j$. Doob's maximal inequality gives $O(1/B_j)$ since the mean square displacement at this time is at most $T_j B_j$.
* A coordinate has yet to couple by $T_j B_j$. Until meeting the difference is a rate-$2/3$ symmetric walk. Starting at integer distance $d$, the reflection principle bounds its survival probability through time $t\ge1$ by $C d/\sqrt t$ (sum the free kernel over at most $2d$ sites). The mean starting distance is $O(R_j)$, giving $O(B_j^{-1/2})$ in total.
* Either walk visits a core site after $T_{j+1}$. The transition kernel is $O(t^{-3/2})$ uniformly at elapsed time $t\ge1$ by the product of the three one-dimensional kernels. The latter are $O(t^{-1/2})$ by Fourier inversion of $\exp[-t(1-\cos u)/3]$. Integrating the kernel after elapsed time at least $T_{j+1}-T_j$ bounds the probability per site by $O(1/R_{j+1})$, since after first hitting it in that time range the expected holding time is one. There are at most $R_{j+1}/B_{j+1}$ core sites.

Thus $\Pr(X_j\ne Y_j)\ll 2^{-j/2}$. By the uniform third moments and Hölder, $\|X_j-Y_j\|_2\ll\Pr(X_j\ne Y_j)^{1/6}$. This gives (4), and the two sequences agree eventually almost surely by Borel–Cantelli.

## Limit laws

Let $s_m^2=\sum_{j=j_0}^{m-1}\operatorname{Var}Y_j$. By (4) the difference of the standard deviations of the two partial sums stays bounded. The finitely many omitted initial sites likewise have bounded contribution. Hence $s_m^2\sim V(R_m)\asymp m$. The Lyapunov condition follows from the uniform third moments, since $O(m)/s_m^3\to0$. The independent central limit theorem transfers by (4) to $Z(R_m)$.

For the iterated logarithm law, truncate $Y_j$ at $j^{2/5}$ by setting larger values to zero and recenter. By the third moment bound, the probabilities of truncation are summable, the cumulative centering change is $O(\sum_{j\le m}j^{-4/5})=O(m^{1/5})$, and the cumulative variance change is $O(\sum_{j\le m}j^{-2/5})=o(m)$. The centered summands are bounded by $O(m^{2/5})$ through index $m$, hence satisfy Kolmogorov's bounded-variable hypothesis $o(s_m/\sqrt{\log\log s_m^2})$. His law gives the claimed limsup and liminf at band endpoints. Undoing the truncation and the coupling changes these limits by zero. [Kolmogorov's law as stated in this historical survey](https://www.math.auckland.ac.nz/hat/fpapers/marcinmaligranda.pdf)

Finally $X_m=o(\sqrt{m})$ almost surely by the third moment bound and Borel–Cantelli. Between adjacent endpoints the count changes by at most $X_m$, and the centering and $V$ each change by $O(1)$. This extends both conclusions to every real cutoff tending to infinity. Half-open versus closed endpoints affect the count by at most one.

## Scope

The argument above is a written proof. Lean 4.33.1 checked the two-site identities in the companion file using the standard axioms. Searches by the original question, the two 1961 papers, the counting function and the fluctuation laws did not locate an earlier proof of these specific limits. Independent mathematical review and priority confirmation are pending.
