# A local limit for the range of the first planar excursion

Let $S$ be nearest-neighbor simple random walk on $\mathbb Z^2$ started at zero, $T$ its first strictly positive return time, and $R$ the number of distinct nonzero sites visited before $T$. Then
$$
 \Pr(R=n)\sim\frac{\pi}{n\log^2 n}.
$$
The probability counts distinct non-origin sites; adding the origin shifts the index by one. This is a written solution of [Meisel’s question, MO 499047](https://mathoverflow.net/questions/499047/distribution-of-the-range-of-a-2d-random-walk-excursion). It has been refereed line by line by AI reviewers, who found no gap beyond routine detail; it has not been read by a human specialist and is not formalised.

The proof below upgrades the [window theorem](README.md) to one integer. Only its original version, valid for $n\log\log n/\log n=o(h)$ and $h=o(n)$, is needed here. The later polynomial lower bound, spatial estimates and conditional-on-duration concentration are unnecessary for the sharp constant. It uses the deterministic-time planar range estimates of Bass, Chen and Rosen as in the window proof. The new ingredient is a frequency estimate obtained by resampling entire visits to separated squares.

## 1. What is needed for inversion

Fix a smooth function $0\le\chi\le1$ supported in $(1/2,2)$ and equal to one near 1. Put
$$
 F_n(\theta)=\mathbb E[\chi(R/n)e^{i\theta R}],\qquad w_0=\sqrt{\log n}/n.
$$
We will show
$$
 \int_{w_0\le|\theta|\le\pi}|F_n(\theta)|\,d\theta=o(1/(n\log^2 n)). \tag{1}
$$
All bounds on characteristic functions below are on the full excursion law, without conditioning on duration or on an exact value of the range. Each frequency band uses its own measurable record of the path.

We use the following localization observation. Suppose an event $G$, determined by a record, satisfies $\Pr(G^c,n/2\le R\le2n)\le E$. Suppose that for records in $G$ the conditional characteristic function of $R$ has modulus at most $D$ whenever the frequency is within $w/4$ of $\theta$, where $w\le|\theta|\le2w$. Then
$$
 |F_n(\theta)|\le E+C D+C_j(nw)^{-j} \tag{2}
$$
for each fixed $j$. Discard the bad records using the support of $\chi$. On the good records insert ordinary Fourier inversion for $\chi(R/n)$ and use the conditional estimate for shifts of size at most $w/4$. The integral of the Fourier transform outside that region is $O_j((nw)^{-j})$ by smoothness. In particular it is unnecessary for the cutoff to be invariant under resampling.

On the central range event we can impose
$$
 c_*n\log n\le T\le C_*n\log n \tag{3}
$$
with unconditional exceptional probability $O(n^{-5})$. For the upper cutoff, use independent deterministic blocks as in [the square-boundary proof](boundary-squares.md), taking each block long enough that its expected standalone range exceeds $4n$. For the lower cutoff use monotonicity of the range and Theorem 5.4 of Bass–Chen–Rosen at time $\lfloor c_*n\log n\rfloor$. For small $c_*$ the mean is less than $n/4$ and the exponential concentration exponent at deviation $n/4$ is at least a fixed constant times $(\log n)/c_*$. Fix $c_*,C_*$ once. These times will only be used to bound the probability of bad records. [Bass, Chen and Rosen, Theorem 5.4](https://web.math.utk.edu/~xchen3/rangedev19.pdf)

## 2. Geometry and the record

For integer $s$ tile the plane by square macrocells of side $8s$. In each put a concentric core of side $s$ and an enlargement of side $3s$, rounding endpoints by at most two lattice steps. Remove the macrocell's core from the list if its enlargement contains zero or has zero on its external boundary. At most a bounded number of cores is removed. An active visit starts on entering a listed core and ends on first exit from its enlargement. Wait outside the cores for the next visit. Stop on return to zero. Every begun visit finishes before or at the terminal step, by the exclusion at zero. The enlargements are pairwise disjoint. Record the outside path segments as words of increments with their spatial locations, all visited core identities, and their entrance and exit sites. Omit all inside paths and their durations, including absolute timestamps.

Conditional on the record the inside paths are independent walks from their prescribed entrances conditioned on their first exit sites. Indeed the probability of any realization is a product of step weights; summing over the possible inside words factors separately for each visit. Reinsertion preserves first return since no inside segment can hit zero. The outside range is fixed. The number of further distinct sites is a sum of independent variables $X_i$, one per visited enlargement, each counting the union of that enlargement's inside ranges minus already recorded outside sites. In particular strictly interior core sites are never visited on the recorded outside pieces.

Put $k=n\log n$ and $b=k/s^2$. In the applications $s\ge n^{0.08}$ and $b\to\infty$. There are constants $c,C>0$ such that, except on an event of probability
$$
 O(n^{-5})+C\exp(-c b^{1/4})
$$
intersected as necessary with the central range event, the record has at most $Cb$ visits and at least $c\max(n/s^2,b^{1/4})$ different active cores. More precisely the probability of a central-range path violating either bound is bounded by that display.

For the upper bound on visits, every visit, given its entrance, takes at least $c s^2$ steps with conditional probability bounded below, by the maximal-displacement bound for the unrestricted walk. On a full walk the first $\lceil Cb\rceil$ visits thus take more than $C_*k$ steps except with probability $O(e^{-c b})$, by the conditional binomial lower-tail bound. Extending the path freely after $T$ is permitted when proving this estimate.

For the lower bound, at least $c n/s^2$ distinct macrocells are seen if the range exceeds $n/2$. Also, before time $\lfloor c_*k\rfloor$ the walk reaches distance $s b^{1/4}$ from zero except with probability $C\exp(-c b^{1/2})$. Indeed in each independent block of $C(s b^{1/4})^2$ steps the probability of a displacement exceeding twice this radius is bounded below by the central limit theorem. Reaching this distance requires at least $c b^{1/4}$ macrocells. Apply (3).

To turn macrocells seen into cores entered, on the full walk begin a trial on the first visit to a previously unseen macrocell. Try to reach its core before exiting its $3$-by-$3$ macrocell neighborhood. End the trial on success or exit, then wait for the next previously unseen macrocell. During a trial at most a fixed number of new macrocells is seen, and the wait adds none until the next trial. From any point of the target macrocell success has conditional probability at least an absolute $u>0$: a scaled walk has positive probability to reach the inner square inside the larger neighborhood, uniformly by the invariance principle and compactness (or by chaining boxes). The successful target cells are distinct. For $l$ completed trials the probability of fewer than $ul/2$ successes is at most $e^{-c l}$ by iterated conditioning. Summing over all $l$ above the necessary threshold also handles stopping partway through a trial: if $N$ macrocells are seen before $T$, at least $N/9-1$ trials are completed before $T$. No active visit is in progress when a new macrocell is first entered, since each enlargement lies strictly inside its own macrocell. Trials for the excluded cells can first be counted and their bounded number subtracted. Entry to a target core forces an active visit to it: an active visit to a different core stays in its disjoint enlargement. This proves the claimed record bounds.

On a good record, at least half the active cores have at most $C_1\log n$ visits because $b/(n/s^2)=\log n$. All constants in these record tests are independent of $s$ in the indicated regime.

## 3. A single core damps a band of frequencies

For a core visited between 1 and $C_1\log n$ times, let $X$ denote its contribution to the range. Write $m_s=s^2/\log s$. We claim there are fixed constants $d>0$, $\kappa>0$ such that
$$
 |\mathbb E(e^{ivX}\mid\text{record})|\le1-\kappa
 \quad\text{if}\quad d/2\le |v|m_s\le 3d. \tag{4}
$$
The constants may depend on $C_1$ and the lower exponent $0.08$; they are uniform in the record, in particular in exit sites close to corners.

Take the first visit with entrance $y$ and exit site $w$. The other visits have their original independent conditioned laws. In two comparison paths the first visit will have a different initial piece and a common suffix. Let $u$ be uniform on sites of the same parity as $y$ within distance $\sqrt{\delta}s/10$ of $y$, with small fixed $\delta>0$. From $u$ draw a common suffix conditioned on exiting the enlargement at $w$. All these sites $u$ stay away from the deep central square of side $s/4$. After revealing the other visits and this suffix, a positive fraction of that deep square is still fresh with probability bounded below by a constant.

Here are details and the dependence on $\delta$. For any deep site $z$ and any of the other entrances or $u$, the probability of hitting $z$ before exit, conditional on the prescribed exit site, is at most $C_2/\log s$. The starting distance from $z$ is comparable to $s$, so the potential kernel stopped at $z$ or exit gives the unconditional bound. Interior Harnack compares the exit probabilities from $z$ and the starting site by a constant factor. These constants work for every sufficiently small $\delta$. The independent segments therefore miss $z$ with probability at least $(1-C_2/\log s)^{C_1\log n+1}\ge\rho>0$. Outside pieces cannot visit deep sites. By expectation and boundedness, the fresh set $D$ has at least $c_\rho s^2$ deep sites with probability at least $c_\rho$, for a constant independent of $\delta$. [Potential kernel and Harnack estimates](https://www.math.uchicago.edu/~lawler/srwbook.pdf)

Use two independent ordinary bridges from $y$ to $u$ of even lengths nearest to $\delta s^2$ and $s^2$. Retain their joint law only when both bridges stay in the enlargement. Concatenating either prefix with the common suffix gives a subprobability marginal bounded above by a constant times the original conditioned visit law. Indeed for each fixed length $t$ the density factor on a concatenated path is at most
$$
 \frac{\Pr(u)}{\Pr_y(S_t=u)}\,
 \frac{\Pr_y(S_{\tau}=w)}{\Pr_u(S_{\tau}=w)} .
$$
Here $\tau$ denotes first exit from the enlargement. The first ratio is bounded by the parity-correct lattice local central limit theorem since $u$ is sampled from a ball of area comparable to $\delta s^2$ and $|u-y|\le\sqrt{\delta}s/10$. The second is bounded by interior Harnack. Constants may depend on the fixed $\delta$, which suffices. The rest of the visits keep their original law. This comparison does not require a lower bound on the harmonic measure of a particular corner.

For completeness, the bridge estimates used to distinguish the contributions are as follows.

- For duration $t$ and endpoints within $O(\sqrt t)$, each half of an ordinary bridge, read from the appropriate end, has density bounded by a constant relative to ordinary walk increments. This follows by dividing the upper heat kernel bound $C/t$ for the remaining steps by the lower local central limit bound for the endpoint. Thus its standalone range has second moment $O((t/\log t)^2)$ by the range mean and concentration theorem. The constants can be taken uniform for the two prefixes above. For the short bridge the probability of leaving the enlargement is $O(\delta)$ by the maximal-displacement inequality applied to both halves.
- For the long bridge and any deep site $z$, the probability of hitting $z$ during the middle third **and staying in the enlargement throughout** is at least $c/\log s$, uniformly in $y,u,z$. To see this, count visits to $z$ during the middle third on paths staying inside. The killed transition kernels from $y$ to $z$ and from $z$ to $u$ are at least $c/s^2$ at allowed parities and times comparable to $s^2$. Summation over the middle third and division by the ordinary endpoint probability gives an expected count bounded below by a constant. The ordinary bridge second moment of the middle-third visit count is $O(\log s)$: in the ordered two-time sum use $C/s^2$ for the initial and final kernels, $C/(1+|j-i|)$ for the return kernel, and divide by the endpoint probability of order $s^{-2}$. Cauchy–Schwarz proves the stated hitting probability with confinement. The killed lower kernel estimate here only uses endpoints a fixed positive distance from the enlargement boundary in scaled units. One elementary derivation is to chain a fixed number of short time blocks along the straight segment between the endpoints. In each block use balls of radius a small multiple of the block's diffusive scale at intermediate endpoints. The local central limit bound between successive balls is at least $c/t_{\rm block}$ on the allowed parity. Paths exiting the rectangle cost at most the sum of the four unrestricted kernels to reflected endpoints across its first exterior coordinate lines; their distances are many diffusive scales by choosing enough blocks. The lattice local central limit theorem makes this error smaller than half the lower bound. Summing over intermediate balls of the appropriate parity gives $c/s^2$. This is the standard interior lower bound for the Dirichlet heat kernel of a square at times comparable to its squared side; here $y$ is at distance $s$ from the enlargement boundary, $u$ is within $s/10$ of $y$, and $z$ is deeper. [Local central limit theorem and maximal estimates](https://www.math.uchicago.edu/~lawler/srwbook.pdf)

Given a fresh set $D$ as above, the long bridge consequently adds at least $a_0m_s$ fresh sites while staying inside with probability at least $a_1>0$. Indeed let $Y$ be the number of sites of $D$ hit during the middle third, times the indicator that the bridge stays inside. Summing the confinement-and-hit bounds over $D$ gives $\mathbb EY\ge c|D|/\log s\ge c'm_s$, and $\mathbb EY^2$ is at most the second moment of the bridge range, $O(m_s^2)$; the indicator only lowers it. Paley–Zygmund applies to $Y$. It can simultaneously be required to have total range at most $A_0m_s$ by increasing $A_0$ and using the second moment. These constants can be fixed before $\delta$. Choose $\delta$ small enough that with probability at least $1/2$ the short bridge stays inside and its entire range is at most $a_0m_s/2$, by the first bridge estimate and Markov's inequality. Therefore with probability bounded below, the two full contributions differ by an amount in $[a_0m_s/2,A_0m_s]$, under the comparison submeasure. This lower bound is uniform over the record.

Choose $d$ small enough that $3dA_0<\pi$. On the separated event the squared distance between the two phases $e^{ivX_{\rm short}}$ and $e^{ivX_{\rm long}}$ is bounded below by a positive constant. Each marginal is dominated by a constant times the original conditional law. The squared triangle inequality around its conditional mean then bounds that expected squared distance by a constant times $1-|\mathbb E(e^{ivX}\mid\text{record})|^2$. This proves (4).

## 4. Suppression of all frequencies above the window scale

Divide $[w_0,n^{-1/5}]$ into dyadic bands $[w,2w]$, truncating endpoints if needed. Choose $s$ so $w m_s=d(1+o(1))$; integer rounding is uniform since $s\to\infty$. Then $s\ge n^{0.08}$ for large $n$ and $b=n\log n/s^2$ is comparable to $nw$ with constants independent of the band, since $\log s$ is comparable to $\log n$. For every shifted frequency within $w/4$ of the band the one-core estimate applies. Independence over the good cores gives a product bound $\exp(-c b^{1/4})$. By (2),
$$
 |F_n(\theta)|\le C e^{-c(nw)^{1/4}}+O(n^{-5})+C_j(nw)^{-j}.
$$

For frequencies $n^{-1/5}\le|\theta|\le\pi$ use the independent oriented matching and available two-step detours from the [adjacent-ranks argument](README.md#adjacent-ranks-and-a-subsequence-with-the-sharp-constant). Conditional on matching and cube the range is a constant plus $\mathrm{Bin}(M,1/17)$. For every path with $n/2\le R\le2n$, bounded-degree thinning of its at least $c\sqrt n$ outward boundary edges gives $M\ge c'\sqrt n$ except with probability $O(e^{-c'\sqrt n})$ over the matching. The conditional modulus on those good cubes is at most $\exp(-cM\sin^2(v/2))$. Even allowing a frequency shift of $n^{-1/5}/4$, this is $O(\exp(-c n^{1/10}))$, including at the periodic endpoints $\pm\pi$. Applying the localization observation with this shift gives a negligible integral. For the dyadic bands, integrate the preceding display over each band and sum. In particular $\sum_w w(nw)^{-j}=O(n^{-1}(nw_0)^{1-j})$, which is $o(n^{-1}\log^{-2}n)$ upon taking $j>5$. The exponential errors are smaller still. This establishes (1).

## 5. Recovering the constant

Choose a smooth compactly supported even frequency multiplier equal to one on $[-1,1]$, zero outside $[-2,2]$, and let $K$ be its inverse Fourier transform with convention $K(x)=(2\pi)^{-1}\int e^{-ivx}\widehat K(v)\,dv$. Thus $K$ is Schwartz and $\int K=1$. Put $H=1/w_0=n/\sqrt{\log n}$. Fourier inversion and (1) show that $p_n$ differs by $o(1/(n\log^2 n))$ from
$$
 \sum_m \chi(m/n)p_m\,H^{-1}K((m-n)/H).
$$
Indeed this sum is exactly inversion with multiplier $\widehat K(H\theta)$, whose support lies inside $[-\pi,\pi]$ for large $n$; evenness removes any sign convention issue.

The window law implies that for any fixed $a<b$, the mass on $[n+aH,n+bH)$ is asymptotic to $(b-a)H\pi/(n\log^2 n)$. On every block of width $H$ intersecting the support of $\chi(m/n)$ the mass is uniformly $O(H/(n\log^2 n))$ by the same window law (any contradictory sequence of such blocks has starting level $m$ comparable to $n$, and the window law holds along arbitrary sequences: $H/m\to0$ and $H\log m/(m\log\log m)\to\infty$ uniformly for $n/2\le m\le2n$). Approximate $K$ on bounded intervals by step functions, noting that $\chi=1$ there after rescaling; bound the remaining block sums by Schwartz decay. The smoothed expression is asymptotic to $\pi/(n\log^2 n)\int K$. This proves the stated local limit.
