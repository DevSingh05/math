# Many boundary detours at an exact range

Fix $0<\epsilon<1/2$ and $A>0$, and put $s=\lfloor n^\epsilon\rfloor$. Write $V$ for the sites visited up to the first return (including zero) and $\partial_e V$ for its edges to unvisited sites. For some $c=c(\epsilon,A)>0$,
$$
 \Pr(R=n,\ |\partial_e V|< c n/s^2)=O(n^{-A}). \tag{6}
$$
The same proof gives (6) with $R=m$ in place of $R=n$, uniformly over $n/2\le m\le2n$, with $s$ still defined from $n$. This uniform form is what the ratio statement below uses at the two ranks $n$ and $n+d$.
This improves the deterministic lower bound of order $\sqrt n$ on the number of available boundary edges. The argument keeps track of how often the walk enters separated squares. In a square with relatively few entries there remains a positive probability of missing its center, even after the entry and exit sites are specified.

## Time cutoff

For large fixed $a$ a block of $\lceil a n\log n\rceil$ unrestricted steps has expected range greater than $2n$. The deterministic-time concentration bound in the [main proof](README.md) shows its probability of visiting at most $n+1$ sites is at most $n^{-\delta}$ for some $\delta>0$. Standalone range sizes on disjoint increment blocks are independent. Thus for $t_0=\lceil C_A n\log n\rceil$ with $C_A$ sufficiently large, $\Pr(T>t_0,R=n)=O(n^{-A-1})$: all completed blocks through $t_0$ would have range at most $n+1$.

## Excursions into squares

Tile the lattice by disjoint $s$-by-$s$ squares with lattice sides. Color each square by its two tile coordinates modulo 6. For one color at a time, call its squares cores. Enlarge each core by a margin of $s$ sites in every direction. Enlargements of different cores of the same color are disjoint and separated by at least one lattice step.

On a full unrestricted walk, wait for entry to any core, follow the walk through its first exit from that core's enlargement, and repeat. Each completed visit takes at least $\delta_0 s^2$ steps with conditional probability at least $p_0>0$ uniformly in its entrance site. For example the maximal-displacement inequality gives this for small absolute $\delta_0$ since the exit is at distance at least $s$. Hence except on an event of probability $O(\exp(-c' t_0/s^2))$, by time $t_0$ at most $K=\lceil C t_0/s^2\rceil$ visits are complete. Indeed among the first $K$ visits the number lasting at least $\delta_0s^2$ has a binomial lower-tail bound by iterated conditioning, and $C$ can be chosen so $p_0 K\delta_0s^2/2>t_0$. Recurrence ensures every visit and exit used in this argument exists almost surely.

Fix in advance an integer $j\le K$. Record the identities of the first $j$ cores visited, their entrance and exit sites, and all intervening outside path segments. Do **not** record the durations of the inside segments or condition on being before $t_0$. Given these records, the $j$ inside paths are independent walks run to their first exits, conditioned on their individual exit sites. This follows by multiplying the step probabilities of the path segments and summing over the unspecified inside paths. A core cannot be visited during any waiting segment except at the next entrance, nor inside an excursion to another core of the same color.

For a core with center lattice site $z$, entrance site $y$ on its boundary, first exit time $\tau$ from its enlargement and any attainable exit site $w$,
$$
 \Pr_y(H_z<\tau\mid S_\tau=w)
 =\Pr_y(H_z<\tau)\frac{\Pr_z(S_\tau=w)}{\Pr_y(S_\tau=w)}
 \le \frac{C'}{\log s}.
$$
For the hitting bound stop the planar potential kernel about $z$ at $H_z\wedge\tau$. Both $|y-z|$ and all exit distances from $z$ are between fixed positive multiples of $s$, so the logarithmic kernel estimate gives $\Pr_y(H_z<\tau)=O(1/\log s)$. For the ratio use interior Harnack for the positive exit-probability function: both sites lie in the interior of the enlargement with distance at least order $s$ from its edge, and a bounded chain of interior balls joins them. Exclude the core containing the initial site when applicable, as the first entry there need not be on its boundary. [Lawler and Limic, §§4.4 and 6.3](https://www.math.uchicago.edu/~lawler/srwbook.pdf)

## Counting incomplete squares

A visited but incompletely filled tile contains a boundary edge internally, because the tile is connected. If fewer than $c n/s^2$ boundary edges exist when the range reaches its terminal value $n$, at least $(1-c)n/s^2$ tiles are full: there are at least $(n+1)/s^2$ visited tiles altogether. For $c<1/2$, one of the 36 colors has at least $n/(72s^2)$ full cores. At the terminal time, at most one core of this color is partway through a visit. Therefore among the first $j$ completed visits for this color at least $n/(100s^2)$ distinct cores have been entered, after omitting the possible initial core, for large $n$.

For *each deterministic* $j\le K$ whose record contains this many distinct cores, at least half have at most $2K/(n/(100s^2))\le C_A'\log n$ visits. Given the record, the probability that any one of these cores still has its center unvisited is at least
$$
 (1-C'/\log s)^{C_A'\log n}\ge \rho_{\epsilon,A}>0 .
$$
The center-missing indicators are independent across these cores under this conditioning: they involve disjoint collections of inside paths. Each such core was already visited. A binomial lower-tail estimate now gives at least $c_{\epsilon,A}n/s^2$ incomplete cores except with probability $\exp(-c_{\epsilon,A}'n/s^2)$. Until completion of visit $j+1$, at most one of these cores can acquire its center. Take a union bound over all $j\le K$ and all colors. This reasoning applies at the random terminal time without imposing its value on the conditioned inside paths. Choosing the original $c$ smaller than the guaranteed fraction and including the time-cutoff error proves (6).

## Consequences for individual ranks

For each path outside the exceptional event in (6), one of the 16 directed matchings in the [boundary-detour argument](README.md#a-polynomial-upper-bound-by-adding-or-removing-two-step-excursions) has at least $c' n/s^2$ available pairs. We may therefore use a binomial averaging window $h=\lfloor c''\sqrt n/s\rfloor$. As before, bound the probability of the good paths at the target rank by the *whole* atom in each large cube; the other paths cost $O(n^{-A})$. The time comparison bounds the window mass by $O(h/(n\log^2 n)+1/\log^3 n)$. Thus for every fixed $\epsilon>0$ sufficiently small,
$$
 p_n=O_\epsilon\!\left(n^{-1/2+\epsilon}/\log^3 n\right).
$$

For the independent random matching used in (3), discard the same exceptions at both ranks. For each remaining path a bounded-degree thinning gives at least $c' n/s^2$ independent matching tests, hence at least $c''n/s^2$ available pairs except with exponentially small conditional probability. The same binomial log-ratio argument as in (3) now costs $O_{\epsilon,A}(|d|\,n^{-1/2+\epsilon}\sqrt{\log n})$, plus an arbitrarily small inverse-polynomial additive error. The [pointwise floor](near-linear-floor.md) absorbs that additive error. Consequently for every fixed $0<\gamma<1/2$,
$$
 \sup_{|d|\le n^\gamma}\left|\frac{p_{n+d}}{p_n}-1\right|\longrightarrow0
$$
by choosing $\epsilon<1/2-\gamma$. This leaves a gap between the scales of pointwise regularity and the known sharp window formula.
