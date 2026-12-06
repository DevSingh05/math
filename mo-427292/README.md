# Hamilton cycles in random graphs at the minimum admissible edge count

An answer to [MathOverflow question 427292](https://mathoverflow.net/questions/427292) (Dmytro Taranovsky).

Dmytro Taranovsky asks for the Hamiltonicity probability of the uniform **labelled simple** graph on $n=3m$ vertices with $4m$ edges, minimum degree two, and no distinct degree-two vertices at distance one or two. Write $X$ for its number of undirected Hamilton cycles. [Original question](https://mathoverflow.net/questions/427292/hamilton-cycles-in-random-graphs-with-just-enough-connectivity)

**Result.** There exists $0<C<\infty$ such that $\Pr(X>0)\sim C/\sqrt n$. We characterize $C$ by a limiting matching experiment below. Conditional on Hamiltonicity, the probability of having multiple Hamilton cycles has a strictly positive limit. Thus the proposed probability scale holds and the conjectured conditional uniqueness fails. A polynomially capped exhaustive algorithm finds a cycle with probability tending to one under the conditional law.

## The exact model and the first moment

If $a$ vertices have degree two, the other $3m-a$ each contribute at least one unit of excess above degree two. The total excess is $2m$, so $a\ge m$. The $2a$ neighbors of the degree-two vertices are distinct and have higher degree, hence $2a\le3m-a$. Equality follows in both counts. Every higher-degree vertex has degree three and exactly one degree-two neighbor.

After fixing the two label classes, pair the $2m$ high vertices by a uniform perfect matching $M$ and subdivide each edge using a different low vertex in uniform order. Independently place a uniform simple 2-factor $F$ on the high vertices. This gives each admissible graph equally often by unique recovery of its data. An edge of $M$ may also occur in $F$: the subdivided edge gives a two-edge path and the original graph is still simple. A Hamilton cycle must use every such path. It corresponds bijectively to a perfect matching $P$ contained in $F$ such that $P\cup M$ is one alternating cycle.

Write $h_m=2^{m-1}(m-1)!/(2m-1)!!\sim\sqrt{\pi}/(2\sqrt m)$, the probability that a uniform matching completes a fixed matching to one cycle. Count by cyclically arranging the $m$ pairs and orienting each pair, identifying reversal. Let $Z_m$ be the number of simple 2-factors. Labelled cycle enumeration gives
$$
 Z_m=(2m)![z^{2m}](1-z)^{-1/2}\exp(-z/2-z^2/4).
$$
The coefficient is asymptotic to $e^{-3/4}/\sqrt{2\pi m}$ by the binomial series and the analytic factor at one. Counting ordered pairs of disjoint matchings $(P,Q)$ counts each $F$ with multiplicity equal to the number of choices of $P\subseteq F$, since $Q=F\setminus P$. Two uniform independent matchings are disjoint with probability tending to $e^{-1/2}$, also proved by the cycle-count calculation below. Therefore
$$
 \mathbb E X=h_m(2m-1)!!^2\,\Pr(P\cap Q=\varnothing)/Z_m
 \sim \frac{\sqrt{3\pi/2}\,e^{1/4}}{\sqrt n}.
$$

## The law seen from a marked Hamilton cycle

Give each graph weight proportional to $X$ and choose one of its cycles uniformly. Denote this law by $\Pr_*$. Equivalently choose $P$ uniformly, $Q$ uniformly among matchings disjoint from $P$, and $M$ uniformly among matchings compatible with $P$ (one alternating cycle), independently of $Q$ given $P$. Put $F=P\cup Q$. The defining identity is
$$
 \Pr(X>0)=\mathbb E X\,\mathbb E_*[1/X].
$$
It remains to show that $X$ under this marked law converges to a finite positive integer-valued random variable $Y$.

Every other perfect matching contained in $F$ is obtained by flipping a subset of the alternating $P,Q$ cycles, exchanging the two colors on each selected cycle. Define the size of a flip to be the total number $s$ of $P$ edges selected. The empty flip is the marked solution. Conditional on $P,Q$, every particular nonempty flip succeeds with probability at most $D/\sqrt{s}$ for an absolute $D$. To see this, write $M\cup P$ as a uniform cyclic ordering of the $P$ pairs with independent uniform orientations (identifying cyclic shifts and reversal). Delete the unselected pairs from this ordering, shortcutting through the deleted paths. The outside connections on the $2s$ selected vertices give a uniform matching $B$ conditional on compatibility with the restricted $P$. The flip succeeds precisely when $B$ is compatible with the restricted $Q$. These two prescribed matchings are edge-disjoint. The uniform two-matching counting bound of Glock and Sgueglia gives probability $O(1/s)$ that an *unconditioned* uniform $B$ is compatible with both. Dividing by $h_s$ proves the claim, with small $s$ absorbed in $D$. [Glock and Sgueglia, counting theorem in §1.1](https://arxiv.org/html/2510.01949v2) · [Kim and Wormald, matching compatibility](https://users.monash.edu.au/~nwormald/papers/hhpre.pdf)

## Large successful flips are negligible in probability

For an **unconditioned** uniform $Q$ on the fixed $P$ pairs, let $C_j$ count alternating cycles containing $j$ pairs, including $j=1$ for coincident edges. Their law on $\sum j C_j=m$ is proportional to
$$
 \prod_{j=1}^m \frac{(1/(2j))^{C_j}}{C_j!}.
$$
Indeed, partition the labelled pairs into blocks; on a given $j$-block there are $2^{j-1}(j-1)!$ possible cycles. The common factor in the count is $2^m m!$. The normalizing coefficient is $u_m=[z^m](1-z)^{-1/2}=\binom{2m}m4^{-m}$. For fixed $L$, the first $L$ counts converge jointly to independent Poisson variables of means $1/(2j)$: their joint factorial moments are the Poisson moments times $u_{m-d}/u_m\to1$, where $d$ is the fixed total size marked. This proves the disjointness probability used above. Conditioning on $C_1=0$ preserves the limits for $2\le j\le L$, and transfers all vanishing-probability bounds below.

Write $N_L=\sum_{j\le L}C_j$ and use natural logarithms. With probability tending to one in the iterated sense ($m\to\infty$, then $K\to\infty$), simultaneously for all dyadic $L$ between $K$ and $2m$,
$$
 N_L\le0.70\log L.
$$
Here are explicit tail bounds. For $L\le m^{0.85}$ and $r=\lfloor0.04\log L\rfloor$, marking an ordered list of $r$ distinct cycles gives
$$
 \mathbb E(N_L)_r\le 2\left(\tfrac12\sum_{j\le L}1/j\right)^r ,
$$
where $(v)_r$ is the falling factorial. Indeed the total marked size is at most $rL\le m/2$ for large $m$, and $u_{m-d}/u_m\le2$ throughout this range. On violation the falling factorial is at least $(0.66\log L)^r$. Markov's inequality gives $O(L^{-c})$ for some $c>0$, summable on dyadic scales. For $L>m^{0.85}$ use the total count: its probability generating function is $\prod_{i=0}^{m-1}(i+z/2)/(i+1/2)$, the product for independent Bernoulli variables with success probabilities $1/(2i+1)$. Its mean is $\tfrac12\log m+O(1)$ and variance is $O(\log m)$; hence the total is at most $0.57\log m$ with probability tending to one. This is below $0.70\log L$.

On this simultaneous event, the number of subsets capable of a flip of size in $(L/2,L]$ is at most $2^{N_L}\le L^{0.70\log 2}$. By the conditional compatibility bound, the probability over $M$ of any successful flip in that band is at most $D\sqrt{2}\,L^{0.70\log 2-1/2}$. The exponent is strictly negative. Summing on dyadic scales gives
$$
 \lim_{K\to\infty}\limsup_{m\to\infty}\Pr_*(\text{some successful flip has size greater than }K)=0 .
$$
This estimate concerns typical marked graphs. Simply summing unrestricted expected numbers of pairs of solutions does not give the needed conclusion.

## Limit, nonuniqueness and algorithm

To define $Y$, sample independent Poisson counts of mean $1/(2j)$ for each $j\ge2$, creating disjoint alternating $2j$-cycles with specified $P,Q$ edges. Attach independent uniform $[0,1]$ positions and independent fair orientations to their $P$ pairs. For each finite nonempty subset of cycles, restrict the position order to its pairs and use the induced cyclic order and orientations to connect consecutive pairs. Count the subset if these connections together with the selected $Q$ edges make one cycle. Include the empty subset once.

For fixed $K$, the marked finite-graph count restricted to flip sizes at most $K$ converges to the corresponding restricted limit count: only $C_2,\ldots,C_K$ and the relative order and orientations of their pairs enter. Given the counts, these relative orders and orientations have exactly the law in the construction for every $m$. The large-flip probability bound transfers to any finite band $(K,J]$ in the limit, and then to $(K,\infty)$ by increasing $J$. Thus $1\le Y<\infty$ almost surely and the full marked counts converge in distribution to $Y$. Boundedness of the reciprocal gives the requested constant
$$
 C=\sqrt{3\pi/2}\,e^{1/4}\,\mathbb E[1/Y]\in(0,\infty).
$$

There is positive probability of a $j=2$ cycle in the limit. Select the first such cycle by an order independent of the positions and orientations. On its four vertices there are two matchings compatible with its $P$; exactly one is also compatible with its $Q$. The single flip on this cycle therefore succeeds with probability $1/2$. In particular $\Pr(Y>1)\ge(1-e^{-1/4})/2$. Returning to the original law yields
$$
 \lim_{m\to\infty}\Pr(X>1\mid X>0)
 =\frac{\mathbb E[\mathbf1_{\{Y>1\}}/Y]}{\mathbb E[1/Y]}>0 .
$$

Finally, enumerate the two matching choices on each even component of $F$, testing connectivity with $M$ in linear time per choice. Under the marked law there are at most $0.57\log m$ components with probability tending to one. The same holds conditional on $X>0$ in the original law, by weighting with $1/X\le1$ and dividing by $\mathbb E_*[1/X]$, bounded away from zero. Stopping after $m$ candidate choices gives a polynomial-time search that finds a Hamilton cycle with high probability conditional on existence. Reaching the cap gives an inconclusive outcome.

## Checks and status

For a fixed suppressed matching on four high vertices the three possible simple 2-factors have cycle-count histogram $\{1:2,2:1\}$. On six high vertices the 70 factors give $\{0:22,1:32,2:16\}$. Two implementations agree for every factor: exhaustive Hamilton tours in the original expanded graph and testing the residual perfect matchings after suppression. These are checks of the model and counts; the limiting conclusions use the proof above. [Reproducible verifier](verify-427292.js)

**What matches the question and what does not.** The asker expected probability $(C\pm o(1))/\sqrt n$: confirmed, with $C$ given by the limit experiment (no numerical value is claimed). The asker also expected the Hamilton cycle to be unique with high probability when it exists: that is false. A four-cycle among the degree-three vertices appears with probability bounded below, and then a second Hamilton cycle exists with conditional probability one half.

**What the proof depends on.** One outside result: Theorem 1.4 of Glock and Sgueglia ([arXiv:2510.01949](https://arxiv.org/abs/2510.01949), a 2025 preprint), which says that for any two edge-disjoint perfect matchings on $2s$ vertices a uniform perfect matching forms a Hamilton cycle with both with probability $\Theta(1/s)$. Everything else is elementary counting. The margin in the large-flip estimate is small but positive: the exponent is $0.70\log 2-1/2\approx-0.015$.

**How far it has been checked.** A written proof, checked by hand by a second reader (model reduction, first moment, marked law, flip bound, cycle-count tails, limit and nonuniqueness), with the cited theorem read in the source. Exact counts for 4 and 6 degree-three vertices agree between two methods. Not formalised in Lean and not read by a human specialist.

**Prior work.** The thread credits Brendan McKay's reduction and points to Kim and Wormald. Another AI project lists the positive-constant limit as a statement without proof. Searches by identifier, author and terminology found no earlier resolution of the probability or of the uniqueness question; they were not exhaustive. If there is one, please open an issue and we will credit it. [Source thread](https://mathoverflow.net/questions/427292/hamilton-cycles-in-random-graphs-with-just-enough-connectivity)

Produced with AI assistants: Codex (OpenAI) found and wrote the proof; Claude (Anthropic) refereed it.

## Related work on Left to Solve (added 6 December 2026)

This result was first announced on our index page on 30 November 2026. Independently, the GitHub user FelixGraeber posted a written proof of the same three conclusions on 1 December 2026, by a different route (Kim–Wormald and an Ewens coupling): [comment](https://github.com/lefttosolve2/open-math-agents/pull/119095#issuecomment-7302402861).
