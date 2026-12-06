# Stopping when repeat coupons catch up with new ones

Results on the unequal-probability case of [MathOverflow question 456826](https://mathoverflow.net/questions/456826). A partial answer.

Draw independently from a finite probability vector. Write $K_t$ for the number of types seen in $t$ draws, $S_t=2K_t-t$, $T=\min\{t\ge1:S_t=0\}$, and $N=K_T=T/2$. DeepC asks for $\mathbb E N$ and is particularly interested in unequal probabilities. Kevin Costello describes the late-time occupancy equation and points out the missing early-stop probability when a single coupon has mass $1/3$. [Original question and discussion](https://mathoverflow.net/questions/456826/a-coupon-collector-ish-question)

**Results.** A triangular formula gives the exact answer for any finite vector (it runs over all subsets, so its cost grows like $3^n$; it is a formula, not a fast algorithm). For finitely many fixed heavy coupons and $n$ equal light ones, we give the macroscopic survival probability explicitly. With one heavy coupon of mass $a$, the expected terminal count is of order $n$, $n^{1/3}$, or one according as $a<1/2$, $a=1/2$, or $a>1/2$. The uniform-case constant and its occupancy equation are prior work. The one-heavy asymptotics below account for the early stopping which the occupancy equation alone misses.

## Exact finite answer

Discard zero-probability types. Write $p(A)=\sum_{i\in A}p_i$ and $w(A)=\Pr(\text{terminal set}=A)$. In increasing order of nonempty subsets calculate
$$
 w(A)=p(A)^{2|A|}-
 \sum_{\varnothing\ne B\subsetneq A}w(B)\,p(A)^{2(|A|-|B|)}.
$$
Then $\mathbb E N=\sum_A |A|w(A)$. To prove the formula, continue drawing after the stopping time. If all first $2|A|$ draws belong to $A$, the balance by then is nonpositive. Its unit steps and its initial positive step force a stop by that time. Conversely, stopping with set $B\subseteq A$ fixes $T=2|B|$, and the rest of the first $2|A|$ draws must lie in $A$. Their probability is the indicated independent power. These alternatives partition the event.

## A finite collection of heavy coupons

Fix $h$ heavy masses $a_1,\ldots,a_h>0$ summing to $a<1$ and distribute $b=1-a$ equally among $n$ light types. Introduce the *fresh-light process*, using the same heavy draws and treating every light draw as a new type. Its balance is $W_t+2J_t$, where $W_t$ is the walk with increment $+1$ on light and $-1$ on heavy, and $J_t$ counts distinct heavy types seen by $t$. Denote its first positive-time zero by $T_\infty$, allowing infinity. The finite balance is obtained by subtracting twice the number of repeat light draws, so $T\le T_\infty$. For fixed $m$, the two processes agree up to $m$ draws except with probability at most $\binom m2/n$.

### Light mass greater than one half

Let $b>1/2$ and $\tau>0$ be the unique positive root of $1-e^{-b\tau}=\tau/2$ (strict concavity and the slope at zero give uniqueness). Put $q=\Pr(T_\infty=\infty)$. Then $T/n$ converges in distribution to mass $1-q$ at zero and $q$ at $\tau$, and
$$
 \lim_{n\to\infty}\mathbb E N/n=q\tau/2 .
$$

Here is the separation of the two time scales. Fix $\delta>0$ small enough that $v=b(1-\delta)>1/2$ and $\delta<\tau$. Until time $\lfloor\delta n\rfloor$ the chance of a new light type alone is at least $v$. From any surviving balance $H$ the chance of hitting zero by that time is at most $((1-v)/v)^H$, by coupling to a biased nearest-neighbor walk. At fixed time $m$ use the fresh-light coupling. As $m\to\infty$, on eternal survival the balance tends to infinity by the law of large numbers for $W$; the probability of surviving past $m$ but eventually stopping tends to zero. These upper and lower bounds give $\Pr(T>\lfloor\delta n\rfloor)\to q$. They also give the same limit for any smaller fixed positive $\delta$.

For the continued draw sequence, the expected light count at $t$ equals $n[1-(1-b/n)^t]$. Changing one draw changes the count by at most one, so bounded differences and a union bound give uniform $o_{\Pr}(n)$ errors for all $t\le2(n+h)$. The heavy count adds at most $h$. The limiting scaled balance $2(1-e^{-bu})-u$ is strictly positive on compact subsets of $(0,\tau)$ and strictly negative beyond $\tau$. Hence every survivor to $\delta n$ first stops at $(\tau+o_{\Pr}(1))n$ apart from events of vanishing probability. Together with the result for arbitrarily small $\delta$ this gives the mixture. The deterministic bound $T\le2(n+h)$ permits convergence of means.

**Computing $q$.** For $S\subseteq H=\{1,\ldots,h\}$ put $a_S=\sum_{i\in S}a_i$ and $r_S=(1-\sqrt{1-4b a_S})/(2b)$, so $r_\varnothing=0$ and $r_H=a/b<1$. In descending order of subset size define
$$
 c_S=1-\sum_{U\supsetneq S}c_U r_U^{2(|U|-|S|)}.
$$
Then $q=c_\varnothing$. In particular with one heavy type $q=1-(a/b)^2$. At $a=1/3$ the large-outcome probability is $3/4$.

For the proof start the fresh-light process with positive balance $z$ and already-seen heavy set $S$. Its ruin probability is
$$
 f_S(z)=\sum_{U\supseteq S}c_U r_U^{z+2(|U|-|S|)}.
$$
With $0^0=1$ the boundary values at $z=0$ equal one. For $z\ge1$ direct substitution gives
$$
 f_S(z)= b f_S(z+1)+a_S f_S(z-1)+\sum_{i\notin S}a_i f_{S\cup\{i\}}(z+1):
$$
the coefficient for each $U$ combines using $br_U^2+a_U=r_U$ (the zero-root term for $S=U=\varnothing$ contributes zero for positive $z$). These bounded functions vanish uniformly as $z\to\infty$. Iterating to ruin or time $m$ now identifies the solution, since $W_m/m\to b-a>0$ on every surviving infinite trajectory almost surely. From the original zero balance one must take the first draw: the extinction probability is $bf_\varnothing(1)+\sum_i a_i f_{\{i\}}(1)=\sum_{U\ne\varnothing}c_U r_U^{2|U|}=1-c_\varnothing$.

### Light mass equal to one half

For $b=1/2$ and fixed heavy masses,
$$
 \mathbb E N=\Theta_h(n^{1/3}).
$$
Indeed after $j$ draws, before stopping, if $L_j$ light types have been seen, the conditional mean next increment is twice the unseen heavy mass minus $L_j/n$. Summing the drift to the bounded stopping time, whose initial and final balances are both zero, gives
$$
 \mathbb E\sum_{j<T} L_j/n\le 2h.
$$
For each heavy type $i$, its total expected unseen time even without stopping is $1/a_i$, so its mass contributes at most one to the sum before multiplication by two. For $j<T$, $L_j\ge j/2-h$. Summation, or completing the square in the resulting quadratic inequality, gives $\mathbb E T^2=O_h(n)$. Also, survival to $t$ forces the symmetric walk $W_j$ to stay above $-2h$ for $1\le j\le t$. Reflection and the central binomial bound give $\Pr(T>t)\le C_h/\sqrt{t+1}$. Summing this bound up to $m=\lfloor n^{2/3}\rfloor$ and using $\mathbb E[T\mathbf1_{T>m}]\le\mathbb E T^2/m$ for the remainder gives the upper bound.

For the lower bound, the first draw gives balance one. Up to time $m$, each surviving step has chance at least $v=(1-m/n)/2$ of increasing the balance. Couple from below with the walk of constant up probability $v$. A fair walk from one remains positive for $m$ steps and ends between $\sqrt m$ and $2\sqrt m$ with probability at least $c/\sqrt m$: reflection gives the difference of the binomial masses at displacements $y-1$ and $y+1$ for endpoint $y$, of order $1/m$ at each allowed parity in this interval. On these paths the likelihood ratio to change from fair to up probability $v$ is bounded below by a positive constant: its logarithm is bounded below by $-C[m(m/n)^2+\sqrt m\,(m/n)]\ge-C'$. The same argument with $m-1$ steps after the first draw proves $\Pr(T>m)\ge c'/\sqrt m$, hence $\mathbb E T\ge c'\sqrt m$. This establishes the order, without asserting a critical leading constant.

### Light mass less than one half

For $b<1/2$, $T_\infty$ has an exponential tail: survival through $t$ implies $W_t>-2h$ while $W_t$ has negative drift. Fixed-time coupling and the bound $T\le T_\infty$ give convergence of means. Bounded-increment optional stopping (or Wald's identity) yields $\mathbb E T_\infty=2\mathbb E J_{T_\infty}/(2a-1)$. With a single heavy type that coupon must have been seen by ruin, so $\mathbb E N\to1/(2a-1)$.

## Checks and status

The subset formula was checked against an independent enumeration of stopped words using exact integer weights for five probability vectors, including nonuniform vectors; every terminal subset agreed. The asymptotic results use the proofs above. [Verifier](verify-456826.js)

**Scope.** The asker wants $\mathbb E N$ and is most interested in unequal probabilities. Answered here: an exact formula for any finite vector, and the asymptotics when finitely many coupons are heavy and the rest are equal and light, including the early-stopping probability that the occupancy equation alone misses. Not answered: asymptotics for a general probability vector.

**Prior work and credit.** The uniform case is a theorem of Comets, Delarue and Schott ([arXiv:1309.0624](https://arxiv.org/abs/1309.0624), Theorem 2.2): with emission capital 2 their process is this one, and they prove $T/n\to\theta\mathbf 1_{\text{survival}}$ with $(1-e^{-\theta})/\theta=1/2$, early extinction included. Their two-time-scale argument is the template for the supercritical section here. In the thread, Kevin Costello gives the occupancy equation and raises the early-stopping problem with the $p_1=1/3$ example, and Timothy Chow's answer already uses the device of continuing to draw after the stopping time, which the exact formula here extends to unequal probabilities. The $n^{1/3}$ scaling at the critical point matches the standard critical scaling for epidemic final sizes. We found no earlier treatment of the unequal-probability formula or of the heavy-coupon survival probability; the searches were not exhaustive. If this is known, please open an issue and we will credit it. [Rumor final-size literature](https://doi.org/10.1007/s11134-021-09714-x)

**Checks.** A written proof, read line by line by a second reader. The referee's own programs ([referee_checks.py](referee_checks.py)) confirm: the exact formula against a direct dynamic program on five unequal vectors (for example $(1/2,1/3,1/6)$ gives $\mathbb E N=17/9$); the survival probability for two and three heavy coupons against a numerical solution of the chain to eight digits; $\mathbb E N/n=0.34078$ at $n=10^5$ against the limit $0.340796$ for $a=1/3$; local growth exponents $0.356,0.345,0.339,0.336$ for $n=10^3,\ldots,10^7$ at $a=1/2$, tending to $1/3$; and $4.998,2.000,1.250$ at $a=0.6,0.75,0.9$ against $1/(2a-1)$. Not formalised in Lean.

Produced with AI assistants: Codex (OpenAI) found and wrote the proofs; Claude (Anthropic) refereed them.

## Related work on Left to Solve (added 6 December 2026)

This result was first announced on our index page on 1 December 2026. Independently, notes on the [problem page](https://lefttosolve.com/p/mo-456826) (2 December 2026) contain the same subset recurrence, and a Lean 4 proof of the uniform-case limit by the GitHub user ECqwq was merged on 2 December 2026 ([file](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-456826.lean)).
