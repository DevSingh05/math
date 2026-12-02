# First collision in a perturbed Newtonian lattice

An answer to the timing part of [MathOverflow question 128796](https://mathoverflow.net/questions/128796), "Infinitely many planets on a line, with Newtonian gravity".

Put unit point masses at the integers, all initially at rest. Move mass zero to $\epsilon$, where $0<\epsilon<1/2$. Use the attractive inverse-square law on the line with $G=1$. The source asks about collision time, initial directions, and the identity of the first colliding pair. [Is It Solved entry](https://isitsolved.com/longlist/IIS-L-26765) · [Left to Solve entry](https://lefttosolve.com/p/mo-128796) · [Original MathOverflow question](https://mathoverflow.net/questions/128796/infinitely-many-planets-on-a-line-with-newtonian-gravity)

**Sharper result (added 2 December 2026).** The error term converges:
$$
 T_\epsilon=\frac{\log(1/\epsilon)+\tfrac12\log\log(1/\epsilon)}{\sqrt{7\zeta(3)}}+c+o(1),\qquad c\approx-0.0971091,
$$
where $c$ is an explicit convergent integral; no closed form is claimed. [Derivation](collision-constant.md). **First pair, partly.** At the onset of the nonlinear regime the pair $(0,1)$ provably has the smallest gap and the fastest closing speed, leading its nearest rivals by a relative margin of order $1/\log(1/\epsilon)$. We do not prove that it collides first, or that the first collision is not simultaneous. [Pair-ordering estimate](pair-order.md)

**Collision-time theorem.** There is a positive finite first collision time $T_\epsilon$. In the localized solution class described below, as $\epsilon\downarrow0$,
$$
 T_\epsilon=\frac{\log(1/\epsilon)+\tfrac12\log\log(1/\epsilon)}
                  {\sqrt{7\zeta(3)}}+O(1).
$$
All masses keep their initial directions of motion on a common positive time interval. The proof of the time formula does not determine the labels of the first pair, or whether multiple pairs collide simultaneously.

## 1. The flow before collision

Write $x_i=i+u_i$ and $g_i=x_{i+1}-x_i$. In the Banach space $c_0(\mathbb Z)$ of displacements tending to zero at both ends, use the open set $\inf_i g_i>0$. The acceleration is
$$
 F_i(u)=\sum_{k\ge1}\big[(k+u_{i+k}-u_i)^{-2}-(k+u_i-u_{i-k})^{-2}\big].
$$
When all gaps exceed $g>0$, distances over $k$ sites are at least $kg$. The sum converges uniformly and lies in $c_0$ by termwise convergence at infinity and a summable majorant. The mean-value theorem gives a sup-norm Lipschitz bound $C_g\|u-v\|_\infty$ on this convex gap domain, by summing $k^{-3}$. The first-order system for $(u,\dot u)$ thus has a unique local solution in $c_0\times c_0$. It extends through any finite endpoint where the gaps stay uniformly positive: acceleration is uniformly bounded there, displacement and velocity have norm limits, and local existence restarts the flow.

For the initial directions use the norm $\|u\|_*=\sup_i(1+|i|)^3|u_i|$. On the same gap domain the force is Lipschitz also in this norm. Indeed its difference is dominated pointwise by a constant times $|u-v|$ plus the convolution of $|u-v|$ with $(1+|k|)^{-3}$. The latter kernel convolved with itself is bounded by a constant times itself, by splitting at $|k|\ge|i|/2$ or $|i-k|\ge|i|/2$. Local existence in the weighted space agrees with the solution above. In particular $\|F(u(t))-F(u(0))\|_*\to0$. At time zero, for $i\ge1$ the acceleration is $i^{-2}-(i-\epsilon)^{-2}$, and for $i=-j\le-1$ it is $(j+\epsilon)^{-2}-j^{-2}$. Both are negative, of magnitude at least $c\epsilon(1+|i|)^{-3}$ by the mean-value theorem. At zero each right force exceeds its paired left force. Weighted continuity preserves all these signs simultaneously for a positive time; integration from rest proves the velocity assertion.

## 2. The shortest gap and actual collision

Let $m(t)=\inf_i g_i(t)$. Since $g_i\to1$, adding the constant candidate $1$ turns the infimum into an attained minimum at every time. At a minimizing actual gap of length $g=m(t)$, mutual attraction contributes $-2/g^2$ to $g_i''$. An exterior particle at distance $r$ from the nearer endpoint contributes $r^{-2}-(r+g)^{-2}$, a positive decreasing function of $r$. The $j$th particle outside the pair on either side has $r\ge jg$. Thus the total external contribution is at most
$$
 2\sum_{j\ge1}\big[(jg)^{-2}-((j+1)g)^{-2}\big]=2/g^2 .
$$
Every active candidate has second derivative at most zero, including the constant candidate. Consequently $m$ is concave. For detail, if $m$ fell strictly below a chord, add to that chord a sufficiently small positive multiple of $(t-a)(t-b)$ on the chord interval $[a,b]$. The difference between $m$ and this strictly convex quadratic has a negative interior minimum. Any active candidate touches the shifted quadratic there from above, contradicting its nonpositive second derivative. Continuity of $m$ follows from sup-norm continuity of the gaps.

The initial minimum $1-\epsilon$ is unique and isolated at gap $(0,1)$. Its acceleration is strictly negative because exterior distances do not all attain the bounds $jg$. Thus the minimum initially decreases from rest. Concavity forces a finite maximal time, and $m$ decreases to zero there by continuation.

Here is why this endpoint is realized by particle positions. For *any* gap, $g_i''\ge-2/g_i^2$ because exterior attractions contribute nonnegatively. At a time $t_0$ just before the endpoint $T$, all sufficiently distant gaps exceed $3/4$ and have velocities greater than $-1$, by membership in $c_0$. Until falling to $1/2$ they have acceleration at least $-8$. These gaps stay above $1/2$ for a common absolute interval (for example $1/10$) or up to $T$. Choose $T-t_0<1/10$. Only a finite central block can then contain vanishing gaps, and exterior forces on every particle of that block are bounded uniformly by the summable inverse squares of the tail separations, taking the two boundary gaps among the protected ones.

The block center of mass has bounded acceleration by internal cancellation and hence a finite position limit. For each prefix of the block in spatial order, the sum of its positions has acceleration bounded from below: internal forces cancel and the remaining block particles pull to the right. That sum is bounded above by its size times the block mean. Adding a fixed positive quadratic makes it convex; a convex function bounded above near a finite right endpoint has a finite limit there (a tangent at $t_0$ bounds it below). Differences give finite limits for all block positions. Since their minimum gap goes to zero, some adjacent pair really meets at $T$.

## 3. Growth from the single-site disturbance

The linearized acceleration is $Lu_i=2\sum_{k\ge1}(2u_i-u_{i+k}-u_{i-k})/k^3$. Its Fourier multiplier is
$$
 \lambda(\theta)^2=4\sum_{k\ge1}(1-\cos k\theta)/k^3.
$$
The unique maximum on the frequency circle occurs at $\pi$. Indeed the derivative on $(0,\pi)$ is $4\sum\sin(k\theta)/k^2>0$: use $1/k^2=\int_0^1(-\log v)v^{k-1}dv$ and sum the sine series, giving the positive integrand $(-\log v)\sin\theta/(1-2v\cos\theta+v^2)$. At the maximum, $\lambda(\pi)=\Lambda=\sqrt{7\zeta(3)}$, and $(\lambda^2)''(\pi)=-4\log2$ by the locally uniformly convergent cosine series there. In particular the maximum is quadratic.

Work with inverse Fourier transforms of integrable functions on the frequency circle, normed by the $L^1$ norm with normalized measure. This is a Banach algebra of sequences under pointwise multiplication, it embeds in $c_0$, and lattice shifts are isometries. The transform of the initial displacement is the constant $\epsilon$. For the linear displacement $v(t)$ the transform is $\epsilon\cosh(t\lambda)$. With
$$
 B(t)=\epsilon e^{\Lambda t}/\sqrt{1+t},
$$
we have $\|v(t)\|\le C B(t)$ at all times and $v_0(t)-v_1(t)\ge c B(t)$ for all sufficiently large $t$. The first estimate integrates a Gaussian majorant near the quadratic maximum and an exponentially smaller contribution away from it. The second integrates $(1-\cos\theta)\epsilon\cosh(t\lambda)$ over $|\theta-\pi|\le t^{-1/2}$ on the circle. In particular the factor $t^{-1/2}$ is essential for a *single-site* displacement.

For small algebra norm, $F(u)=Lu+N(u)$ with $\|N(u)\|\le C\|u\|^2$. To verify this, expand each inverse square in powers of its shifted difference divided by $k$. The constant terms cancel, the linear terms give $L$, and the terms of degree at least two are bounded by $C k^{-4}\|u\|^2$ when $2\|u\|\le1/2$. This convergent expansion also gives local existence in the algebra. By uniqueness it is the same physical solution. Duhamel's formula has propagator $\sinh(t\lambda)/\lambda$, with its continuous value at zero. Its multiplier norm is at most $\sinh(t\Lambda)/\Lambda\le C e^{\Lambda t}$. Finally
$$
 \int_0^t e^{\Lambda(t-s)}B(s)^2\,ds\le C B(t)^2,
$$
by splitting at $t/2$ or integrating $e^{\Lambda s}/(1+s)$.

Fix a sufficiently small constant $\delta>0$. Up to the first time $t_\delta$ when $B(t)=\delta$, a continuity bootstrap gives $\|u(t)\|\le 2C B(t)$ and $\|u(t)-v(t)\|\le C'B(t)^2$. Indeed assuming the first estimate, Duhamel gives the second, which strictly improves the first for small $\delta$. The velocity remains bounded on each finite interval here by integrating the bounded acceleration; thus the bootstrap continues through $t_\delta$. All gaps remain positive up to that time.

At $t_\delta$ the actual gap at $(0,1)$ is at most $1-c_1\delta$ for small $\epsilon$, by the linear gap estimate and the quadratic error. At $t_\delta-D$, every gap is at least $1-C_2B(t_\delta-D)\ge1-c_1\delta/2$ if $D$ is a sufficiently large fixed constant and $\epsilon$ is sufficiently small. The secant slope of $m$ on these two times is therefore at most $-c_1\delta/(2D)$. By concavity this forces collision within another $2D/(c_1\delta)$ time. Hence $T_\epsilon=t_\delta+O(1)$. Taking logarithms of $B(t_\delta)=\delta$ yields the displayed expansion, including the positive log-log correction.

## Numerical check

An independent simulation by the referee ([simulate.py](simulate.py)): the lattice is frozen outside $|i|\le M$ with Euler–Maclaurin tail forces, in a displacement form that avoids cancellation, with an adaptive Dormand–Prince integrator. The collision time is the same to eight decimals for $M=60,100,120,200$. Here $\Lambda=\sqrt{7\zeta(3)}$.

| $\epsilon$ | $T_\epsilon$ | $T_\epsilon-\log(1/\epsilon)/\Lambda$ | $T_\epsilon-[\log(1/\epsilon)+\tfrac12\log\log(1/\epsilon)]/\Lambda$ |
|---|---|---|---|
| $10^{-1}$ | 0.97677 | 0.183 | +0.039 |
| $10^{-2}$ | 1.84198 | 0.254 | −0.009 |
| $10^{-4}$ | 3.51182 | 0.337 | −0.046 |
| $10^{-8}$ | 6.78420 | 0.434 | −0.068 |
| $10^{-16}$ | 13.24123 | 0.541 | −0.081 |
| $10^{-30}$ | 24.45591 | 0.642 | −0.088 |
| $10^{-100}$ | 80.22245 | 0.844 | −0.094 |
| $10^{-300}$ | 239.16723 | 1.031 | −0.096 |

A second simulation, started from the linear solution at small amplitude ([simulate_small_eps.py](simulate_small_eps.py)), reaches far smaller $\epsilon$ and agrees with the constant $c=-0.0971091317$ computed independently from the integral ([constant.py](constant.py)):

| $\epsilon$ | $T_\epsilon-[\log(1/\epsilon)+\tfrac12\log\log(1/\epsilon)]/\Lambda$ | first pair | second-smallest gap at impact |
|---|---|---|---|
| $10^{-300}$ | −0.0958779 | (0,1) | 0.043 |
| $10^{-1000}$ | −0.0966944 | (0,1) | 0.019 |
| $10^{-3000}$ | −0.0969571 | (0,1) | 0.009 |
| $10^{-10000}$ | −0.0970590 | (0,1) | 0.004 |
| $10^{-30000}$ | −0.0970911 | (0,1) | 0.002 |
| $10^{-100000}$ | −0.0971034 | (0,1) | 0.0009 |

The approach to $c$ fits $[\log L/(4\Lambda)+0.288]/L$ with $L=\log(1/\epsilon)$; that rate is numerical only. Note the last column: the runner-up gap at impact tends to zero, so neighbouring collisions become nearly simultaneous as $\epsilon\to0$, which is why proving which pair is first is delicate.

Without the log-log term the difference drifts; with it the difference stays bounded and appears to settle near $-0.096$. In every run the first collision is between masses 0 and 1. That is numerical evidence only: which pair collides first is not proved here.

## Scope, credit and prior work

**What the question asks and what is answered.** The question (score 22, no answers) asks whether there is positive time before any collision, whether masses 0 and 1 collide first, whether there is positive time before any planet turns around, and how long until the first collision, "perhaps just an approximation for small $\epsilon$". Answered here with proof: the collision time for small $\epsilon$, up to a bounded error; that a first collision happens at a finite positive time; and that all masses keep their initial directions for a positive time. Not answered: which pair collides first (numerically it is 0 and 1 down to $\epsilon=10^{-100000}$, and it provably leads at the onset of the nonlinear regime), whether simultaneous collisions can occur, a closed form for $c$, and any quantitative statement at a fixed $\epsilon$.

**Credit.** Positive collision-free time is sketched in Anthony Quas's comment on the question. The initial dipole forces and a heuristic that 0 and 1 collide first are in Luboš Motl's answer on Physics Stack Exchange, where another answer simulates 31 bodies at $\epsilon=0.1$ and finds about one unit of time, in line with $0.977$ above. [Physics discussion](https://physics.stackexchange.com/questions/56843/infinitely-many-planets-on-a-line-with-newtonian-gravity)

**Solution class.** The proof works with displacements tending to zero at infinity. The Lipschitz estimate holds for all bounded displacements, so the solution is unique among those; non-uniqueness could only come from unbounded displacements.

**Prior work.** We found no earlier collision-time formula, logarithmic heuristic or growth rate $\sqrt{7\zeta(3)}$ for this chain in the threads or by web search. Not checked: the literature on Maxwell's ring of satellites, whose large-ring limit may contain the same lattice sum, so the linearisation itself should not be assumed new. If any of this is known, please open an issue and we will credit it.

**How far it has been checked.** Written proofs, read line by line by a second reader, with the independent simulations above. The two newer notes are proved modulo routine detail: the weighted-norm bootstrap in the pair-ordering note is sketched, and the constant's derivation relies on it. Two routine points are left implicit in the text: the algebra used in section 3 has no unit (harmless, since constant terms cancel before expansion), and the lower bound $T_\epsilon\ge t_\delta$. Not formalised in Lean.

Produced with AI assistants: Codex (OpenAI) found and wrote the proof; Claude (Anthropic) refereed it.
