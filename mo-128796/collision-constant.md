# Limit of the bounded correction to the first collision time

Let $L=\log(1/\epsilon)$, $\Lambda=\sqrt{7\zeta(3)}$, $\kappa=\log(2)/\Lambda$ and $t_*=(L+\tfrac12\log L)/\Lambda$. In the units of the timing manuscript, define
$$
 c_*=\frac{\Lambda}{4\sqrt{\pi\log2}},\qquad
 E(a)=8a^2\sum_{k\ge1,\ k\ {\rm odd}}\frac{1}{k(k^2-4a^2)}.
$$
The limiting correction is the convergent quadrature
$$
 \lim_{\epsilon\downarrow0}(T_\epsilon-t_*)=
 \frac1\Lambda\log\frac{1/2}{c_*}
 +\int_0^{1/2}\left(\frac1{\sqrt{E(a)}}-\frac1{\Lambda a}\right)\,da .
$$
This identifies the constant without an empirical fit. No elementary or integral-free special-function evaluation is asserted.

**The local limits.** Translate lattice configurations by any even integer $j_\epsilon$ and translate time by $t_*$. Pass to a subsequence such that $j_\epsilon/\sqrt{t_*}\to y$ in the extended real line. At fixed, sufficiently negative shifted time $s$, Fourier inversion in the timing proof gives at each fixed site $i$
$$
 v_{i+j_\epsilon}(t_*+s)\ \longrightarrow\
 (-1)^i c_* e^{\Lambda s}\exp(-y^2/(4\kappa)).
$$
At infinite $y$ the last exponential means zero. Indeed $\lambda(\pi+q)=\Lambda-\kappa q^2+o(q^2)$; the growing half of the hyperbolic cosine and the normalized Gaussian integral give $1/(4\sqrt{\pi\kappa})$ before the factor $\sqrt{L/t_*}\to\sqrt\Lambda$. The rescaled density converges in $L^1$, sufficient even for unbounded rescaled frequencies. The velocity limit is $\Lambda$ times the same expression.

The nonlinear solution can be extracted locally in space and uniformly on compact time intervals in this negative-time regime. Bounded displacements and a uniform positive gap give bounded accelerations; the velocity bound follows from Duhamel. A diagonal compactness argument and the uniformly summable force tails pass the equation to the limit. The two-site difference bound from [the pair note](pair-order.md) tends to zero there, so every such limit is two-periodic. Its mean displacement has zero second derivative by pairwise cancellation (equivalently by summing the two explicit periodic forces). Its displacement and velocity go to zero as $s\to-\infty$, so its mean vanishes. Write it as $(-1)^i a(s)$. The small-amplitude estimates give
$$
 a(s)=c_y e^{\Lambda s}+O(e^{2\Lambda s}),\qquad
 a'(s)=\Lambda c_y e^{\Lambda s}+O(e^{2\Lambda s}),
 \quad c_y=c_*\exp(-y^2/(4\kappa)).
$$
For $y=\pm\infty$ set $c_y=0$.

The exact force at an even site is
$$
 a''=\sum_{k\ge1,\ k\ {\rm odd}}[(k-2a)^{-2}-(k+2a)^{-2}].
$$
The even separations cancel. Integration using the zero energy at $-\infty$ gives $(a')^2=E(a)$; the summands can equivalently be written as $(k-2a)^{-1}+(k+2a)^{-1}-2/k$. For $c_y>0$ the positive branch is selected near $-\infty$ and persists. Since $E(a)=\Lambda^2a^2+O(a^4)$ at zero, quadrature gives a unique increasing solution with the prescribed exponential coefficient. For $c_y=0$ any nonzero zero-energy orbit tending to zero at $-\infty$ would, by the same quadrature and symmetry, have a nonzero coefficient, so the limit is the equilibrium. All profiles for finite $y$ are time translates of the central one, delayed by $y^2/(4\kappa\Lambda)$. The central time to reach $1/2$ is the displayed quadrature, denoted by $s_c$. The integrand is integrable at both endpoints.

**Passing from local profiles to the first collision anywhere.** At a fixed sufficiently negative $s_0$, all sequences of even translations have subsequences converging locally, together with their velocities, to the classified profiles. On every $[s_0,S]$ with $S<s_c$, all these profiles have gaps at least $d=1-2a_0(S)>0$, where $a_0$ denotes the central increasing solution. The original chains stay uniformly separated on this interval for small $\epsilon$. Here are details for this noncompact-lattice step. Choose $s_0$ sufficiently negative that the small-amplitude bounds give gaps greater than $d/2$ at $s_0$. If a chain first reached $d/2$ by $S$, extract a subsequence of these first times, translating an offending bond to index zero or one by an even translation. While all gaps are at least $d/2$, the force is uniformly bounded, and the shifted-time displacement and velocity bounds at $s_0$ propagate uniformly for this finite duration. Extract a local limit through the limiting first time, using equicontinuity up to the variable endpoints. It solves the chain with the classified initial profile. Uniqueness holds in bounded sequences with a positive gap by the sup-norm Lipschitz estimate (equivalently apply Grönwall coordinatewise and then take the supremum). The limit must therefore be that periodic profile. Its gap at the limiting first time is at least $d$, a contradiction. A collision before $S$ would also have crossed $d/2$. The same compactness and uniqueness now give convergence at fixed $S$ for each translated subsequence. In particular the minimum gap at shifted time $S$ tends to $1-2a_0(S)$: the central bond attains this limiting value and every translated limit is at least as large.

This proves $\liminf(T_\epsilon-t_*)\ge s_c$. For the reverse bound choose fixed $s_1<S<s_c$. The limiting minimum at $s_1$ exceeds that at $S$, so the corresponding secant is negative. Concavity of the actual minimum gap bounds the time remaining after $S$ by its height divided by the absolute secant slope. As $S\uparrow s_c$ the height tends to zero and the absolute slope stays bounded below. First let $\epsilon\to0$ and then $S\uparrow s_c$. This proves the matching upper limit. This reasoning does not select between bonds whose indices differ by a bounded amount.
