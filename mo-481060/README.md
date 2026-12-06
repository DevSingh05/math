# The stained-glass window problem: which polygons cover the most area?

A partial answer to [MathOverflow question 481060](https://mathoverflow.net/questions/481060)
(asked by Dan in 2024, score 23, no answers).

Draw $N$ random chords in a circle, each joining two independent uniform points on the circle.
The chords cut the disk into convex polygons. As $N\to\infty$, which kind of polygon covers the
most total area?

**Answer so far.** Pentagons, covering about 34.4% of the disk, ahead of quadrilaterals at
about 30.0%. It is **proved** that the winner has at most seven sides: with probability
tending to one, no polygon type with eight or more sides covers the most area. We give an exact formula for the limiting area share of $k$-gons. That pentagons
are largest is supported by two independent simulations with a margin of more than 40 standard
errors, but it is **not proved**.

| Sides $k$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Area share, real chords, $N=4000$ | 0.0767 | 0.2999 | 0.3435 | 0.1931 | 0.0669 | 0.0160 | 0.0028 |
| Area share, real chords, $N=1000$ | 0.0758 | 0.2986 | 0.3422 | 0.1933 | 0.0671 | 0.0157 | 0.0028 |
| Limit formula, Monte Carlo | 0.0769 | 0.3039 | 0.3412 | 0.1940 | 0.0653 | 0.0160 | |

Rows 1 and 2 use 400,000 random points each (standard error about 0.0008). Row 3 uses 20,000
samples of the limiting model (standard error about 0.003).

## The limit formula

Let $A_k(N)$ be the total area of the cells with exactly $k$ sides. For a point $x$ of the disk
at distance $r<1$ from the centre, let $\mathcal C_x$ be the cell containing the origin in a
Poisson line process in the plane whose lines $z\cdot(\cos\theta,\sin\theta)=t$ have intensity

$$\lambda_x(\theta)\,dt\,d\theta,\qquad \lambda_x(\theta)=\frac{1}{\sqrt{1-r^2\cos^2(\theta-\arg x)}} .$$

Write $p_k(r)$ for the probability that $\mathcal C_x$ has $k$ sides. Then for each $k\ge 3$

$$\frac{\mathbb E A_k(N)}{\pi}\ \longrightarrow\ \alpha_k=2\int_0^1 r\,p_k(r)\,dr .$$

**Why.** The share of area in $k$-gons is the chance that a uniform random point of the disk
lands in a $k$-gon, so it is enough to study the cell around a fixed point $x$.
A random chord has a normal angle $\phi$, uniform on $[0,\pi)$, and an independent signed
distance $\rho$ from the centre with density $1/(\pi\sqrt{1-\rho^2})$. The chords passing close
to $x$ are those with $\rho\approx x\cdot u_\phi=r\cos(\phi-\arg x)$. Zooming in by a factor
$N$ around $x$, the $N$ chords converge to a Poisson line process with the intensity above.
The cell of the origin in that process is almost surely a bounded polygon in general position,
so its number of sides converges too. Integrating over $x$ (the integrand is at most 1) gives
the formula. Multiplying all intensities by a constant only rescales the picture, so it does
not change side counts.

$p_k(r)$ can be written as an explicit integral over $k$ lines (Campbell–Mecke formula with
the Poisson void probability):

$$p_k(r)=\frac1{k!}\int_{[0,2\pi)^k}\int_{(0,\infty)^k}\mathbf 1_{\mathcal A_k}
\exp\Big[-\int_0^{2\pi}\lambda_r(\phi)\,h(P,u_\phi)\,d\phi\Big]\prod_{i=1}^k\lambda_r(\theta_i)\,d\mathbf t\,d\boldsymbol\theta ,$$

where $P$ is the polygon cut out by the $k$ half-planes $z\cdot u_{\theta_i}\le t_i$, $h$ is
its support function, and $\mathcal A_k$ is the event that $P$ is bounded with exactly these
$k$ sides.

## Proved: the winner has at most seven sides

**The random shares settle down.** Let $F_{N,k}$ be the actual (random) area share of $k$-gons
with $N$ chords. Then $F_{N,k}\to\alpha_k$ in mean square, and the whole vector of shares
converges in probability in $\ell^1$. The reason: for two different interior points $x,y$, a
single chord passes within distance $R/N$ of both with probability $O(N^{-2})$, so the two
zoomed-in pictures become independent Poisson line processes. Hence
$\mathbb E F_{N,k}^2\to\alpha_k^2$, and the variance goes to zero. (Written as a sketch, like
the limit formula.)

**A bound on the average number of sides.** For any stationary Poisson line process in the
plane, the expected number of sides of the cell containing the origin is half the volume
product of its associated zonoid
([Schneider](https://www.cirm-math.fr/ProgWeebly/Renc1513/Schneider.pdf)), and the
Blaschke–Santaló inequality bounds that product by $\pi^2$. This holds for every direction
density, so if $K$ is a random variable with $\Pr(K=k)=\alpha_k$ then
$\mathbb E K\le \pi^2/2\approx 4.9348$.

**A most-common value cannot be large.** Suppose $k$ maximises $\alpha_k$, and put
$p=\alpha_k$, $b=1-p$. Every other value has probability at most $p$, so at most $jp$ of the
remaining mass sits on the $j$ smallest values $3,\dots,j+2$. By the tail-sum formula the
remaining mass contributes at least $\sum_{j\ge 1}(b-jp)_+\ \ge\ b^2/(2p)-b/2$ to
$\mathbb E(K-3)$ (trapezoid rule for a convex function). Adding the contribution $(k-3)p$ of
the value $k$ itself,

$$\mathbb E K\ \ge\ \tfrac32+(k-2)p+\frac1{2p}\ \ge\ \tfrac32+\sqrt{2(k-2)} .$$

For $k=8$ the right side is $\tfrac32+\sqrt{12}\approx 4.9641>\pi^2/2$, and it grows with
$k$. So no $k\ge 8$ maximises $\alpha_k$. Since $\alpha_k\to 0$, the maximum beats every
$k\ge8$ by a fixed margin, and by the convergence above the same is true of the actual shares
with probability tending to one. ∎

The candidates left are $k=3,4,5,6,7$.

## What was already in the thread

In the comments, Timothy Budd suggested the limit should be the side distribution of the
*Crofton cell* (the origin's cell for an isotropic Poisson line process), which is known to
have mean $\pi^2/2\approx 4.93$ sides and to peak at pentagons
([Hilhorst and Calka, arXiv:0802.1869](https://arxiv.org/abs/0802.1869), citing Matheron).
Peter Taylor reported that pentagons win empirically from about 100 chords on.

The formula here corrects that heuristic: the local line process is isotropic only at the
centre of the disk. Away from the centre, chords are more likely to run tangentially, by the
factor $\lambda_x$. Numerically the correction is small: the side distribution of the local
cell changes by less than about 0.01 from the centre out to $r=0.99$ (output of
`local_cell.py`), which is why the Crofton heuristic gives nearly the right numbers.

## Check it

    python simulate_chords.py 4000 400000   # real chords, about a minute on 8 cores
    python local_cell.py --area --samples 20000 --directions 1024   # the limiting model

`simulate_chords.py` (by Claude) draws real chords, picks uniform random points, and counts
the sides of the cell around each. Cells touching the circle are counted separately; they hold
0.08% of the area at $N=4000$. `local_cell.py` (by Codex) samples the limiting cell directly.
Both use only the Python standard library.

## What is open

- A proof that $\alpha_5>\alpha_k$ for $k=3,4,6,7$ (all $k\ge 8$ are ruled out above). This needs rigorous bounds on the
  integrals $p_k(r)$, which we have not done.
- The convergence argument above is a standard local-limit argument written as a sketch, not a
  line-by-line proof.
- Closed forms for the $\alpha_k$.

Produced with AI assistants: Codex (OpenAI) derived the formula, the seven-side bound and the local simulation;
Claude (Anthropic) checked the derivation and tested it against a direct simulation of chords.

## Related work on Left to Solve (added 6 December 2026)

Notes on the [problem page](https://lefttosolve.com/p/mo-481060) by davidNbreslauer (1 December 2026) and brownjasonlee (2 December 2026) describe the limit as a radial mixture of Poisson zero-cell laws, with numerics favouring the pentagon, before or around the time of this note. The bound proved here (at most 7 sides) is not in those notes.
