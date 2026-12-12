# The oscillatory second term of A330445

**Status: new result, written proof.** The leading asymptotic was first proved by xor2k (Left to Solve PR 192138). New here: the oscillating second term, the sharp order $n^{-1/4}$ of the relative error, a smooth limiting distribution, and the sign bias (the approximation underestimates the coefficient for a limiting fraction strictly between 0.50020 and 0.50024 of all n). `check_bias.py` certifies the numerical bounds in exact rational arithmetic; `oscillation.py` compares the formula with exact coefficients up to n = 1000 (the gap shrinks from 0.07 at n = 64 to under 0.013 from n = 500). Found with AI assistance (Codex, then checked by Claude). No independent priority confirmation yet.

Kotešovec's leading equivalence for the coefficients of $\sum_{k\ge1}\log(1+(e^z-1)^k)/k$ was proved earlier by xor2k. Here we study the signed error, give a convergent series for its first oscillation, and identify its limiting distribution. [OEIS entry](https://oeis.org/A330445) · [Earlier submission](https://github.com/lefttosolve2/open-math-agents/pull/192138) · [First-order derivation and notation](STATUS.md)

Write $a_n$ for the exponential generating function coefficients. Put
$$
 R=\log 2,\quad x=\frac{n}{2R},\quad \lambda=\frac{1-R}{2R},\qquad
 E_n=\frac{R^{n-1}a_n}{(n-1)!}-1.
$$
Let $m_o$ be the odd part of $m$ and $\tau$ the divisor-count function. Define
$$
 A_m=\tau(m_o)m^{-1/4}\exp(-\pi^2\lambda m),\qquad C=2^{3/4}/R.
$$

**Theorem.** For each $\epsilon>0$,
$$
 E_n=-C x^{-1/4}\sum_{m\ge1} A_m
 \cos\left(2\pi\sqrt{mn/R}+\pi/4\right)
 +O_\epsilon(n^{-1/2+\epsilon}).                                      \tag{1}
$$
In particular the relative error is $O(n^{-1/4})$, and positive and negative excursions of that order each occur with positive natural density for suitable fixed thresholds. The scaled errors $x^{1/4}E_n$ have a compactly supported smooth limiting density with mean zero and variance $C^2\sum_{m\ge1}A_m^2/2$.

## Replacing Stirling weights by a Gaussian

Recall $a_n=P_n(1)\,\mathbb E b_{J_n}$, where $b_j=\tau(j)-2\mathbf1_{2\mid j}\tau(j/2)$ and $\Pr(J_n=j)=(j-1)!{n\brace j}/P_n(1)$. The [first-order note](STATUS.md) proves that $J_n$ is a sum of $n$ independent Bernoulli variables, allowing deterministic summands. It also proves, by the pole estimate there, that $P_n(1)=(n-1)!R^{-n}(1+O(\eta^n))$ and
$$
 \mathbb E J_n=x+O(\eta^n),\qquad \operatorname{Var}J_n=\lambda x+O(\eta^n),
$$
with $0<\eta<1$.

Let $\phi(u)=(2\pi\lambda)^{-1/2}e^{-u^2/(2\lambda)}$ and $g(t)=x^{-1/2}\phi((t-x)/\sqrt x)$. Uniformly in integer $j$,
$$
 \Pr(J_n=j)=g(j)+O(n^{-1}).
$$
Indeed, for small $|v|$, expanding the logarithms of the Bernoulli characteristic functions gives $i v\mathbb E J_n-v^2\operatorname{Var}(J_n)/2+O(n|v|^3)$. This is uniform since each factor is uniformly bounded away from zero there and the first three derivatives are bounded. On $|v|\le n^{-2/5}$ the integrated error after exponentiation is $O(\int_{\mathbb R} n|v|^3e^{-c n v^2}dv)=O(1/n)$, with an exponentially small additional error from the mean and variance. On the rest of $[-\pi,\pi]$ the modulus bound $\exp(-2\operatorname{Var}(J_n)\sin^2(v/2))$ makes the contribution exponentially small in $n^{1/5}$. Gaussian Fourier inversion gives the claim.

Take a smooth cutoff $\chi$ supported inside $(1/2,3/2)$, equal to one near 1, and put $f(t)=g(t)\chi(t/x)$. Restricting first to $|j-x|\le\sqrt n\log n$ costs less than any inverse power of $n$ by the exponential concentration bound for bounded independent summands and the Gaussian tail. Using $|b_j|\le\tau(j)\ll_\epsilon j^\epsilon$ and absorbing a logarithm into $n^\epsilon$, we obtain
$$
 E_n=R^{-1}\left(\sum_{j\ge1} b_j f(j)-R\right)+O_\epsilon(n^{-1/2+\epsilon}).\tag{2}
$$

## Smoothing the truncated Voronoï formula

Write $D(t)=\sum_{j\le t}\tau(j)$ and $\Delta(t)=D(t)-t(\log t+2\gamma-1)$. Then
$$
 \sum_{j\le t} b_j=Rt+\Delta(t)-2\Delta(t/2).
$$
By Stieltjes integration by parts, the parenthesis in (2) is
$$
 I_1-2I_2+O(e^{-cx}),\qquad
 I_b=-\int_0^\infty f'(t)\Delta(t/b)\,dt \quad (b=1,2).
$$
The classical truncated Voronoï formula, with $M=\lfloor x/8\rfloor$, gives throughout the support
$$
 \Delta(t/b)=\frac{(t/b)^{1/4}}{\pi\sqrt2}
 \sum_{j\le M}\frac{\tau(j)}{j^{3/4}}
 \cos(4\pi\sqrt{jt/b}-\pi/4)+O_\epsilon(x^\epsilon).
$$
A half-weight convention at integers has no effect on the integral. The integrated error is $O_\epsilon(x^{-1/2+\epsilon})$ since $\|f'\|_1\ll x^{-1/2}$. [Ivić and Zhai, Lemma 4, equation (3.7)](https://arxiv.org/pdf/1502.00406#page=8)

Set $u=(t-x)/\sqrt x$ and $\Phi_x(u)=\phi(u)\chi(1+u/\sqrt x)$. After taking out $b^{-1/4}x^{-1/4}/(\pi\sqrt2)$, the integral multiplying $\tau(j)j^{-3/4}$ is
$$
 -\int \Phi_x'(u)(1+u/\sqrt x)^{1/4}
 \cos\big(4\pi\sqrt{jx/b}\sqrt{1+u/\sqrt x}-\pi/4\big)\,du.               \tag{3}
$$
All integrals are over the support, with smooth zero extension. For $j\le x^{1/4}$ replace the amplitude by $-\phi'(u)$ and the phase by
$$
 \alpha+\beta u,\quad \alpha=4\pi\sqrt{jx/b}-\pi/4,\quad
 \beta=2\pi\sqrt{j/b}.
$$
The integrated cost is $O((1+\sqrt j)/\sqrt x)$, by Taylor's theorem with phase error $O(\sqrt{j/x}\,u^2)$ and finite Gaussian moments. The Gaussian integral is $-\beta\sin(\alpha)e^{-\lambda\beta^2/2}$. In particular the phase of the resulting cosine is $4\pi\sqrt{jx/b}+\pi/4$.

For $j>x^{1/4}$, (3) is $O(j^{-3/2})$ by three integrations by parts. Indeed the inverse phase derivative is $(1+u/\sqrt x)^{1/2}/\beta$, with derivatives through order three bounded by $O(j^{-1/2})$ on the support. The amplitude and its derivatives through order three have uniformly bounded integrals of their absolute values. With $Y=x^{1/4}$, the two summed error bounds including the prefactor are
$$
 O_\epsilon(x^{-3/4}Y^{3/4+\epsilon}
             +x^{-1/4}Y^{-5/4+\epsilon}).
$$
Both are absorbed by $O_\epsilon(x^{-1/2+\epsilon})$. The Gaussian main terms extend to infinity with exponentially small cost. We conclude
$$
 I_b=\sqrt2\, b^{-3/4} x^{-1/4}
 \sum_{j\ge1}\tau(j)j^{-1/4} e^{-2\pi^2\lambda j/b}
 \cos(4\pi\sqrt{jx/b}+\pi/4)+O_\epsilon(x^{-1/2+\epsilon}).
$$
In $I_1-2I_2$ index the first sum by $m=2j$ and the second by $m=j$. The arithmetic factor after removing $-2^{3/4}$ is $\tau(m)-\mathbf1_{2\mid m}\tau(m/2)=\tau(m_o)$. Equation (2) gives (1).

## Distribution and optimality

For each squarefree $q\ge1$, let $U_q$ be independent uniforms on $[0,1]$. The limiting random variable is
$$
 Z=-C\sum_{q\ \mathrm{squarefree}}\sum_{k\ge1}
       A_{qk^2}\cos(2\pi k U_q+\pi/4).                                    \tag{4}
$$
For any finite choice of distinct squarefree $q$, the vectors $(\sqrt{qn/R}\bmod1)_q$ are equidistributed. Indeed distinct squarefree radicals, including 1, are linearly independent over the rationals. Each nontrivial Weyl sum thus has phase $2\pi c\sqrt n$ for some $c\ne0$. Comparison with its integral gives $O_c(\sqrt N)$ through $N$, since the integral of the absolute derivative is $O_c(\sqrt N)$ and the integral of the exponential has the same bound by substituting $v=\sqrt t$. Absolute uniform convergence then gives (4) by truncation. [Independence of radicals, Carr and O’Sullivan](https://fsw01.bcc.cuny.edu/cormac.osullivan/Research/LinearIndependence5.pdf)

The mean and variance follow by Fourier orthogonality. The support is compact by absolute convergence. To see smoothness, consider the $q$th cosine series in (4) divided by its first amplitude. As $q$ tends to infinity it converges in $C^2$ to a single cosine, since $\tau(m_o)\le m$ and the exponential factor dominates the higher harmonics. Thus for each sufficiently large fixed squarefree $q$ the normalized series has precisely two nondegenerate critical points on the circle. Its characteristic function is $O_q((1+|t|)^{-1/2})$: remove intervals of radius $|t|^{-1/2}$ around these points and integrate by parts on the remainder, using that the derivative grows at least linearly with distance from the critical set. Rescaling by the fixed nonzero amplitude only changes the constant. Taking arbitrarily many independent factors makes the characteristic function of $Z$ decay faster than every inverse power. Fourier inversion yields a smooth density.

Since $Z$ has zero mean and positive variance, there is some $\delta>0$ for which each of $Z>\delta$ and $Z<-\delta$ has positive probability. The two events are continuity sets, proving the positive-density excursions and sharpness of the exponent $1/4$.

## Which side wins more often?

**Corollary.** The natural density of indices $n$ for which $a_n>(n-1)!/R^{n-1}$ lies strictly between $0.50020$ and $0.50024$. Thus the leading approximation slightly underestimates the sequence more often than it overestimates it.

By the continuous limiting law, the required density is $\Pr(Z>0)$. Divide (4) by $-C A_1$, so we want the probability of a **negative** value. Put $b=\pi^2\lambda$ and $\alpha=A_4/A_1=e^{-3b}/\sqrt2$. Let $\theta=2\pi U_1+\pi/4$ and $c=\cos\theta$. The divided variable is
$$
 c+Y+\alpha h_\pm(c)+T,\qquad
 h_\pm(c)=\cos(2\theta-\pi/4)
       =\frac{2c^2-1\pm 2c\sqrt{1-c^2}}{\sqrt2}.
$$
The sign is that of $\sin\theta$. The term $Y$ contains the squarefree indices $m>1$, each a single cosine on its own uniform angle. It is independent of $\theta$ and symmetric about zero. The remaining nonsquarefree indices $m\ge8$ make up $T$, which may depend on all other terms.

We use $e^{-b}<1/8$ and $0.001<\alpha<0.00102$. From $\tau(m_o)\le m$ and the exact divisor counts at 2 and 3,
$$
 |Y|\le 1/8+2/64+\sum_{m\ge4}m\,8^{1-m}<1/6,\qquad
 |T|/\alpha\le \tfrac32\sum_{m\ge8}m\,8^{4-m}<1/250.
$$
The [rational verifier](check_bias.py) establishes all numerical bounds here using series bounds for $\pi,\log2$ and the exponential.

Condition on $Y$ and on the sign of $\sin\theta$. Then $c$ has density $1/(\pi\sqrt{1-c^2})$ for $-1<c<1$. Write $c_0=-Y$. Outside $|c-c_0|\le2\alpha$ the sign agrees with that of $c-c_0$. Inside this interval $|c|<0.17$, and $|h_\pm'(c)|<3$ by differentiation. Therefore
$$
 |\alpha h_\pm(c)+T-\alpha h_\pm(c_0)|\le
 \alpha(6\alpha+1/250)<0.011\alpha .
$$
Put $d_\pm=-h_\pm(c_0)$. Both exceed $1/4$ because $|c_0|<1/6$. The negative event consequently contains $c<c_0+\alpha(d_\pm-0.011)$ and is contained in $c<c_0+\alpha(d_\pm+0.011)$. This sandwich uses only the uniform bound on $T$.

The base probability $\Pr(c<c_0)$ averages to $1/2$ by symmetry and continuity. Each added interval has density between $1/\pi$ and $1.02/\pi$. Averaging the two signs gives $(d_++d_-)/2=(1-2c_0^2)/\sqrt2$. Hence
$$
 \frac{\alpha}{\pi}\left(\frac{17}{18\sqrt2}-0.011\right)
 \le \Pr(Z>0)-\tfrac12
 \le \frac{1.02\alpha}{\pi}\left(\frac1{\sqrt2}+0.011\right).
$$
The rational bounds above imply the claimed strict inequalities. The direction of the bias comes from the $m=4$ harmonic sharing its phase variable with the dominant $m=1$ term.

## Checks and attribution

Run `python3 oscillation.py` for numerical diagnostics. It computes the signed Stirling sums exactly as integers, then compares the scaled relative errors with the first 24 terms of (1) numerically. These comparisons are illustrative and supply no hypotheses to the proof. The [earlier Lean file](DivisorTransform.lean) verifies the arithmetic regrouping. The oscillatory expansion and limiting law are written mathematics. I found no earlier statement of this second term or limiting law in the sources inspected. Independent review and priority confirmation are pending.
