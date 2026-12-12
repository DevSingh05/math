# Kotěšovec's asymptotic for OEIS A330445 (an independent proof; not the first)

> **Priority.** This conjecture was proved before us. On 4 December 2026 the GitHub user
> xor2k submitted a complete Lean 4 proof to the Left to Solve project
> ([pull request](https://github.com/lefttosolve2/open-math-agents/pull/192138), file
> `proofs/oeis-a330445.lean`, about 2500 lines), by the same idea: the signed divisor counts
> have mean log 2, and Abel summation transfers this through log-concave weights. We learned
> of it on 6 December 2026, after publishing this note on 5 December; our first version
> wrongly said no proof existed. What this note may add is the explicit error term
> $O(n^{-1/6}\log n)$ and a short written account. A sharper follow-up, the exact second
> term, the sharp error order $n^{-1/4}$ and its sign bias, is in [Oscillation.md](Oscillation.md).

A proof of the conjecture in [OEIS A330445](https://oeis.org/A330445) (Václav Kotěšovec, 2019),
which is also the [Left to Solve](https://lefttosolve.com/p/oeis-a330445) problem
`oeis-a330445`.

**Setup.** Define $a_n$ by the exponential generating function

$$\sum_{n\ge0}a_n\frac{x^n}{n!}=\sum_{k\ge1}\frac1k\log\bigl(1+(e^x-1)^k\bigr),$$

so $a_0,a_1,\dots=0,1,1,5,19,89,691,\dots$

**Conjecture (Kotěšovec).** $a_n\sim (n-1)!/(\log 2)^{n-1}$.

**Answer: true.**

> **Theorem.** With $R=\log2$,
>
> $$a_n=\frac{(n-1)!}{R^{\,n-1}}\Bigl(1+O\bigl(n^{-1/6}\log n\bigr)\Bigr).$$

The convergence really is slow, which is why the entry's 400 terms could only suggest it:

| $n$ | 10 | 25 | 50 | 100 | 200 | 300 | 400 |
|---|---|---|---|---|---|---|---|
| $a_nR^{n-1}/(n-1)!-1$ | $-0.163$ | $-0.062$ | $+0.063$ | $-0.056$ | $-0.056$ | $-0.061$ | $-0.041$ |

## Idea

Expanding the logarithm turns $a_n$ into a weighted sum of the numbers

$$b_j=\#\{\text{odd divisors of }j\}-\#\{\text{even divisors of }j\}.$$

These jump around, but their average is exactly $\log2$. The weights are spread smoothly over
about $\sqrt n$ values of $j$, so $a_n$ sees only the average. One factor $\log 2$ in the
answer comes from this average; the rest come from the pole of the weights' generating
function at $x=\log 2$.

## Proof

**Step 1 (the divisor form).** Put $u=e^x-1$. Then

$$\sum_{k\ge1}\frac1k\log(1+u^k)=\sum_{k,m\ge1}\frac{(-1)^{m+1}}{km}u^{km}
=\sum_{j\ge1}\frac{b_j}{j}u^j,\qquad b_j=\sum_{m\mid j}(-1)^{m+1}.$$

Since $u^j=j!\sum_n{n\brace j}x^n/n!$ with Stirling numbers of the second kind,

$$a_n=\sum_{j=1}^n b_j\,w_{n,j},\qquad w_{n,j}=(j-1)!\,{n\brace j}.$$

**Step 2 (the average of $b_j$).** Let $\tau$ be the divisor function and
$D(t)=\sum_{j\le t}\tau(j)$. Even divisors of $j$ correspond to divisors of $j/2$, so
$b_j=\tau(j)-2\tau(j/2)$, the last term only for even $j$. Voronoï's estimate
$D(t)=t\log t+(2\gamma-1)t+O(t^{1/3}\log t)$ gives

$$\sum_{j\le t}b_j=D(t)-2D(t/2)=t\log2+O\bigl(t^{1/3}\log(2t)\bigr).$$

**Step 3 (the weights are a sum of independent coin flips).** Let
$P_n(y)=\sum_jw_{n,j}y^j$. The Stirling recurrence gives $P_1=y$ and

$$P_{n+1}(y)=y(1+y)P_n'(y).$$

By induction and Rolle's theorem, all $n$ zeros of $P_n$ are real and lie in $[-1,0]$. A
factor $(y+v)/(1+v)$ with $v\ge0$ is the generating function of a coin with success
probability $1/(1+v)$. So $w_{n,j}/P_n(1)$ is the distribution of a sum $J_n$ of independent
coin flips. In particular the row $w_{n,1},\dots,w_{n,n}$ is unimodal.

**Step 4 (size and spread of the weights).** Summing over $n$,

$$\sum_{n\ge1}\frac{P_n(y)}{(n-1)!}x^{n-1}=\frac{ye^x}{1-y(e^x-1)}.$$

For $y$ near $1$ the only pole in $|x|\le2$ is at $\rho(y)=\log(1+1/y)$, with residue $-1$.
Cauchy's estimate on $|x|=2$ gives, uniformly for $y$ near $1$,

$$\frac{P_n(y)}{(n-1)!}=\rho(y)^{-n}+O(2^{-n}).$$

At $y=1$ this is $P_n(1)=(n-1)!\,R^{-n}\bigl(1+O(\eta^n)\bigr)$ with $\eta=R/2<1$. Taking
$y=e^t$ and two derivatives in $t$ at $0$ (using $\rho=R$, $\rho'=-\tfrac12$,
$\rho''=\tfrac14$ there) gives

$$\operatorname{Var}(J_n)=\frac{1-R}{4R^2}\,n+O(\eta^n).$$

For a sum of independent coin flips with variance $V$, the characteristic function satisfies
$|\mathbb E\,e^{itJ}|\le\exp(-2V\sin^2(t/2))$, and Fourier inversion bounds every point
probability by $O(V^{-1/2})$. Hence

$$\max_jw_{n,j}\ll P_n(1)\,n^{-1/2}.$$

**Step 5 (summation by parts).** Let $B_j=\sum_{i\le j}(b_i-R)$, so $|B_j|\ll
n^{1/3}\log(2n)$ for $j\le n$ by Step 2, and set $w_{n,n+1}=0$. Then

$$a_n-R\,P_n(1)=\sum_{j=1}^nB_j\,(w_{n,j}-w_{n,j+1}).$$

A unimodal nonnegative row has total variation at most twice its maximum, so

$$|a_n-R\,P_n(1)|\ll n^{1/3}\log(2n)\cdot P_n(1)\,n^{-1/2}=P_n(1)\,n^{-1/6}\log(2n).$$

With $R\,P_n(1)=(n-1)!\,R^{-(n-1)}(1+O(\eta^n))$ this is the theorem. $\blacksquare$

## Remarks

- An error term $O(t^{\theta})$ in the divisor problem gives a relative error
  $O(n^{\theta-1/2+\varepsilon})$. So the argument needs $\theta<\tfrac12$: the elementary
  hyperbola-method bound $\theta=\tfrac12$ would give only
  $a_n=O\bigl((n-1)!/R^{n-1}\bigr)$.
- The exponent $-1/6$ is not claimed to be sharp. The table suggests a true size nearer
  $n^{-1/4}$, which is what the conjectured divisor exponent $\tfrac14$ would give.

## What was checked, and how

- **Proof.** Written proof above; found by Codex, refereed by Claude. Not formalized.
- **Step 1 in Lean.** `DivisorTransform.lean` proves the identity $a_n=\sum_jb_jw_{n,j}$
  starting from the Left to Solve statement of the problem. It imports that statement
  (`OMAStatements.S_oeis_a330445`) and so builds inside the
  [Left to Solve repository](https://github.com/lefttosolve2/open-math-agents).
- **Exact check.** `check.py` expands the defining series with rational arithmetic and
  compares with Step 1 for $n\le36$, and with the OEIS data.
- **Numerics.** The table uses the entry's b-file to $n=400$.

      python3 check.py

## Prior work

**First proof: xor2k, 4 December 2026** (Lean, link at the top). The proof here was found
independently by Codex on 5 December 2026 and refereed by Claude. The OEIS entry lists the
asymptotic as a conjecture. Our prior-work search covered OEIS, the web and the merged files
of the Left to Solve repository, but missed the open pull request that contained the
earlier proof.
