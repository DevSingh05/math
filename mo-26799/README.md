# Polynomials whose roots, and whose derivatives' roots, are in convex position

A partial answer (degrees 3 and 4) to
[MathOverflow question 26799](https://mathoverflow.net/questions/26799) (Roland Bacher, 2010,
score 21, no answers).

Let $\mathcal P_n$ be the set of monic polynomials $P$ of degree $n$ such that for every
$k=0,\dots,n-2$ the $n-k$ roots of the $k$-th derivative $P^{(k)}$ are the vertices of a
strictly convex polygon. Bacher asks for the topology of $\mathcal P_n$. He shows that over
the reals it has at least $2^{n-1}$ connected components and asks whether there are more.
Over the complex numbers he asks whether it is connected, and suggests fundamental group
$\mathbb Z^{n-1}$.

**Results.**

- **Real quartics.** $\mathcal P_4(\mathbb R)$ has exactly $8=2^{3}$ connected components,
  so there are no extra ones. Each is homeomorphic to $\mathbb R^4$. After shifting $x$ so
  that $P=x^4+px^2+qx+r$, the component is determined by the signs of $p$, $q$, $r$.
- **Complex cubics.** $\mathcal P_3(\mathbb C)$ is homeomorphic to
  $\mathbb C\times(\mathbb C^*)^2$. It is connected, with fundamental group $\mathbb Z^2$,
  as Bacher suggested.

Degrees 5 and up are open.

## Real quartics

Shifting $x$ by the mean of the roots does not change the condition, and it splits off a
factor $\mathbb R$. So take $P(x)=x^4+px^2+qx+r$.

**The derivatives.** $P''=12x^2+2p$ has two distinct roots exactly when $p\ne 0$. The cubic
$P'=4x^3+2px+q$ must have non-collinear roots, so it has one real root and a complex pair;
that is $8p^3+27q^2>0$. The three roots sum to zero, so they are collinear exactly when the
real root is $0$, that is $q=0$. So the conditions on the derivatives are

$$p\ne0,\qquad q\ne0,\qquad 8p^3+27q^2>0 .$$

Under these, $P$ has a single real critical point, a strict global minimum. By the symmetry
$x\mapsto -x$ assume $q>0$. Put $Q(x)=x^4+px^2+qx$ and $r_+=-\min Q>0$.

**No real roots ($r>r_+$).** The roots are two conjugate pairs. Their real parts are opposite
(the sum is zero) and not equal, since equal real parts would put all four roots on the
imaginary axis and force $q=0$. Two conjugate pairs on two different vertical lines form a
strictly convex quadrilateral. So every $r>r_+$ is allowed. At $r=r_+$ there is a double root.

**Two real roots ($r<r_+$).** Let the real roots be $x_-<x_+$ and the complex pair
$u\pm iv$. The four points are in strictly convex position exactly when $x_-<u<x_+$. The
mean of the four roots is $0$ and lies strictly inside the quadrilateral, so the real roots
must have opposite signs, which rules out $0\le r<r_+$. For $r<0$ write the real roots as
$-a$ and $b$ with $a,b>0$. From $P(-b)=-2qb<0$ we get $a>b$, and $u=(a-b)/2$, so the
condition is $a<3b$, that is $P(-3b)>0$. Using $r=-Q(b)$,

$$P(-3b)=4b\,(20b^3+2pb-q).$$

The cubic $20b^3+2pb-q$ has exactly one positive root $b_c$, and $Q$ is increasing on
$[0,\infty)$. So the allowed negative values are exactly $r<r_-:=-Q(b_c)<0$.

**Summary.** With $q$ replaced by $|q|$ in the definitions of $r_\pm$, the centred quartic is
in $\mathcal P_4$ exactly when

$$p\ne 0,\quad q\ne 0,\quad 8p^3+27q^2>0,\quad\text{and}\quad r>r_+(p,|q|)\ \text{ or }\ r<r_-(p,|q|).$$

**Topology.** For each choice of signs of $p$ and $q$ the set of allowed $(p,q)$ is
homeomorphic to $\mathbb R^2$ (a quadrant when $p>0$; the region $|q|>\sqrt{8/27}\,(-p)^{3/2}$
when $p<0$). The thresholds $r_\pm$ depend continuously on $(p,q)$, and above each $(p,q)$
there are exactly two open half-lines, one with $r>0$ and one with $r<0$. That gives eight
pieces, each $\mathbb R^3$, times the shift factor $\mathbb R$. They are different components
because $pqr$ is never zero on the set.

## Complex cubics

Shift to $z^3+pz+q$. $P'$ has distinct roots exactly when $p\ne0$. Choose $a$ with
$p=-3a^2$ and put $w=q/a^3$; with $z=a\xi$ the roots solve $\xi^3-3\xi+w=0$. If the three
roots are collinear, their line passes through $0$ (the mean), and the identity
$\sum_{i<j}\xi_i\xi_j=-3$ forces the line to be the real axis. So the roots fail to form a
triangle exactly when $w$ is real with $-2\le w\le 2$ (the critical values of $\xi^3-3\xi$
are $\pm2$).

Write $w=v+1/v$ with $|v|>1$; this maps the outside of the unit disk bijectively onto the
complement of $[-2,2]$. Replacing $a$ by $-a$ replaces $v$ by $-v$, so the centred cubics in
$\mathcal P_3$ are parametrised bijectively by $(s,u)=(a^2,\,v/a)$ with $s\ne0$ and
$|u|>|s|^{-1/2}$. That is $\mathbb C^*$ times the outside of a disk, which is
$(\mathbb C^*)^2$. With the shift, $\mathcal P_3(\mathbb C)\cong\mathbb C\times(\mathbb C^*)^2$.

## Check it

    pip install numpy
    python check.py        # about a minute

`check.py` (by Claude) draws 200,000 random centred real quartics, tests the definition
directly from numerically computed roots, and compares with the summary criterion above:
no mismatches, and exactly 8 sign patterns of $(p,q,r)$ occur. It also checks the forbidden
set $[-2,2]$ for the cubic on 100,000 random $w$ and 2,001 points of the segment.

## Prior work and status

- The lower bound $2^{n-1}$, the question about extra components and the guess
  $\mathbb Z^{n-1}$ are Bacher's. A comment in the thread mentions ideas for a retraction but
  gives no proof. The thread has no answers.
- We found no earlier classification for degree 4 (thread, web search, sources Codex
  inspected). The arguments are elementary, and the search was not exhaustive.
- Checked as a written proof by a second reader, with the numerical test above. Not
  formalised in Lean.

Produced with AI assistants: Codex (OpenAI) found and wrote the proofs; Claude (Anthropic)
refereed them and wrote the numerical test.

## Related work on Left to Solve (added 6 December 2026)

Notes on the [problem page](https://lefttosolve.com/p/mo-26799) by kenja-b (29 November 2026) and perturbedmuffin (1 December 2026) sketch that the complex cubic case is connected, before this note. The topological description and the count for real quartics given here are not in those notes.
