# A Legendre-symbol determinant of Sun is minus an odd square

> **Priority.** The full statement, including that the square is odd, was proved before us:
> a Lean 4 proof by the GitHub user romechenko was merged into the Left to Solve project on
> 28 November 2026 ([file](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-310301.lean)). We learned of it on 6 December 2026, after publishing this note on 5 December; our first version did not mention it.
> What follows is an independent short written proof; it is not the first proof.

An answer to [MathOverflow question 310301](https://mathoverflow.net/questions/310301)
(Zhi-Wei Sun, 2018, score 14, no answers).

**Setup.** Let $p\equiv1\pmod4$ be prime, $n=(p-1)/2$, and let $A_p=[a_{ij}]_{1\le i,j\le n}$
with

$$a_{1j}=\left(\frac jp\right),\qquad a_{ij}=\left(\frac{i^2+j^2}p\right)\quad(i>1).$$

**Question.** Is $-\det A_p$ always an odd square?

**Answer: yes.**

**What was known.** That $-\det A_p$ is a square was proved by Hai-Liang Wu, *Determinants
concerning Legendre symbols*, C. R. Math. 359 (2021),
[arXiv:2012.00502](https://arxiv.org/abs/2012.00502), Corollary 1.1. The MathOverflow page
does not record this. We did not find the word "odd" addressed there or elsewhere, so this
note adds the parity (three lines) and, for completeness, a short self-contained proof of
the square part by a different route.

## The determinant is odd

Reduce $A_p$ mod 2.

- Row 1 is all ones, since $\left(\frac jp\right)=\pm1$ for $1\le j\le n$.
- For $i>1$, the entry $a_{ij}$ is $0$ exactly when $j^2\equiv-i^2\pmod p$, and $\pm1$
  otherwise. As $-1$ is a square mod $p$, there is exactly one such $j$ in $\{1,\dots,n\}$;
  call it $\sigma(i)$. The map $\sigma$ is a bijection of $\{1,\dots,n\}$. So row $i$ is the
  all-ones row minus the unit vector $e_{\sigma(i)}$.
- Add row 1 to every other row. Rows $i\ge2$ become $e_{\sigma(i)}$. Subtracting them from
  row 1 leaves $e_{\sigma(1)}$ there. The result is a permutation matrix, so
  $\det A_p\equiv1\pmod2$. $\blacksquare$

## The determinant is minus a square

Let $\chi$ be the Legendre symbol and $H$ the group of nonzero squares mod $p$, cyclic of
order $n$; note $n$ is even and $\chi(-1)=1$. Put $f(t)=\chi(1+t)$.

**Step 1 (a group matrix).** Let $M=[\chi(i^2+j^2)]_{1\le i,j\le n}$. Index rows and columns
by $a=i^2$, $b=j^2\in H$. Since $\chi(a)=1$, the entry is $\chi(a+b)=f(b/a)$. For a
character $\psi$ of $H$,

$$\sum_{b}f(b/a)\,\psi(b)=\lambda_\psi\,\psi(a),\qquad\lambda_\psi=\sum_{t\in H}f(t)\psi(t),$$

so $\det M=\prod_\psi\lambda_\psi$.

**Step 2 (the first row).** The first row of $A_p$ is $\rho(b)$, where $\rho(j^2)=\chi(j)$
is the character of order 2 of $H$ (well defined because $\chi(-j)=\chi(j)$). Substituting
$a=b/t$ gives $\sum_a\rho(a)f(b/a)=\lambda_\rho\,\rho(b)$. So replacing row 1 of $M$ by the
combination $\sum_a\rho(a)\cdot(\text{row }a)$, in which row 1 has coefficient $\rho(1)=1$,
does not change the determinant and produces $\lambda_\rho$ times the first row of $A_p$:

$$\det M=\lambda_\rho\,\det A_p.$$

Now $\lambda_\rho=\sum_{x=1}^{n}\chi(x)\chi(1+x^2)$ has exactly one zero term and $n-1$ terms
$\pm1$, with $n-1$ odd, so $\lambda_\rho\ne0$. Hence

$$\det A_p=\prod_{\psi\ne\rho}\lambda_\psi.$$

**Step 3 (the trivial character).**
$\lambda_1=\tfrac12\sum_{x\ne0}\chi(1+x^2)=\tfrac12(-1-1)=-1$, using
$\sum_{x}\chi(x^2+1)=-1$.

**Step 4 (pairing).** For $t\in H$ we have $f(1/t)=\chi(t+1)\chi(t)=f(t)$. So
$\lambda_{\bar\psi}=\lambda_\psi$, and since also
$\overline{\lambda_\psi}=\lambda_{\bar\psi}$, every $\lambda_\psi$ is real. The $n-2$
characters other than $1$ and $\rho$ form $(n-2)/2$ pairs $\{\psi,\bar\psi\}$. Let $P$ be
the product of $\lambda_\psi$ over one character from each pair. Then

$$\det A_p=\lambda_1P^2=-P^2.$$

**Step 5 (integrality).** $P$ is an algebraic integer in $\mathbb Q(\zeta_n)$. A Galois
automorphism sends $\lambda_\psi$ to $\lambda_{\psi'}$ for another character $\psi'$, permuting
the pairs, so it fixes $P$. Hence $P\in\mathbb Z$, and $-\det A_p=P^2$. By the first part,
$P$ is odd. $\blacksquare$

## Check

`check.py` computes $\det A_p$ exactly for all $p\equiv1\pmod4$ below 120 and confirms that
$-\det A_p$ is an odd square, reproducing Sun's values
$a_5,\dots,a_{73}=1,3,21,83,9095,98835,4689023,700882875,267187918095$, and that
$\det M=\lambda_\rho\det A_p$.

    python3 check.py        # needs sympy
