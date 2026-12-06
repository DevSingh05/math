# A noncommutative C*-algebra in which every element has path connected spectrum

A partial answer to [MathOverflow question 195900](https://mathoverflow.net/questions/195900)
(Ali Taghavi, 2015, score 30, no answers).

**Setup.** Call a unital C*-algebra *path connected* if the spectrum of every element is a
path connected subset of $\mathbb C$. For a path connected compact space $X$, the
commutative algebra $C(X)$ is path connected, since the spectrum of $f$ is its range.

**Questions.**

1. Is there a noncommutative path connected C*-algebra?
2. Is there a simple one? Is $C^*_{\mathrm{red}}(F_2)$ one?
3. Is the spatial tensor product of two path connected algebras path connected?

**Answer to 1: yes.** Questions 2 and 3 are not settled here.

> **Theorem.** Let $A=\{f\in C([0,1],M_2(\mathbb C)):f(0)\text{ is a scalar matrix}\}$. Then
> $A$ is a noncommutative unital C*-algebra, and the spectrum of every element of $A$ is
> path connected.

## Proof

$A$ is a closed unital $*$-subalgebra of $C([0,1],M_2)$, and it is noncommutative because
the fibres at $t>0$ are all of $M_2$.

**Step 1 (the spectrum).** For $f\in A$ and $\lambda\in\mathbb C$, the element $f-\lambda$
is invertible in $A$ exactly when $f(t)-\lambda$ is invertible for every $t$: the pointwise
inverse is then continuous, and scalar at $0$. So

$$\sigma(f)=\bigcup_{t\in[0,1]}\sigma\bigl(f(t)\bigr).$$

**Step 2 (a continuous square root).** Every continuous $D:[0,1]\to\mathbb C$ has a
continuous square root $s$. Put $s=0$ on the closed set $Z=D^{-1}(0)$. The complement of
$Z$ is a countable disjoint union of relatively open intervals; on each of them $D$ maps
into $\mathbb C\setminus\{0\}$ and lifts through the covering $z\mapsto z^2$. The resulting
$s$ is continuous on the complement of $Z$, and continuous at points of $Z$ because
$|s|=|D|^{1/2}\to0$ there.

**Step 3 (two paths).** Let $T(t)=\operatorname{tr}f(t)$ and
$D(t)=T(t)^2-4\det f(t)$, with $s$ a continuous square root of $D$. Then
$\lambda_\pm=(T\pm s)/2$ are continuous, and $\sigma(f(t))=\{\lambda_+(t),\lambda_-(t)\}$.
So

$$\sigma(f)=\lambda_+([0,1])\cup\lambda_-([0,1]).$$

Since $f(0)$ is scalar, $D(0)=0$ and $\lambda_+(0)=\lambda_-(0)$. A union of two paths with a
common point is path connected. $\blacksquare$

## A generalisation

Let $X$ be a path connected compact Hausdorff space, $x_0\in X$ and $n\ge1$. Then
$\{f\in C(X,M_n):f(x_0)\text{ scalar}\}$ is path connected. Given $\lambda\in\sigma(f(x))$,
pull $f$ back along a path from $x$ to $x_0$. The eigenvalues of a continuous one-parameter
family of $n\times n$ matrices can be listed as $n$ continuous functions of the parameter
(Kato, *Perturbation Theory for Linear Operators*, Theorem II.5.2), which gives a path
inside $\sigma(f)$ from $\lambda$ to the single eigenvalue at $x_0$.

In particular, for the algebra $A$ of the theorem, $A\otimes A$ sits inside
$C([0,1]^2,M_4)$ with scalar fibre at $(0,0)$; spectra do not change on passing to a unital
C*-subalgebra, so the same path argument shows $A\otimes A$ is path connected. This is one
instance where question 3 has a positive answer, not an answer to question 3.

## What remains open

- **Question 2.** Whether any simple path connected C*-algebra other than $\mathbb C$
  exists. The comments on the question show that such an algebra must be projectionless,
  and that projectionless algebras have connected spectra; path connectedness is the
  issue. We have an outline suggesting that $C^*_{\mathrm{red}}(F_2)$ and the Jiang–Su
  algebra are *not* path connected (a normal element whose spectrum is a topologist's sine
  curve, built using recent strict-comparison results), but it rests on several cited
  theorems we have not verified to our standard, so it is not claimed here.
- **Question 3** in general.

## Prior work checked

We read the question and all thirteen comments. They give the commutative example, the
projection obstruction, and candidates (Blackadar's algebra, the Jiang–Su algebra) whose
path connectedness is left open; no noncommutative example is given. The linked questions
[MO 492038](https://mathoverflow.net/questions/492038) and
[MO 358485](https://mathoverflow.net/questions/358485) do not address this. Searches for
"path connected spectrum" with C*-algebra found nothing stating the example. It is
elementary, and may well be known to specialists.
