# The sedenions are not the final stop: an identity that fails beyond them

> **Priority.** The conjecture was refuted before us, by the same idea (an alternating
> identity in 17 variables that holds in dimension 16 and fails in the 32-dimensional
> algebra): a Lean 4 disproof by the GitHub user alireza-karimi was merged into the Left to
> Solve project on 28 November 2026 ([file](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-347002.lean)). We learned of it on 6 December 2026, after publishing this note on 5 December; our first version did not mention it.
> What this note adds is a different explicit identity with its exact value, and the remark
> that it fails in every later algebra.

An answer to [MathOverflow question 347002](https://mathoverflow.net/questions/347002)
(asked in 2019, score 15, no answers).

**Setup.** The Cayley–Dickson algebras $A_0=\mathbb R$, $A_1=\mathbb C$, $A_2=\mathbb H$,
$A_3=\mathbb O$, $A_4$ (the sedenions), $A_5,\dots$ have dimension $2^n$ over $\mathbb R$.
Commutativity is lost at $\mathbb H$, associativity at $\mathbb O$, alternativity at the
sedenions.

**Conjecture (the asker).** "The sedenions are the final stop": every Cayley–Dickson algebra
from the sedenions on satisfies exactly the same equations in the signature $(+,*,0,1)$ as
the sedenions.

**Answer: false.** No Cayley–Dickson algebra beyond the sedenions has the same equational
theory as the sedenions.

## The identity

For 17 variables let

$$S_{17}(x_1,\dots,x_{17})=\sum_{\sigma\in S_{17}}\operatorname{sgn}(\sigma)\,
x_{\sigma(1)}\bigl(x_{\sigma(2)}\bigl(\cdots\bigl(x_{\sigma(16)}\,x_{\sigma(17)}\bigr)\cdots\bigr)\bigr),$$

the alternating sum of the right-nested products.

> **Theorem.** $S_{17}=0$ holds identically in the sedenions, and fails in $A_m$ for every
> $m\ge5$: for the standard basis units $e_1,\dots,e_{17}$ of $A_5$,
>
> $$S_{17}(e_1,\dots,e_{17})=-757214576640\;e_1\neq0.$$

Written without minus signs, "$S_{17}=0$" is the equation

$$\sum_{\sigma\text{ even}}x_{\sigma(1)}(\cdots)=\sum_{\sigma\text{ odd}}x_{\sigma(1)}(\cdots),$$

whose two sides are terms in $(+,*)$ alone. So it is an equation in the asker's signature,
including under the strict reading without subtraction that a commenter pointed out.

## Proof

**It holds in the sedenions.** Multiplication is $\mathbb R$-bilinear, so $S_{17}$ is
$\mathbb R$-multilinear in its 17 arguments. Swapping two arguments changes its sign, so it
vanishes when two arguments are equal. An alternating multilinear map in 17 arguments on a
real vector space of dimension 16 is identically zero.

**It fails in $A_5$.** This is a finite exact computation with integers; see below. It gives
$-757214576640\,e_1$ at $(e_1,\dots,e_{17})$.

**It fails in every $A_m$, $m\ge5$.** $A_5$ is the subalgebra $\{(a,0)\}$ of $A_6$, and so on
up, so the same 17 elements violate the equation in $A_m$. $\blacksquare$

The same argument shows that any algebra of dimension $d$ over a field satisfies the
alternating identity in $d+1$ variables. The content of the theorem is that this identity
is not also satisfied one step up.

## What is and is not new

- The qualitative answer can also be obtained from a general theorem: by Shestakov and
  Zaicev, *Polynomial identities of finite dimensional simple algebras*, Comm. Algebra 39
  (2011), two finite-dimensional simple algebras over an algebraically closed field with the
  same identities are isomorphic. We have not checked the details needed to apply it here
  (simplicity of the Cayley–Dickson algebras and passing from $\mathbb C$ to $\mathbb R$),
  and the proof above does not use it.
- Bremner and Hentzel, *Identities for algebras obtained from the Cayley–Dickson process*,
  Comm. Algebra 29 (2001), the paper cited in the comments, study identities of low degree.
  The identity here has degree 17.
- What this note adds is an explicit equation with an elementary proof and an exact check.

## Side observation (computed, not proved in general)

The analogous alternating sum in $2^n+1$ variables is zero on $A_n$ for the same reason, and
on the basis units of $A_{n+1}$ it gives

| $n$ | variables | value on $A_{n+1}$ |
|---|---|---|
| 1 | 3 | $-6$ |
| 2 | 5 | $-120\,e_1$ |
| 3 | 9 | $-155520\,e_1$ |
| 4 | 17 | $-757214576640\,e_1$ |

So $\mathbb C,\mathbb H,\mathbb O$, the sedenions and $A_5$ have pairwise different
equational theories by a dimension count alone. We have no proof that the value stays
nonzero for every $n$, so whether $A_5,A_6,\dots$ are pairwise distinguished this way is
left open here.

## Prior work checked

The question has no answers. Its five comments note that the full first-order theories
differ, reformulate the question in terms of varieties, cite Bremner and Hentzel, and
discuss the signature; none gives an identity separating the sedenions from larger
algebras. The asker mentions an earlier Math.SE post without an answer; we could not locate
it.

## Check

`check.py` computes the alternating sum exactly (Python integers) by a dynamic programme
over subsets, cross-checked against brute force over all permutations for up to 7
variables. A second, independent C implementation with a different recursion and both
common sign conventions for the doubling gave the same value.

    python3 check.py 5 17      # nonzero on the 32-dimensional algebra, about 10 s
    python3 check.py 4 17 7    # zero on random integer sedenions
