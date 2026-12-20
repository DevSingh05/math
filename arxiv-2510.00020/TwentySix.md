# Exponent 26 by squaring onto the Fermat curve of degree 13

**Theorem.** For every rational $a\notin\{0,1,-1\}$ the polynomial $K(x)=x^{26}+(1-x)^{26}+a^{26}$ is irreducible over $\mathbb Q$.

This is another case of [Question 1.2](https://arxiv.org/pdf/2510.00020). It uses the same rank-one quotient, relation (1), finite linear test and differential orbits as [Thirteen.md](Thirteen.md). Run [double13.py](double13.py) with Python 3, SymPy and [local13.py](local13.py) in the same directory.

## Possible factors

The roots are simple by Theorem 1.3(a) of the source paper. Since $K$ has no real roots, every rational factor has even degree. If Galois acts transitively on the thirteen reflected pairs, a proper factorization would have to split them into two orbits of size thirteen, impossible. Otherwise take a smallest orbit of pairs. Its union gives a reflection-invariant rational divisor of even degree $d\le12$.

Use
$$
 [X:Y:Z]=[x^2:(1-x)^2:a^2]\in F:\ X^{13}+Y^{13}+Z^{13}=0.
$$
The ratio $(X-Y)/Z=(2x-1)/a^2$ recovers $x$, so the field of definition stays the same. Degree two is impossible by [Tzermias, Theorem 1.3 and its application on p. 948](https://doi.org/10.1090/S0002-9947-03-03454-8). The only quadratic points off the coordinate axes are $[\omega:\omega^2:1]$ and its swap, with $\omega$ a primitive cube root. Taking the two square roots in $\mathbb Q(\omega)$ gives $1/a=\pm\omega\pm\omega^2$, rational only when $a=\pm1$. Hence $d=4,6,8,10$ or 12.

If $v_{41}(a)<0$, use $u=x/a$ in the polynomial divided by $a^{26}$. Its reduction is $2u^{26}+1$ and reflection becomes $u\mapsto-u$. This polynomial is separable and the thirteen reduced pairs correspond to the roots of $2s^{13}+1$ via $s=u^2$. There is one rational root and an orbit of size twelve since 41 has order twelve modulo 13. No stable subset of two through six pairs exists.

## A finite sieve on the squared images

For $a$ integral at 41 the leading coefficient is a unit. Work up to the sign of $a$, with representatives $0\le a\le20$ modulo 41. Enumerate monic divisors $h$ of the reduction with $h(1-x)=h(x)$ and one of the five possible degrees. There are 124 cases and none at zero. Push each divisor through the squared map above and then through $q$ of [Thirteen.md, §1](Thirteen.md). Apply the test of §2 there to this image and its cyclic rotation. The checker verifies the graph representations and the common-factor cancellations for each input.

Only six candidates survive. They all have $a^2\equiv1$. Put $F_0(x)=x^{26}+(1-x)^{26}+1$. It is squarefree modulo 41. For each survivor the checker also verifies
$$
 h(x)\mid x^d h((x-1)/x)\pmod{41}.
$$
Consequently its roots lift uniquely to a subset of the roots of $F_0$ stable under $x\mapsto(x-1)/x$. Indeed this transformation preserves the roots of $F_0$ and permutes their disks. At $Z=1$ the transformation on the squared images is precisely $\rho(X,Y,Z)=(Y,Z,X)$ projectively.

## The local obstruction

Let $D$ be the divisor of squared images from the putative rational factor, and $D_0$ the divisor of the matching centers just lifted at $Z=1$. Although $D_0$ need only be defined locally, it is fixed by $\rho$. Thus (1) for $D$ still implies that $q_*(D-D_0)$ differs from its cyclic rotation by torsion. The logarithm argument of [Thirteen.md, §3](Thirteen.md) forces equality of the sums of local primitives for $\Omega_{319}$ and $\Omega_{193}$.

Use $\lambda=1-a^{26}$, nonzero of positive valuation, so $F_0(x)=\lambda$. In the disk of each center $r$ write $X=x^2$, $Y=(1-x)^2$ and solve for $Z$ near one on the Fermat curve. In the expression for $\Omega_{ijk}$ use the cyclically equivalent fraction $(X\,dY-Y\,dX)/Z^{12}$. Its pullback is
$$
 -2x^{2i-1}(1-x)^{2j-1}Z^{k-13}\,dx .
$$
The leading coefficient of the local integral as a function of $\lambda$ is therefore
$$
 -2r^{2i-1}(1-r)^{2j-1}/F_0'(r).
$$
The inverse series in $\lambda$ is integral since $F_0'(r)$ is a unit. The other terms after integration have valuations at least $n v_{41}(\lambda)-v_{41}(n)>v_{41}(\lambda)$ for $n\ge2$.

The two sums of linear coefficients reduce to traces in $\mathbb F_{41}[x]/h$. Here are the results, one row for each survivor.

| degree | $(3,1,9)$ | $(1,9,3)$ |
|---|---|---|
| 6 | 3 | 34 |
| 6 | 29 | 16 |
| 8 | 7 | 38 |
| 8 | 22 | 15 |
| 12 | 31 | 10 |
| 12 | 32 | 9 |

The checker uses the trace of the multiplication matrix and independently the coefficient of $x^{d-1}$ in the remainder of the traced element times $h'$ modulo $h$, by Lagrange interpolation. Every row has distinct entries. The two sums of integrals cannot agree, proving the theorem.

The algebraic geometry and local integration are written arguments pending independent review. The computation tests all residues and allowable factors, with no bound on the height of $a$.
