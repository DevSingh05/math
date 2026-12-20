# Exponents 14, 15 and 21 by power maps

**Theorem.** Let $a$ be rational and different from $0,1,-1$. Then $K_{a,n}(x)=x^n+(1-x)^n+a^n$ is irreducible over $\mathbb Q$ for $n=14,15,21$.

This gives three cases of [Question 1.2](https://arxiv.org/pdf/2510.00020). The main arithmetic inputs are published results on the Fermat septic and the rational Jacobian of the Fermat quintic. The case 15 uses only the latter group calculation together with a finite linear algebra argument. [powers.py](powers.py) checks the polynomial identities, divisor enumeration and obstructions with Python 3 and SymPy.

## Keeping track of degree

Write $n=pk$ and send each root to the Fermat curve $F_p:X^p+Y^p+Z^p=0$ by
$$
 [X:Y:Z]=[x^k:(1-x)^k:a^k].
$$
All coordinates are nonzero. For $k=2$ the ratio $(X-Y)/Z$ recovers $(2x-1)/a^2$. For $k=3$ a coincidence between distinct roots requires $x'=\xi x$ and $1-x'=\eta(1-x)$ for distinct nontrivial cube roots of unity. Solving gives $x^2-x+1=0$, so $x^n+(1-x)^n=-2$ for $n=15,21$. This would give $a^n=2$, impossible by the 2-adic valuation. Thus the maps are injective on the roots and Galois equivariant, preserving degrees. The roots are simple by Theorem 1.3(a) of the source paper.

A nonzero rational line evaluated on the parametrization gives a nonzero polynomial of degree at most $k$. For $k=3$ a nonzero conic gives a nonzero polynomial of degree at most six. Indeed, absorb the nonzero powers of $a$ in the coefficients. For the conic, the coefficient minor on rows $0,1,2,3,4,6$ of the six polynomials
$$
 1,\ (1-x)^3,\ (1-x)^6,\ x^3,\ x^3(1-x)^3,\ x^6
$$
has determinant 81. For the line use the coefficients of degrees $0,1,k$.

## The septic

We use Tzermias and Sall as recorded in [Camara, §3.1 and Theorem 3.1.1, printed p. 59](https://rivieresdusud.uasz.sn/bitstream/handle/123456789/2089/camara_these_2024.pdf?isAllowed=y&sequence=1#page=68). Among points of $F_7$ with no zero coordinates, the only ones of degree at most five are $[\omega:\omega^2:1]$ and its swap, for a primitive cube root $\omega$. Points of degrees six and seven lie on rational lines. Degrees eight and nine do not occur. Points of degree ten lie on rational conics.

For $n=14$ a reducible polynomial has a root of degree at most seven. The line test excludes degrees six and seven. A quadratic root lies in $\mathbb Q(\omega)$ and the two ratios $x/a,(1-x)/a$ must be $\pm\omega^2,\pm\omega$ in some order. Their sum $1/a$ is rational only for matching signs, giving $a=\pm1$.

For $n=21$ the polynomial has degree 20. A proper factorization would give a root of degree at most ten. The lines and conics above are impossible by the degree tests. A quadratic point would require a cube root of $\omega$ in $\mathbb Q(\omega)$, whereas a primitive ninth root has degree six. This proves both septic cases.

## Exponent 15 and the quintic

Put $m=a^3$ and let $\sigma$ exchange $X,Y$. On $F_5$ write
$$
 A=[0:-1:1],\quad D=[-1:0:1],\quad C=[-1:1:0].
$$
The tangent lines $Y+Z,X+Z,X+Y$ cut out $5A,5D,5C$ respectively. Write $H$ for the line class. By [Klassen–Tzermias, as stated by Top–Sall, Lemma 2.1](https://www.impan.pl/shop/en/publication/transaction/download/product/83946#page=4),
$$
 J_5(\mathbb Q)=(\mathbb Z/5)^2
     =\langle [A-C],[D-C]\rangle .
$$

Let $R$ be the sum of the fourteen root images. The cubic
$$
 B=(m(X+Y)-Z)^3+27m^2XYZ
$$
cuts out $R+C$. Indeed it vanishes at every image by substitution and also at $C$, so Bézout accounts for all fifteen intersections. The involution acts freely on $R$ since $x=1/2$ would require $a^{15}=-2^{-14}$.

Suppose the polynomial factors. If Galois is intransitive on the seven pairs, take the union $E$ of a smallest orbit of pairs. Then $E$ and its complement $E'=R-E$ are rational and invariant under $\sigma$, and $d=\deg E$ is 2, 4 or 6. Otherwise every Galois orbit projects onto the seven pairs. Reducibility then gives two orbits of size seven exchanged by $\sigma$, so $d=7$ and $E'=\sigma E$.

### The section spaces

By the group calculation there are unique $0\le i,j<5$ with
$$
 E\sim bH-iA-jD-hC,\quad
 h=(-d-i-j)\bmod 5,\quad b=(d+i+j+h)/5,
$$
where residues are least nonnegative. The complementary indices are $i'=(-i)\bmod5$, $j'=(-j)\bmod5$, by $R\sim 3H-C$. Compute $h',b'$ by the same formulas using $14-d$. When invariant, $i=j$. When exchanged, $i+j\equiv0\pmod5$ and we may take $i\le j$ by swapping. This gives $3\cdot5+3=18$ rows to test.

A section cutting out $E+iA+jD+hC$ is represented by a degree-$b$ plane form $U$. This follows from the restriction sequence of a plane quintic and $H^1(\mathbb P^2,\mathcal O(b-5))=0$. We may compute over the algebraic closure. The rational linear conditions defining the section spaces commute with scalar extension. Work modulo $X^5+Y^5+Z^5$, keeping $X$-exponents below five. Require the initial $i,j,h$ coefficients, respectively, to vanish in
$$
 U(T,-1,1),\quad U(-1,T,1),\quad U(-1,1,T).
$$
These substitutions suffice since each tangent has contact order five and all required orders are at most four. If $E$ is invariant then $U$ is an eigenvector for $\sigma$ on the curve, by equality of divisors. The eigenvalue is $(-1)^{b+h}$ since the order at $C$ is exactly $h$. Indeed swapping $(-1,1,T)$ gives the negative of $(-1,1,-T)$, with the tangent approximation accurate through order four.

Use the analogous conditions for $V$ cutting out $E'+i'A+j'D+h'C$. Discard cases where either space is zero or $3b<d$ or $3b'<14-d$. For the degree tests, a form vanishing identically on the parametrization would vanish at all fourteen images, impossible for these divisors.

### The product test

The divisors give the identity up to scalar on $F_5$
$$
 UV=B\,(Y+Z)^{(i+i')/5}(X+Z)^{(j+j')/5}(X+Y)^{(h+h'-1)/5}.
$$
Here $h+h'\equiv1\pmod5$, so every exponent is a nonnegative integer. In the invariant cases the right side must belong to the span of products of the two section spaces. In the exchanged case $V$ is proportional to $\sigma U$, so use the span of $f\sigma g+g\sigma f$ for basis vectors of the first space.

For each surviving row, form a matrix of coefficient columns of these products reduced modulo the quintic. Apply a basis of its left nullspace to the reduced right side and take the gcd in $\mathbb Q[m]$. A necessary condition is that the following entry vanish. The other ten rows already failed the space or degree test.

| $d$ | $(i,j)$ | gcd up to a nonzero constant |
|---|---|---|
| 2 | (1,1) | $m^3-24m^2+3m+1$ |
| 4 | (1,1), (2,2) | $1$ |
| 6 | (1,1) | $m^3-24m^2+3m+1$ |
| 6 | (2,2) | $2m^3-24m^2-1$ |
| 6 | (3,3) | $(m+1)^2(2m-1)$ |
| 7 | (1,4) | $1$ |
| 7 | (2,3) | $m+1$ |

The rational root test leaves only $\pm1$ or $\pm1/2$ as candidates for $m$. The former are excluded and the latter are not rational cubes. This proves exponent 15.

The checker verifies the table by exact arithmetic. The proof of the reduction to these spaces is written mathematics and awaits independent review.
