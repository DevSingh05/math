# Exponent twelve via cubic sections of the twisted Fermat quartic

**Theorem.** For rational $a\notin\{0,1,-1\}$ the polynomial $x^{12}+(1-x)^{12}+a^{12}$ is irreducible over $\mathbb Q$.

This continues [Question 1.2](https://arxiv.org/pdf/2510.00020) using the rational divisor calculation of [Ishitsuka, Ito and Ohshita, Theorem 1.1(1)](https://arxiv.org/pdf/2107.05902). The elimination identities below are certified by [twelve.py](twelve.py) in polynomial rings over the rationals. Run it with Python 3 and SymPy.

## Folding and the norm obstruction

Set $m=a^3$, $u=x(1-x)$, $r=1-3u$, and
$$
 f(u)=(r^2-2u^3)^2-2u^6+m^4.
$$
Since $x^3+(1-x)^3=r$, this is the folded sextic. If $f$ is irreducible but the original polynomial factors, a root of degree at most six must generate exactly its folded field. Thus $1-4u$ is a square there. Its norm is $4^6 f(1/4)/2=1+2048 a^{12}$ since the leading coefficient of $f$ is 2. If this is $v^2$, then $X=8a^4$, $Y=(v-1)/2$ satisfy $Y^2+Y=X^3$, impossible for $a\ne0$ by [LMFDB 27.a4](https://www.lmfdb.org/EllipticCurve/Q/27/a/).

We need only exclude irreducible factors of $f$ of degrees one, two and three. The roots of the original polynomial are simple by the source paper's Theorem 1.3(a). In particular the folded roots are distinct and none equals $1/4$.

## Divisors from folded factors

The twelve points
$$
 [X:Y:Z]=[x^3:(1-x)^3:m]
$$
lie on $C:X^4+Y^4+Z^4=0$ and on the cubic
$$
 B=(m(X+Y)-Z)^3+27m^2XYZ=0 .
$$
They are distinct. Indeed, equal images of two distinct roots would give $x'=\xi x$ and $1-x'=\eta(1-x)$ for cube roots of unity $\xi,\eta$. Neither root of unity can be 1, and they must be different. Solving the equations gives $x=-\xi$ or $-\eta$, with $x^{12}=(1-x)^{12}=1$, impossible over the allowed parameters. Thus Bézout gives the whole intersection, and the equivariant injection preserves fields of definition. Each degree-$j$ folded factor cuts out a rational effective divisor of degree $2j$ invariant under the swap of $X,Y$.

A linear factor would produce a point over a field of degree at most two. By Theorem 1.4 of Ishitsuka–Ito–Ohshita the ratios $X/Z,Y/Z$ would be signed primitive cube roots of unity in $\mathbb Q(\omega)$. Such a ratio cannot itself be a cube in that field, since its cube root would give a primitive ninth root of unity up to sign. This excludes a linear factor.

Use the four bitangents
$$
 L_0=X+Y+Z,\quad L_1=-X+Y+Z,\quad L_2=X-Y+Z,\quad L_3=X+Y-Z
$$
with section divisors $2D_i$. Write $H$ for the line class and $S=X^2+Y^2+Z^2$. Then $2D_i\sim H$ and $\operatorname{div}_C(S)=\sum D_i$, by $S^2-L_0L_1L_2L_3=2(X^4+Y^4+Z^4)$. The four degree-zero classes of rational divisors are $[D_i-D_0]$, including zero. The swap interchanges the two distinct classes indexed by 1 and 2 and fixes the others. Hence in degree four the invariant classes are $H,D_0+D_3$, and in degree six they are $H+D_0,H+D_3$.

## Excluding a quadratic folded factor

If its divisor is linearly equivalent to $H$, a line meets the four corresponding points. Substitution gives a nonzero combination of $x^3,(1-x)^3,m$ vanishing at four distinct arguments. This is impossible by degree and linear independence.

Otherwise the divisor belongs to the pencil $|D_0+D_3|$. The two sections with divisors $D_0+D_3$ and $D_1+D_2$ span by Riemann–Roch, since the class differs from the canonical class. Their ratio is proportional to $S/(L_0L_3)$. Put $Q=r^2-m^2$ and $S_u=r^2+m^2-2u^3$. The quadratic factor would force the same value of $S_u/Q$ at two distinct roots of $f$, provided $Q$ never vanishes there.

Here are the two exact tests. Put $c=m^3-24m^2+3m+1$, $d=m^3+24m^2+3m-1$. Then
$$
 \operatorname{Res}_u(f,Q)=4c^2d^2.
$$
The discriminant in $h$ of $\operatorname{Res}_u(f,S_u-hQ)$ is a nonzero constant times
$$
 m^{24}(729m^4+4097)^2 c^{10}d^{10}
 (m^{20}-1006734m^{16}-7682623m^{12}+378283m^8+1013m^4-1).
$$
Each monic integer factor with constant term $\pm1$ can have only $\pm1$ as rational roots. Those parameters and zero are excluded, and $729m^4+4097$ is positive. The resultant therefore has six distinct roots in $h$, exactly the six ratios. This rules out the pencil as well.

## Excluding a cubic folded factor

The complementary divisor has the same class $H+D_i$ as the first, where $i=0$ or 3, because their sum is $3H$ and $2D_i\sim H$. The complete linear system has four independent sections by Riemann–Roch. After representing the bundle as $\mathcal O_C(1)(D_i)$, a basis is
$$
 X,\quad Y,\quad Z,\quad S/L_i .
$$
The last section has genuine poles along $D_i$ as a meromorphic section of $\mathcal O_C(1)$, since the four contact divisors have disjoint supports. An invariant divisor gives an eigenvector under the swap. The negative eigenspace is spanned by $X-Y$, whose section has $D_i$ as a subdivisor. This is impossible because $L_0 L_3$ is nonzero on all twelve points by the preceding resultant. Thus both sections lie in the positive eigenspace.

Now write $r=X+Y$, $z=Z$, $D=XY$ as polynomial coordinates for symmetric expressions. Put $L=r+ez$ with $e=1$ or $-1$ and $M=(r-ez)(z^2-r^2+4D)$. Then $S=r^2+z^2-2D$ and $S^2=LM$ on $C$. The product of the two sections, multiplied by $L$ to identify its bundle with $\mathcal O_C(3)$, gives $B$ up to scalar. Since a plane quartic has no nonzero cubic relation, we obtain a polynomial identity
$$
 B=L(ur^2+vrz+wz^2)+S(tr+bz)+hM
$$
for some coefficients $u,v,w,t,b,h$ (here $u$ is a coefficient). Moreover the symmetric matrix
$$
 \begin{pmatrix}2u&v&t\\ v&2w&b\\ t&b&2h\end{pmatrix}
$$
must be singular: it represents twice the product of two linear forms in the three formal variables $r,z,S/L$, and so has rank at most two.

The six symmetric cubic coefficients determine the six unknowns uniquely for each sign. Solving this linear system and computing the determinant gives
$$
 \frac{(m+e)^2}{8}\left(m^7-26em^6-2703m^5+1613em^4-7m^3-84em^2+m+e\right).
$$
Again the rational root test rules out zero for every allowed $m$. This excludes the last factorization and proves the theorem.

The proof uses the Picard group of rational divisors, whose order in degree zero is four. Passing to all rational points of the Jacobian would introduce extra classes. The symbolic computations verify the algebra; the geometry is a written argument pending independent review.
