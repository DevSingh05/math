# Exponent 39 via the cubic map and a local test at infinity

**Theorem.** For every rational $a\notin\{0,1,-1\}$ the polynomial
$$
 K(x)=x^{39}+(1-x)^{39}+a^{39}
$$
is irreducible over $\mathbb Q$.

This case of [Question 1.2](https://arxiv.org/pdf/2510.00020) uses the quotient and notation of [Thirteen.md](Thirteen.md). Run [triple13.py](triple13.py) with Python 3, SymPy and [local13.py](local13.py) in the same directory. All residue calculations below are at 41.

## 1. Reduction and the four candidates

The roots are simple by Theorem 1.3(a) of the source paper. They occur in nineteen pairs under $x\mapsto1-x$, since $a^{39}=-2^{-38}$ is impossible. If $K$ factors we can take a smallest Galois orbit of pairs, of total degree $2,4,\ldots,18$, or, if the pairs are transitive, one orbit of degree 19 whose reflection is its complement.

Regard a root as a point on $F_{39}:X^{39}+Y^{39}+Z^{39}=0$ with coordinates $[x:1-x:a]$. Cube each coordinate to obtain a point on $F_{13}$ and compose with $q$ from [Thirteen.md, §1](Thirteen.md). The cubing step preserves degrees in characteristic zero. A coincidence at distinct roots requires $x^2-x+1=0$ as in [Powers.md](Powers.md), hence $a^{39}=2$, impossible. Degree two is excluded by [Tzermias, Theorem 1.3 and p. 948](https://doi.org/10.1090/S0002-9947-03-03454-8). A quadratic point on $F_{13}$ off the coordinate axes has a coordinate ratio equal to a primitive cube root of unity. It cannot be a cube in the quadratic field.

For integral $a$ at 41 the leading coefficient 39 is a unit. Enumerate all monic factors $h$ of the reduction of $K/39$ of the stated even degrees at least four with $h(1-x)=h(x)$, or of degree nineteen with $-h(x)h(1-x)=K/39$. There are 316 candidates over the 41 residues, including 44 of the latter kind.

For nonzero residues apply the cusp-torsion test of [Thirteen.md, §2](Thirteen.md) to the cubed coordinates. One extra multiplicity issue occurs. At $a=21$ modulo 41 the two roots of $x^2-x+1$ give the same point $[-1:-1:a^3]$ after cubing. If present, they contribute twice. For its quotient image $(t_0,v_0)$ use the graph modulo $(t-t_0)^2$
$$
 v=v_0+\frac{3t_0^2-4t_0^3}{13v_0^{12}}(t-t_0)
$$
by the equation $v^{13}=t^3(1-t)$. Combine with the rest of the graph by the Chinese remainder theorem, doing the same for the rotation. All other graph calculations check the power basis as before.

Only two candidates pass at nonzero residues, of degrees 12 and 14 at $a=-1$. For residue zero we keep all candidates, again one of each of these degrees. In particular there is no surviving degree-19 split at any finite residue.

## 2. The local equality

Use the differentials $\Omega_{ijk}$ and the cyclic triples of [Thirteen.md, §3](Thirteen.md). Their pullbacks by cubing are
$$
 3\,X^{3i-1}Y^{3j-1}Z^{3k-1}\frac{Y\,dZ-Z\,dY}{X^{38}} .
$$
For each candidate take centers in the same disks whose images on the quotient have divisor differing from its rotation by torsion. Such centers can be local. By relation (1) there, the sums of local primitives from those centers to the points of the factor must be equal in each cyclic triple. We write $v_{41}(41)=1$. For integral local coordinates of positive valuation, integrating a power series with integral coefficients loses at most $v_{41}(n)$ at degree $n$.

## 3. Parameters reducing to minus one

Write $F_0=x^{39}+(1-x)^{39}-1$ and $\lambda=-1-a^{39}$. The reduction of $F_0$ is squarefree. For each surviving $h$, remove $x(x-1)$ if present to get $H$ of degree twelve. The checker verifies
$$
 H(x)\mid x^{12}H((x-1)/x).
$$
Hence the unique lifts of these roots at $a=-1$ are permuted by $x\mapsto(x-1)/x$, which rotates the coordinates $[x:1-x:-1]$. Use those lifts as centers along with the two cusps if applicable. Their quotient divisor is invariant under rotation up to cusp differences.

On the branch with $X=x,Y=1-x$ and $Z$ near $-1$, the pullback form is
$$
 -3x^{3i-1}(1-x)^{3j-1} Z^{3k-39}\,dx.
$$
Since $F_0(x)=\lambda$, the coefficient of $\lambda$ in the sum of primitives reduces to the trace in $\mathbb F_{41}[x]/H$ of
$$
 \frac{-3x^{3i-1}(1-x)^{3j-1}(-1)^{13-k}}{F_0'(x)} .
$$
The cusp terms are zero at this order. The traces for $(3,1,9)$ and $(1,9,3)$ are respectively 32 and 6 in both cases. Because $\lambda\ne0$ has positive valuation, the higher terms have strictly larger valuation by integral inversion and the integration bound. This contradicts equality.

## 4. Parameters reducing to zero

Use the unique lifts of the selected roots at $a=0$ as centers, since $x^{39}+(1-x)^{39}$ is squarefree modulo 41. All centers map to $O$ on the quotient. In coordinates $X=1,Y=y,Z=z$, let $y_0^{39}=-1$ be the center ordinate. Then $y=y_0(1+z^{39})^{1/39}$ and $z=a(1+y)$. For a residue root $r$ we have $y_0\equiv(1-r)/r$ and $1+y_0\equiv1/r$.

The primitive starts with $y_0^{3j} z^{3k}/k$, as follows by differentiating $y$. Thus for $(6,2,5)$ the coefficient of $a^{15}$ reduces to $1/5$ times the trace of $(1-x)^6/x^{21}$ modulo $h$. For both candidates the trace is 26. For $(2,5,6)$ all terms start at degree at least 18. These sums cannot be equal. Indeed the series for $z$ in $a$ is integral with unit linear term, and $n v_{41}(a)-v_{41}(n)>15v_{41}(a)$ for $n>15$.

## 5. A pole of the parameter

Suppose $v_{41}(a)<0$. The line reduces to $X+Y=0$ and all points reduce to $[1:-1:0]$. Take that point for every center. Write $X=1,Y=-H,Z=z$, where $H=(1+z^{39})^{1/39}$. The parameter
$$
 s=z\left(39(H-1)/z^{39}\right)^{1/38}
   =z(1-z^{39}/78+O(z^{78}))
$$
satisfies $s^{38}=-39/a$. Its inverse is integral and is $s$ times a power series in $s^{39}$. The roots correspond to $s=\xi s_0$ for $\xi\in\mu_{38}$ and any one solution $s_0$. Reflection sends $s$ to $-s$, since it sends $z$ to $-z/H$ and the ratio of the resulting parameters is a 38th root of unity reducing to $-1$.

The pullback primitive equals
$$
 3(-1)^{3j}\left(
 \frac{s^{3k}}{3k}
 +\frac{3(j-i)}{78(3k+39)}s^{3k+39}+\cdots\right).
$$
This follows by integrating $3(-1)^{3j} z^{3k-1}H^{3j-39}\,dz$. Only degrees $3k+39r$ occur. With $w=v_{41}(s_0)\ge1/38$, every term of degree $n>57$ has valuation greater than $57w$. Indeed if $v_{41}(n)=r\ge1$, then $3\mid n$ gives $n\ge3\cdot41^r>57+38r$.

Let $I$ be the selected subset of $\mu_{38}$ and $S_n=\sum_{\xi\in I}\xi^n$. Since 41 has order 18 modulo 19, the only linear relation over the residue field $\mathbb F_{41}$ among the nineteen distinct nineteenth roots is a multiple of their sum.

* For a union of pairs, $I$ is a nonempty proper union of opposite pairs. Hence $S_6$ is a unit, twice a sum over a nonempty proper subset of the nineteenth roots. The triple with $k=2$ has valuation $6w$, strictly smaller than the others in its orbit.
* For a reflected split, $I$ selects one from each opposite pair. Write it as $\{\epsilon_\eta\eta:\eta\in\mu_{19}\}$ with signs $\epsilon_\eta$. If the signs vary, $S_3$ is a unit. The triple with $k=1$ has uniquely smallest valuation in its orbit.
* If all signs coincide, the sums vanish exactly unless $19\mid n$, and $S_{57}=\pm19$. In the orbit with $k=2,5,6$ only $(2,5,6)$ has a term of degree divisible by 19 through degree 57. Its second coefficient is a unit and its sum has valuation $57w$. The other two sums have higher valuation.

Every alternative contradicts the required equality. This proves the theorem. The computation is exact and finite. The written geometric and local arguments await independent review.
