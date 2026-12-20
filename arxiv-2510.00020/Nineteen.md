# Exponent 19 via the Hurwitz–Klein quotient

**Theorem.** For rational $a\notin\{0,1,-1\}$, $K=x^{19}+(1-x)^{19}+a^{19}$ is irreducible over $\mathbb Q$.

This treats [Question 1.2](https://arxiv.org/pdf/2510.00020) with the cyclic method of [Thirteen.md](Thirteen.md). We give the changed rank input, finite test and local calculations here. Run [nineteen.py](nineteen.py) beside [local13.py](local13.py) with Python 3 and SymPy.

## 1. The quotient condition

Take the degree-19 Fermat curve $F:X^{19}+Y^{19}+Z^{19}=0$, the cyclic permutation $\rho(X,Y,Z)=(Y,Z,X)$ and
$$
 q:F\longrightarrow C,\qquad
 t=-X^{19}/Z^{19},\quad v=X^7Y/Z^8,\qquad v^{19}=t^7(1-t).
$$
As usual use smooth projective models. The deck group scales $X,Y$ by $\zeta,\zeta^{-7}$ respectively for $\zeta^{19}=1$. Cyclic permutation normalizes it since $7^2+7+1\equiv0\pmod{19}$. The quotient has genus nine by total ramification above $0,1,\infty$ and good reduction away from 19. Write $A,O$ for the points above zero and infinity.

[McCallum and Tzermias, proof of Theorem 1.6](https://archive.math.arizona.edu/wmc/Research/McCallumTzermiasFinal.pdf) establish rational rank one for the Jacobian of precisely $F_{7,1,-8}$. Consequently $\rho$ acts trivially on the rational Mordell–Weil group tensored with $\mathbb Q$. At each of 2 and 67 the order of the residue characteristic modulo 19 is 18. The power map is bijective over the first seventeen extension degrees, so at either prime $l$ the zeta numerator is $1+l^9T^{18}$ by point counts and the functional equation. The two Jacobian orders have gcd 19. The first order is prime to 67. Thus prime-to-residue-characteristic torsion injection bounds the odd part of rational torsion by 19. It contains $[A-O]$ of order 19 by the divisor of $t$ and positive genus.

For the 2-primary part we use the rational torsion theorem of Gross and Rohrlich as in [Tzermias, §3, proof of Theorem 1.3](https://doi.org/10.1090/S0002-9947-03-03454-8). Rational torsion on this quotient is fixed by the automorphism $v\mapsto\zeta v$. Summing its nineteen powers on the Jacobian gives zero, since the sum factors through the Jacobian of the $t$-line. Thus every fixed class is killed by 19, excluding 2-torsion.

Therefore every rational divisor $D$ on $F$ satisfies
$$
 [\rho q_*D-q_*D]\in\langle[A-O]\rangle, \tag{1}
$$
by subtracting a cusp of the appropriate degree and using that cusp differences are torsion.

## 2. Reduction at 59

The roots yield points $[x:1-x:a]$. They are simple by Theorem 1.3(a) of the source paper and none is $1/2$ since $a^{19}=-2^{-18}$ is impossible. If the nine reflected pairs are not Galois transitive, a smallest orbit of pairs gives a rational divisor of degree 2, 4, 6 or 8 stable under reflection. Otherwise reducibility gives a divisor of degree 9 exchanged with its complement by reflection.

When $a$ is integral at 59, all roots are integral there. For every parameter residue enumerate monic factors $h$ of $K/19$ with the indicated even degrees and $h(1-x)=h(x)$, or with degree nine and $-h(x)h(1-x)=K/19$. This gives 334 candidates, including 62 reflected products. There are none at zero.

Test (1) as in [Thirteen.md, §2](Thirteen.md), removing cusps, passing to graphs over $t$ and cancelling common points. With $g$ the monic polynomial of degree $d$ for the remaining pole graph, the functions to test are
$$
 \frac1g\sum_{j=0}^{18}v^jt^{b_j}P_j(t),\qquad
 b_j=\left\lceil\frac{k-7j}{19}\right\rceil,\qquad
 \deg P_j\le d+\left\lfloor\frac{k-8j}{19}\right\rfloor-b_j
$$
for $0\le k<19$. The orders of $v$ at the three branch points are $7,1,-8$. Cancellation at the other eighteen sheets imposes the common-residue condition by Fourier inversion as before. The code checks graph representations, degree bounds and the two independent rank computations.

Only five candidates pass. All occur at $a\equiv-1\pmod{59}$ and are reflection invariant. They are
$$
 U,\quad G,\quad G^2,\quad UG,\quad UG^2,
 \qquad U=x(x-1),\quad G=x^2-x+1.
$$

## 3. Local integrals near minus one

Use the forms
$$
 \Omega_{ijk}=X^{i-1}Y^{j-1}Z^{k-1}\frac{Y\,dZ-Z\,dY}{X^{18}},
 \qquad i+j+k=19,\quad i\equiv7j\pmod{19},\quad i,j,k>0.
$$
They descend through $q$. By (1), sums of local integrals from matching centers of a rational base divisor agree for cyclically related triples, by the logarithm argument in [Thirteen.md, §3](Thirteen.md).

Let $f=x^{19}+(1-x)^{19}-1$ and $\lambda=-1-a^{19}$. The polynomial $f/G$ is squarefree modulo 59, and $G$ is irreducible there. Use the centers $0,1$ for $U$ and $\beta,1-\beta$ with $G(\beta)=0$ for $G$, taking their multiplicities. On the disk above each center with $X=x,Y=1-x$, solve for $Z$ near $-1$. The differential becomes $-x^{i-1}(1-x)^{j-1}Z^{k-19}dx$. Call its coefficient at $Z=-1$ the polynomial $c(x)$.

For $U$ the coefficient of $\lambda$ in the sum of primitives is $\sum_{r=0,1}c(r)/f'(r)$. At a double center $r$, $f(r+u)=171u^2+(969-1938r)u^3+O(u^4)$. Thus for $G^2$ the coefficient of $\lambda$ is
$$
 \sum_{G(r)=0}\left(\frac{c'(r)}{171}-\frac{(969-1938r)c(r)}{171^2}\right),
$$
by inversion on the two branches as in [Thirteen.md, §4](Thirteen.md). For $G$ alone use the displacements $u,-u$ forced by reflection.

| Triple | $U$ coefficient of $\lambda$ | $G^2$ coefficient of $\lambda$ | $G$ coefficient of $u$ |
|---|---|---|---|
| $(7,1,11)$ | $-1/19$ | $-2/57$ | $0$ |
| $(1,11,7)$ | $1/19$ | $-1/57$ | $1-2\beta$ |

The differences are units, including after adding the first two columns for $UG^2$. For $UG$ the single-branch term dominates the cusp term since $v_{59}(u)=v_{59}(\lambda)/2$. Here $(1-2\beta)^2=-3$. The remainders are strictly higher in valuation by integral inversion and $ne/2-v_{59}(n)>e$ for $n\ge3$, $e=v_{59}(\lambda)\ge1$. Consequently the required equality fails for all five candidates.

## 4. Poles of the parameter

For $v_{59}(a)<0$ every point reduces to $[1:-1:0]$. Use it as base point with the appropriate multiplicity. With $X=1,Z=z,Y=-(1+z^{19})^{1/19}$ take the coordinate
$$
 s=z\left(19((1+z^{19})^{1/19}-1)/z^{19}\right)^{1/18},
 \qquad s^{18}=-19/a.
$$
The primitive from the cusp begins with $(-1)^j s^k/k$, followed by powers $k+19r$ for $r\ge1$, by the same substitution as in [Thirteen.md, §5](Thirteen.md). The series before integration is integral.

The selected parameters are $\xi s_0$ with $\xi$ in a nonempty subset $I\subset\mu_{18}$ of size at most nine and $s_0$ one fixed solution. Write $S_k=\sum_{\xi\in I}\xi^k$. Each nonzero $S_k$ is a 59-adic unit because 59 has order six modulo 18 and the absolute norm is at most $9^6<59^6$.

The indices $k$ of the nine forms are $1,2,3,4,6,7,9,11,14$. Some corresponding sum must be nonzero. Otherwise $S_5$ and $S_8$ vanish as well by the Galois conjugations $1\mapsto5$ and $2\mapsto 2\cdot13\equiv8$ on exponents. Newton's identities would contradict the nonzero product of the selected elements. Put $w=v_{59}(s_0)\ge1/18$. Every term of degree $n>14$ has valuation greater than $14w$, using $59^r>14+18r$ for $r\ge1$. In an orbit containing a nonzero sum choose the smallest $k$ with $S_k\ne0$. The corresponding integral has valuation $kw$, strictly lower than both others in the same cyclic orbit. This contradicts (1) and proves the theorem.

The computation is exact. The geometric and local arguments are written proofs awaiting independent review.
