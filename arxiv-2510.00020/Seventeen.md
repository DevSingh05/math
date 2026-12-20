# Exponent 17 — excluding a split across the reflected pairs

**Partial theorem.** For rational $a\notin\{0,1,-1\}$, put
$$
 K=x^{17}+(1-x)^{17}+a^{17},\qquad K=f_a(x(1-x)),\quad \deg f_a=8.
$$
Then $K$ is irreducible over $\mathbb Q$ if and only if $f_a$ is irreducible over $\mathbb Q$. More precisely there is no monic rational octic $h$ with $K=17h(x)h(1-x)$.

Indeed if the folded polynomial is irreducible, Galois is transitive on the eight reflected pairs. If there is more than one orbit of roots, there are exactly two, each meeting each pair once. They give the indicated factorization. The roots are simple by [Karapetyan–Hambardzumyan, Theorem 1.3(a)](https://arxiv.org/pdf/2510.00020), and $x=1/2$ would require $a^{17}=-2^{-16}$. Conversely a factorization of $f_a$ always lifts. The rest of this note excludes the displayed product.

## 1. Two local exclusions

A monic integral polynomial over a local field cannot split as $h(x)h(1-x)$ with $h$ monic of even degree if a reflection-invariant irreducible factor of its reduction occurs with odd multiplicity. Both monic factors would be integral and the two multiplicities equal.

If $a$ is integral at 2, $K/17$ reduces to $x^{16}+x$ or $x^{16}+x+1$. Both are squarefree. The former contains the invariant irreducible $x^2+x+1$. For the latter every root $r$ has $r^{16}=1-r$, so each irreducible factor is invariant by Frobenius.

Evaluation at $x=1/2$ gives
$$
 1+2^{16}a^{17}=17z^2,\qquad z=2^8h(1/2).
$$
If $a$ is integral at 17 this forces $a\equiv-1\pmod{17}$, hence $a^{17}\equiv-1\pmod{17^2}$. Now $K/17$ is monic integral at 17 with reduction given by
$$
 (x^{17}+(1-x)^{17}-1)/17.
$$
It has the invariant irreducible $x^2-x+1$ with multiplicity one. Its roots are primitive sixth roots, and the derivative $x^{16}-(1-x)^{16}$ is nonzero there because the ratio of the two coordinates has order three. This excludes integrality at 17 as well.

## 2. A generalized Fermat equation

Write $a=M/N$ in lowest terms with $N>0$. Both 2 and 17 divide $N$. At an odd divisor prime $q$ of $N$, the square equation gives $-17v_q(N)\equiv v_q(17)\pmod2$. At 2 the left valuation is $16-17v_2(N)<0$, also even. Thus
$$
 N=17u^2,\qquad 2\mid u,\qquad (M,17u)=1.
$$
Multiply the square equation by $N^{17}/2^{16}$ to obtain
$$
 w^2=L^2+M^{17},\qquad L=17^8u^{17}/2^8,\qquad w=17^9u^{17}z/2^8.
$$
Here $L$ is an even integer and $w$ is integral since its square is integral. The two odd integers $w+L,w-L$ are coprime, as a common odd prime would divide $L$ and $M$. Their product is $M^{17}$. Hence there are nonzero coprime odd integers $A,B$, allowing signs, with
$$
 A^{17}-B^{17}=17^8u^{17}/2^7,\qquad AB=M. \tag{1}
$$

## 3. The Frey curve and level 34

Take $P=\pm A^{17}$ and $D=\pm(A^{17}-B^{17})$ with the same sign chosen so $P\equiv1\pmod4$. The three nonzero integers $P,D,P-D$ are pairwise coprime. The curve
$$
 E:\ y^2=x(x+P)(x+D)
$$
has full rational two-torsion. Its mod-17 representation is irreducible, since a rational cyclic subgroup of order 17 together with a rational point of order two would give an isogeny of degree 34, excluded by the [rational cyclic isogeny classification, Theorem 2.1](https://arxiv.org/pdf/1711.00412#page=4).

We have $v_2(D)=17v_2(u)-7\ge10$. Substitution $x=4X,y=8Y+4X$ gives the integral model
$$
 Y^2+XY=X^3+\frac{P+D-1}{4}X^2+\frac{PD}{16}X
$$
with $c_4=P^2-PD+D^2$ and $\Delta=2^{-8}(PD(P-D))^2$. At every prime dividing the discriminant, $c_4$ is a unit by coprimality, so the curve is semistable and the discriminant is minimal. Its valuations are
$$
 v_2(\Delta)=34v_2(u)-22,\qquad
 v_{17}(\Delta)=16+34v_{17}(u),
$$
and multiples of 17 at every other prime.

By modularity and Ribet level lowering in the semistable case ([Bennett–Siksek, equations (37)–(38) and preceding level formula](https://msp.org/ant/2023/17-10/ant-v17-n10-p05-s.pdf#page=13)), the representation arises from a weight-two newform with trivial character at level 34. Indeed the conductor is squarefree, and 2 and 17 are precisely the bad primes whose minimal discriminant valuations are not divisible by 17.

The space of newforms has dimension one. The genus formula for $X_0(N)$ at $N=1,2,17,34$ gives $0,0,1,3$ respectively, and level 17 contributes two old copies. The unique [newform 34.2.a.a](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/34/2/a/a/) has coefficient $a_3=-2$, also obtained by counting six points modulo 3 on [34.a1](https://www.lmfdb.org/EllipticCurve/Q/34/a/).

At 3 the trace for $E[17]$ must instead be one of $0,4,-4$ modulo 17. In good reduction the full two-torsion forces the number of points to be divisible by four, hence exactly four by Hasse. In multiplicative reduction the residual representation is unramified by the lowered level, and the Tate curve description gives diagonal characters $1,\chi_{17}$ up to an unramified quadratic twist, so the trace is $\pm(1+3)$. None agrees with $-2$ modulo 17. This excludes (1) and proves the partial theorem.

## Completing the argument

The [checker](seventeen.py) verifies the reductions, the model change, the discriminant and level arithmetic, and the trace comparison. The isogeny classification, modularity and level lowering are external theorems. The [companion argument at 67](Folded17.md) excludes factors of $f_a$ of degree at most four. Together these arguments cover all of exponent 17.
