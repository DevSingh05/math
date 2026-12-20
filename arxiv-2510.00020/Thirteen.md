# Exponent 13 via a cyclic quotient and a sieve at 41

**Theorem.** For every rational $a$ outside $0,1,-1$ the polynomial
$$
 K(x)=x^{13}+(1-x)^{13}+a^{13}
$$
is irreducible over $\mathbb Q$.

This treats exponent 13 of [Karapetyan and Hambardzumyan, Question 1.2](https://arxiv.org/pdf/2510.00020). The arithmetic input is the known rank one of a genus-six Jacobian. We use the same cyclic symmetry as [Tzermias, *Low-degree points on Hurwitz–Klein curves*, §§2–3, especially pp. 947–948](https://doi.org/10.1090/S0002-9947-03-03454-8). The additional restriction here is that all points of a proposed factor lie on one line. A finite-field test leaves six divisors in one parameter residue class. Local integration excludes their lifts and separately deals with the parameter at infinity. [local13.py](local13.py) contains the exact finite calculations. Run with Python 3 and SymPy with assertions enabled.

## 1. The quotient

The roots give points $[x:1-x:a]$ on $F:X^{13}+Y^{13}+Z^{13}=0$. They are distinct by Theorem 1.3(a) of the source paper. None is fixed by reflection $x\mapsto1-x$ since that would give $a^{13}=-2^{-12}$. If the six pairs are not Galois transitive, take a smallest orbit of pairs. Otherwise, if $K$ factors, there must be two orbits of six roots exchanged by reflection, since each orbit maps onto all pairs. Thus it suffices to exclude a rational root divisor $D$ of one of these types.

* It is reflection invariant of degree 2, 4 or 6.
* It has degree 6 and its reflection is its complement.

Here a rational divisor means a Galois-stable multiset. Consider the smooth projective model $C$ and map $q:F\to C$ given by
$$
 C:\ v^{13}=t^3(1-t),\qquad t=-X^{13}/Z^{13},\quad v=X^3Y/Z^4.
$$
This is the quotient by $(X,Y,Z)\mapsto(\zeta X,\zeta^{-3}Y,Z)$ for a primitive thirteenth root $\zeta$. The cyclic permutation $\rho(X,Y,Z)=(Y,Z,X)$ normalizes the group and induces an automorphism of $C$, also denoted $\rho$. The map $t$ is totally ramified at $0,1,\infty$ and unramified elsewhere. Denote the three points by $A,B,O$. Riemann–Hurwitz gives genus six. There is good reduction away from 13 by the tame cyclic model with three disjoint branch sections (equivalently take the free quotient of the smooth Fermat curve).

For $J=\operatorname{Jac}(C)$, Tzermias records $\operatorname{rank}J(\mathbb Q)=1$ by Faddeev and Gross–Rohrlich, in the model $v^{13}=t^3(1-t)$. Hence $\rho$ acts trivially on $J(\mathbb Q)\otimes\mathbb Q$, since its order divides three. Also
$$
 J(\mathbb Q)_{\rm tors}=\langle [A-O]\rangle\simeq\mathbb Z/13.
$$
Here are independent checks of the torsion bound. The function $t$ gives the order dividing 13, and the class is nonzero by positive genus. Over $\mathbb F_{41^r}$ for $1\le r\le 11$, the thirteenth power map is bijective since 41 has order 12 modulo 13. Thus the zeta numerator at 41 is $1+41^6 T^{12}$ by point counts and the functional equation. At 3 the same bijectivity holds for $r\le6$ except at 3 and 6. Direct counts at these two degrees give 55 and 913 points including infinity. Hence the zeta numerator is
$$
 1+9T^3+71T^6+243T^9+729T^{12}.
$$
The orders of the finite Jacobians, obtained by setting $T=1$, have gcd $\gcd(1+41^6,1053)=13$. The first is prime to 3 and the second prime to 41. Injectivity on prime-to-residue-characteristic torsion gives the bound.

In particular, for **any** rational divisor $D$ on $F$,
$$
 [\rho q_*D-q_*D]\in\langle[A-O]\rangle. \tag{1}
$$
Indeed subtract $\deg(D)O$ before applying $\rho-1$ and note that cusp differences are torsion by the functions $t,1-t$.

## 2. The finite test

Suppose $a$ is integral at 41. Since the leading coefficient of $K$ is 13, all roots are integral there. Reduce the monic polynomial of $D$ modulo 41 to a monic factor $h$ of $K/13$. Enumerate factors including multiplicities, keeping $h(1-x)=h(x)$ in degrees 2, 4, 6 or $h(1-x)h(x)=K/13$ in degree 6. At $a=0$ modulo 41 there are no such factors. At other residues (1) reduces to the same condition over the finite field.

The following gives the details of the linear algebra in the checker. Remove $x=0,1$ and their rotations from the two divisors, as they only change a cusp difference. On the remaining support write $P=q_*D$, $Q=\rho P$. Compute each as a graph
$$
 P:(g(t)=0,\ v=V(t)),\qquad Q:(l(t)=0,\ v=W(t)).
$$
For each graph, in the algebra of the remaining factor of degree $r$, substitute either $(x,1-x,a)$ or its cyclic permutation. Check that $1,t,\ldots,t^{r-1}$ form a basis and express $t^r,v$ in it. This deals with multiple roots as well, since $t$ is unramified off the cusps. Cancel the common part by dividing both polynomials by their gcd, checking that $V,W$ agree modulo that gcd. Now $g,l$ are coprime of equal degree $d$. If $d=0$ the test passes.

Otherwise test whether some $0\le k<13$ permits a function with divisor
$$
 Q-P+k(A-O).
$$
Write such a function as
$$
 \frac{1}{g(t)}\sum_{j=0}^{12} w_j P_j(t),\qquad
 w_j=v^j t^{b_j},\quad b_j=\left\lceil\frac{k-3j}{13}\right\rceil,
 \quad \deg P_j\le d+\left\lfloor\frac{k-4j}{13}\right\rfloor-b_j.
$$
Indeed multiplication by $g$ removes all poles off infinity. Project onto the characters of $v\mapsto\zeta v$ over the algebraic closure. Each component is $v^j$ times a rational function of $t$, with order at least $k$ at $A$ and at least $-13d-k$ at $O$. The orders of $v$ at $A,B,O$ are $3,1,-4$, so a coefficient has no other finite pole, including at 1. This gives precisely the displayed bounds.

Over $g=0$ the numerator must vanish along all twelve other branches, to the multiplicities in $g$. Thus
$$
 t^{b_j}V^j P_j\equiv R_0\pmod g\quad(0\le j\le12)
$$
for a single polynomial $R_0$ of degree below $d$. This follows by the discrete Fourier transform on the thirteen branches $\zeta^i V$ over the quotient ring, valid also at repeated roots because 13 and $V$ are units. Conversely these congruences give all required cancellations. The degree bounds are $d-2,d-1$ or $d$, with $d$ occurring only for $j=k=0$. Thus the unknowns are the $d$ coefficients of $R_0$ and, if $k=0$, one extra coefficient of $g$ in $P_0$. Impose the degree bounds and
$$
 \sum_{j=0}^{12} t^{b_j}W^j P_j\equiv0\pmod l .
$$
A nonzero solution is necessary. The checker tests matrix ranks by two implementations over the prime field.

There are 178 candidate factors, including 50 giving a reflected product. Exactly six survive, all at $a\equiv-1$, all reflection invariant and none giving a reflected product. Put
$$
 U=x(x-1),\qquad G=x^2-x+1,\qquad
 R=x^6-3x^5+8x^4-11x^3+8x^2-3x+1.
$$
The survivors are $U,G,G^2,UG,UG^2,R$. The checker repeats the test at 59 as a cross-check, with 266 candidates and the same list. Only 41 is needed.

## 3. The local vanishing condition

For positive $i+j+k=13$ (all three indices positive) write the usual holomorphic plane-curve differential
$$
 \Omega_{ijk}=X^{i-1}Y^{j-1}Z^{k-1}\frac{Y\,dZ-Z\,dY}{X^{12}} .
$$
The fractional expression is unchanged by cyclic rotation on $F$, using its equation and differential. If $i-3j\equiv0\pmod{13}$, the form descends through $q$ by invariance. We use the triples in the two cyclic orbits
$$
 (3,1,9),\ (1,9,3),\ (9,3,1)
 \qquad\text{and}\qquad
 (6,2,5),\ (2,5,6),\ (5,6,2).
$$

Let $D_0$ be a rational divisor whose points match those of $D$ in the same 41-adic residue disks, counting multiplicity. Integrate each form locally from each matching base point to the corresponding point of $D$ and sum. **The three sums in each orbit must be equal.** Indeed the sums pair the Jacobian logarithm of $q_*(D-D_0)$ with the descended forms. By (1) its difference from its rotation is torsion and has zero logarithm. Equivalently, the local primitive on each disk is the formal group logarithm pulled back by the Abel map based at the disk center. This remains valid over a finite extension containing the points. We use $v_{41}(41)=1$. Integrating an integral power series costs at most $v_{41}(n)$ at degree $n$.

## 4. Parameters reducing to minus one

Put $\lambda=-1-a^{13}$, nonzero of valuation $e\ge1$, and $f=x^{13}+(1-x)^{13}-1=13UG^2R$. We have $f(x)=\lambda$. The factors $U,G,R$ are pairwise coprime and squarefree modulo 41. Replace a divisor reducing to $R$ by its rational complement reducing to $UG^2$. It is enough to handle the other five cases.

Use the centers at $a=-1$, with $x=0,1$ for $U$ and $x=\beta,1-\beta$ for $G$, where $G(\beta)=0$. They give rational divisors with the prescribed multiplicities. On each disk take $x$ as coordinate, solving analytically for $Z$ near $-1$ with $X=x,Y=1-x$. The form becomes
$$
 -x^{i-1}(1-x)^{j-1}Z^{k-13}\,dx .
$$
Write $c(x)$ for that coefficient with $Z=-1$. At each double center the actual coefficient and its derivative agree with $c,c'$ since $Z'=0$ there.

For $U$ the sum of primitives has linear term $\lambda\sum_{r=0,1}c(r)/f'(r)$. For $G^2$ both branches occur at each double center $r$. Write $x=r+u$. Then
$$
 f(r+u)=A u^2+B_r u^3+O(u^4),\qquad A=78,\quad B_r=286-572r.
$$
With $s^2=\lambda/A$ the branches are $u=\pm s-B_r s^2/(2A)+O(s^3)$. Summing the two primitives gives the coefficient $c'(r)/A-B_r c(r)/A^2$ of $\lambda$. For a single copy of $G$ the displacements at the two centers are $u,-u$ by reflection. The leading term is $(c(\beta)-c(1-\beta))u$.

| Triple | $U$ coefficient of $\lambda$ | $G^2$ coefficient of $\lambda$ | $G$ coefficient of $u$ |
|---|---|---|---|
| $(3,1,9)$ | $-1/13$ | $3/26$ | $1-2\beta$ |
| $(9,3,1)$ | $0$ | $-1/13$ | $0$ |

These expansions have strictly higher valuation in the remainders. The inverse series for a simple root and for $u$ in $\pm s$ have integral coefficients since $f'(r)$ in the simple case and $2A$ in the double case are units. At double centers $v_{41}(u)=e/2$ and $ne/2-v_{41}(n)>e$ for $n\ge3$. The analogous simple-root bound holds for $n\ge2$ with valuation $e$.

Thus for $U,G^2,UG^2$ the two coefficients differ by a unit modulo 41, even after adding the two columns for $UG^2$. For $G,UG$ the difference already has valuation $e/2$, since $(1-2\beta)^2=-3$. This contradicts the required equality in every case.

## 5. Parameters with a pole at 41

Suppose $v_{41}(a)=-b<0$. The line $X+Y=Z/a$ reduces to $X+Y=0$, so every point reduces to $[1:-1:0]$. Use that cusp with multiplicity $\deg D$ as $D_0$. Set $X=1,Z=z,Y=-H$, where $H=(1+z^{13})^{1/13}$ is the branch with constant term one. The line equation gives
$$
 s^{12}=-13/a,\qquad
 s=z\left(13(H-1)/z^{13}\right)^{1/12}
   =z(1-z^{13}/26+O(z^{26})).
$$
The power series and its inverse have integral coefficients at 41. The twelve roots correspond to $s=\xi s_0$ for $\xi\in\mu_{12}$ and one fixed twelfth root $s_0$ of $-13/a$. Write $w=v_{41}(s_0)=b/12$.

Here $\Omega_{ijk}=(-1)^j z^{k-1}H^{j-13}\,dz$. Its primitive from the cusp in the $s$-coordinate starts with
$$
 (-1)^j\left(\frac{s^k}{k}+\frac{j-i}{26(k+13)}s^{k+13}+\cdots\right).
$$
Indeed $z=s(1+s^{13}/26+O(s^{26}))$ and $1/26+(j-13)/(13(k+13))=(j-i)/(26(k+13))$. Only exponents $k+13r$ occur, since the inverse is $s$ times a series in $s^{13}$. Every term of degree $n>16$ has valuation greater than $16w$. For $17\le n<41$ this is immediate. For $v_{41}(n)=r\ge1$ use $n\ge41^r>16+12r$.

Let $I\subset\mu_{12}$ be the subset of size 2, 4 or 6 corresponding to $D$ and put $S_n=\sum_{\xi\in I}\xi^n$. Every nonzero $S_n$ is a 41-adic unit. Its absolute norm in $\mathbb Q(\mu_{12})$ is at most $6^4$, whereas divisibility by a prime above 41 would force divisibility of the norm by $41^2>6^4$ since the residue degree is two.

If any $S_k$ for $k\in\{1,2,3,5,6,9\}$ is nonzero, choose the smallest such $k$ within its cyclic triple of indices. The corresponding sum of primitives has valuation $kw$, strictly smaller than both others in that orbit, whose first nonzero powers have larger degree. This is impossible. Otherwise $S_4\ne0$ by Newton's identities, since the first $|I|$ power sums cannot all vanish for nonzero elements. In the first orbit the form with $k=3$ now has first nonzero term at degree 16 since $S_{16}=S_4$ and $j-i=8$. The form with $k=1$ has both $S_1=S_{14}=0$ and the form with $k=9$ has $S_9=0$. Their sums have valuation greater than $16w$, again a contradiction.

This exhausts all parameters, proving the theorem.

## Scope and review

The finite certificate uses no height bound on $a$. The rank input, passage from (1) to the linear systems, and the local logarithm argument are written mathematics. The [Lean checks](Thirteen.lean) address selected identities only. Independent review and priority confirmation are pending.
