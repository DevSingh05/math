# Galois groups and irreducibility for the Karapetyan–Hambardzumyan polynomials

Put $K_{a,n}(X)=X^n+(1-X)^n+a^n$, where $n\ge2$. Question 1.2 asks whether this polynomial is irreducible over $\mathbb Q$ for every rational $a\notin\{0,1,-1\}$. This is the parameter question in the paper associated with Left to Solve's arXiv 2510.00020 entry. The merged Lean target there concerns the related Mirimanoff conjecture. [Question 1.2 and Theorem 1.3](https://arxiv.org/pdf/2510.00020) · [Question 1.2 submission](https://github.com/lefttosolve2/open-math-agents/pull/71946) · [Merged statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/arxiv-2510.00020.lean)

**Theorem A.** For each fixed $n\ge5$ and each fixed number field $k$, all but finitely many $a\in k$ give the full group
$$
 \operatorname{Gal}(K_{a,n}/k)=C_2\wr S_{\lfloor n/2\rfloor}
$$
in its action on $2\lfloor n/2\rfloor$ letters. In particular only finitely many $a\in k$ can give a reducible polynomial. The exceptional set may depend on both $k$ and $n$. The proof is ineffective.

**Theorem B.** For every rational $a\notin\{0,1,-1\}$, Question 1.2 has an affirmative answer for
$$
 2\le n\le21,\qquad n\in\{26,39\}.
$$
For $n=9$, the [rank-one Picard curve argument](Ninth.md) excludes the final quadratic factorization left by Section 6. It proves this case without using the numerical denominator bound of Section 7. For $n=12$, the [cubic-section proof](Twelve.md) uses the twisted quartic again, with a resultant and a determinant to exclude the two remaining factor degrees. For $n=13$, the [cyclic quotient proof](Thirteen.md) uses a genus-six Jacobian, a sieve at 41 and two local integration arguments. The [power-map proof](Powers.md) treats 14 and 21 on the Fermat septic and 15 on the Fermat quintic. For $n=16$, [ramification at two](Sixteen.md) forces a factor of degree at least twelve, and a quartic pencil excludes a small complement. The [checker](sixteen.py) verifies the Newton polygon data and both resultant tests. The smallest remaining exponent here is 22.

For $n=26$, [squaring onto the degree-13 curve](TwentySix.md) reuses the cyclic quotient. The [exact checker](double13.py) tests 124 possible factors up to sign of the parameter, with two independent trace calculations for each of the six survivors.

For $n=39$, [cubing onto the same curve](ThirtyNine.md) handles odd-degree reflected factors as well. The [checker](triple13.py) treats 316 finite-residue candidates, including 44 reflected products. The four remaining candidates lie over zero and minus one modulo 41. A separate argument covers the parameter at infinity.

For $n=17$ a [Frey curve and level lowering](Seventeen.md) exclude a product of two reflected octics. [Coleman integration at 67](Folded17.md) excludes all small factors of the folded octic, using the known rank of a genus-eight quotient. The [modular checker](seventeen.py) verifies the local reductions, model and trace computations. The [integration checker](coleman17.py) compares two Frobenius lifts and tests all 326 unit candidates and 162 candidates over zero.

For $n=18$ the [Picard curve at two](Eighteen.md) gives three possible local divisors. A collinear triple at $a=1$ and a uniform estimate on the odd parameter disk exclude the last one. The [checker](eighteen.py) verifies the factor data and the logarithm congruences.

For $n=19$ the [Hurwitz–Klein quotient](Nineteen.md) gives a cyclic symmetry with a rank-one Jacobian. Its [checker](nineteen.py) treats 334 reductions at 59, including 62 reflected products. Both new checkers use finite-field helpers from [local13.py](local13.py).

For $n=20$ a [two-prime sieve on the quintic](Twenty.md) gives disjoint possible factor degrees at 43 and 47. The [checker](twenty.py) includes unit, zero and pole cases at both primes.

Theorem A uses the general specialization method of passing to quotient curves and bounding their genera. The main family-specific ingredients are the full generic wreath product and the fact that zero is a regular value. Theorem B uses published arithmetic classifications of points on Fermat curves. In particular the degree-eight argument uses the rational divisor classes of the twisted Fermat quartic.

## 1. A power substitution and all the quotient curves

Let $f\in k[X]$ be a nonconstant polynomial over a number field. Suppose zero is a regular value and the geometric and arithmetic Galois groups of $f(X)-T$ coincide, say with group $G$. For any $b\in k^\times$ and $e\ge5$, all but finitely many specializations $f(X)-b a^e$ have Galois group $G$ over $k$.

To see this, take the smooth projective splitting cover over the $T$-line. Over $\bar k$ it is unramified at zero, since all roots there are simple. The power cover $T=bA^e$ is cyclic over $\bar k$ and totally ramified at zero, as is every nontrivial intermediate cover. The two Galois extensions are therefore linearly disjoint over $\bar k(T)$. After pullback the geometric group is still $G$. The arithmetic group lies in the original arithmetic group and contains the geometric group, so it too is $G$.

For a proper subgroup $H<G$, write $D=[G:H]\ge2$. On the original degree-$D$ quotient, Riemann–Hurwitz gives total ramification at least $2D-2$. At most $D-1$ lies at infinity and none at zero. The nonzero finite branch values each have $e$ distinct, unramified preimages on the power line. The pulled-back degree-$D$ quotient is geometrically connected by disjointness, and has genus $g$ satisfying
$$
 2g-2\ge -2D+e(D-1)\ge e-4>0 .
$$
We can ignore any further ramification over infinity. [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)

Outside the branch values a specialization with smaller group fixes a coset in some $G/H$: label the fiber of the Galois cover and take $H$ containing its Galois image. Thus there is a $k$-point on that quotient above the parameter. Faltings's theorem gives finitely many such points for each quotient, and the finite group has finitely many subgroups. This proves the assertion, including the finitely many branch parameters as potential exceptions. [Specialization via quotients](https://www.math.brown.edu/ivogt/IsolatedAndParameterizedPointsOnCurves.pdf) · [Faltings and exceptional specializations, Müller §4.5](https://www.numdam.org/item/10.5802/aif.1907.pdf)

## 2. The generic group

Take $f(X)=X^n+(1-X)^n$ and $m=\lfloor n/2\rfloor$. It has degree $2m$ and is a polynomial of degree $m$ in $(2X-1)^2$. The involution $X\mapsto1-X$ partitions a generic fiber into $m$ pairs. Both Galois groups preserve the pairs and hence lie in $C_2\wr S_m$.

The critical points satisfy
$$
 X=\frac{\zeta}{1+\zeta},\qquad \zeta^{n-1}=1,\quad \zeta\ne-1.
$$
They are simple zeros of the derivative by this invertible change of coordinate. Their critical values are $(1+\zeta)^{1-n}$, all nonzero. Two such values can agree only if $|1+\zeta|=|1+\xi|$, hence $\xi=\zeta$ or $\zeta^{-1}$. Conversely inverse roots give equal values. Thus the central critical point $1/2$ is the only critical point above its critical value, and all other collisions consist of two reflected simple critical points.

In complex monodromy the loop at the central value flips one pair. Each other finite branch loop swaps two pairs on the induced set of pairs, since the squaring map in the folded coordinate is locally unramified there and the folded polynomial has a simple critical point. The finite branch loops generate the monodromy group because the loop about infinity is determined by their product. The action on pairs is transitive by connectedness, and is generated by transpositions, hence is $S_m$ by the connected transposition graph. Conjugating the central flip supplies every individual pair flip. These generate the full kernel $C_2^m$, proving that the geometric and arithmetic groups both equal the full wreath product. Apply Section 1 with $b=-1$ and $e=n$. This proves Theorem A.

## 3. Previously classified low-degree points

For a root $x$ the point $[x:1-x:a]$ lies on the plane curve $X^n+Y^n+Z^n=0$ and has field of definition $\mathbb Q(x)$, since $X+Y=1$ in this normalization. None of the coordinates can vanish for the allowed parameters. If the polynomial is reducible there is a root of degree at most half its degree. For even $n$ it has no real roots, so every irreducible factor has even degree.

For $n=2$ positivity suffices. For $n=3$ a rational root would contradict Fermat's theorem for cubes. For $n=5,7,11$, Gross and Rohrlich's classification as summarized by Tzermias places every point of degree at most $(n-1)/2$ on $X+Y+Z=0$. This would give $a=-1$. [Tzermias, introduction](https://www.impan.pl/shop/en/publication/transaction/download/product/83103)

Write $\omega$ for a primitive cube root of unity. Ishitsuka, Ito and Ohshita classify all quadratic points of $C:X^4+Y^4+Z^4=0$. In the normalization $Z=1$ the possibilities are $(\pm\omega,\pm\omega^2)$ and their swaps, with independent signs. For $n=4$, a quadratic root therefore gives $1/a=\pm\omega\pm\omega^2$. Rationality forces equal signs, hence $a=\pm1$. [Ishitsuka–Ito–Ohshita, Theorem 1.4](https://arxiv.org/pdf/2107.05902)

For $n=8,10$ consider instead
$$
 [X:Y:Z]=[x^2:(1-x)^2:a^2].
$$
Its field is still $\mathbb Q(x)$ since $(X-Y)/Z=(2x-1)/a^2$. A quadratic root for $n=8$ would give a quadratic point on $C$. For $n=10$ it would give one of the two nontrivial quadratic points $[\omega:\omega^2:1]$ or its swap on the Fermat quintic. In either case the field is $\mathbb Q(\omega)$. Both $\omega$ and $\omega^2$ are squares there, while their negatives are not, since $i\notin\mathbb Q(\omega)$. Taking the two square roots again gives $1/a=\pm\omega\pm\omega^2$, impossible. [Quadratic and quartic points on the quintic, Kraus, introduction and Theorem 1.1](https://www.numdam.org/item/10.5802/ambp.374.pdf)

For $n=10$ a degree-four root would give a quartic point on the Fermat quintic. By Klassen and Tzermias, as stated in Kraus's Theorem 1.1, this point lies on a rational line. But $x^2,(1-x)^2,a^2$ are linearly independent over $\mathbb Q$ for $x$ of degree four: any relation gives a polynomial of degree at most two vanishing at $x$, and comparing its coefficients makes the relation zero. This settles $n=10$.

## 4. The conic obstruction for exponent eight

Only a decomposition into two quartic factors remains possible. The roots are distinct by the source paper's Theorem 1.3(a). Their eight images on $C$ all lie on the conic
$$
 B_a=(a^2(X+Y)-Z)^2-4a^4XY=0.
$$
This is a smooth conic since its symmetric matrix has determinant $-4a^8$. The images are distinct by the recovery formula for $x$. By Bézout they constitute the entire intersection divisor. Two quartic factors would therefore split the intersection into two effective rational degree-four divisors $D,E$.

Let $H$ be the line class, also the canonical class on the smooth plane quartic. Write $L_i$ for the four lines $X+Y+Z$, $-X+Y+Z$, $X-Y+Z$, $X+Y-Z$ up to nonzero multiples, and let $2D_i$ be their respective divisors on $C$. These are the four rational bitangents and their degree-two contact divisors. By Theorem 1.1(1) of Ishitsuka, Ito and Ohshita, the group of degree-zero classes of rational divisors on $C$ has order four, with the three nonzero elements $[D_i-D_0]$, $1\le i\le3$. We use their Picard **group** calculation here. Their Jacobian has additional rational points. [Source, Theorem 1.1 and Lemma 2.1](https://arxiv.org/pdf/2107.05902)

If $D\sim H$, it is cut by a line, contradicting the linear independence argument of Section 3. Otherwise $D\sim D_0+D_i$ for some $i\ne0$. As $D+E\sim2H$ and the difference class has order two, $E\sim D$ as well. Let $j,k$ be the remaining indices. With $S=X^2+Y^2+Z^2$ the identity
$$
 S^2-L_0L_1L_2L_3=2(X^4+Y^4+Z^4)
$$
gives $\operatorname{div}_C(S)=\sum_i D_i$. Hence $D_j+D_k\sim D_0+D_i$. These two different effective divisors give a basis of the pencil: Riemann–Roch gives $h^0(D)=2$ since $H-D$ is a nontrivial degree-zero class.

More explicitly, choose sections $u,v$ of the same line bundle with divisors $D_0+D_i$ and $D_j+D_k$. Under an identification of its square with $\mathcal O_C(2)$, the sections $u^2,uv,v^2$ are proportional to the restrictions of $L_0L_i,S,L_jL_k$, respectively, by equality of their divisors. The product of the sections cutting $D$ and $E$ is proportional to $B_a|_C$. It follows that
$$
 B_a\in\operatorname{span}\{L_0L_i,S,L_jL_k\},
$$
since no nonzero quadratic polynomial vanishes identically on $C$. For each of the three pairings the span permits only one of the mixed monomials $XY,XZ,YZ$. But $B_a$ has coefficients $-2a^4,-2a^2,-2a^2$ at these monomials, all nonzero. This contradiction settles $n=8$.

## 5. The sextic

Write $u=x(1-x)$. The folded cubic is
$$
 (1-2u)^3-3u^2(1-2u)+a^6=0.
$$
Reducibility of the sextic would imply a quadratic root, so the cubic has a root of degree at most two and therefore has a rational root $u$ (possibly a different root). Neither $u=0$ nor $2u=1$ is possible. Now
$$
 X=-3a^2/(2u-1),\qquad Y=9u/(2u-1)
$$
satisfy $Y^2=X^3+27$. This is curve 144.a4, of rank zero with torsion group of order two. Its only affine rational point is $(-3,0)$, contradicting $u\ne0$. [LMFDB, class 144.a and coefficients of 144.a4](https://www.lmfdb.org/EllipticCurve/Q/144/a/)

## 6. Reduction at exponent nine

With the same $u$ the folded equation is
$$
 9u^4-30u^3+27u^2-9u+1+a^9=0.                                         \tag{1}
$$
A rational root would give a point of degree at most two on the Fermat curve of exponent nine, excluded by Aigner's theorem and the rational case of Fermat's last theorem. [Aigner's result recalled by Nguyen](https://www.researchgate.net/profile/Nguyen-Xuan-Tho/publication/374783691_AN_EXTENSION_OF_AIGNERS_THEOREM/links/65549e93b1398a779d8f5c25/An-extension-of-Aigners-theorem.pdf)

If (1) is irreducible, the only possible proper factor degrees of $K_{a,9}$ are four and four: any root generates a field containing its degree-four folded field. A degree-four root would then generate precisely the folded field, so $1-4u=(2x-1)^2$ would be a square there. Taking the norm gives $(1+256a^9)/9$ square in $\mathbb Q$, by evaluation of (1) at $1/4$. If $v^2=1+256a^9$, then $X=4a^3,Y=(v-1)/2$ satisfy $Y^2+Y=X^3$. Curve 27.a4 has rank zero and torsion order three. Its two affine points are $(0,0),(0,-1)$, contradicting $a\ne0$. [LMFDB, class 27.a and coefficients of 27.a4](https://www.lmfdb.org/EllipticCurve/Q/27/a/)

Thus reducibility is equivalent to (1) splitting into two rational quadratics. When $a$ is integral at 2, reduction modulo 2 gives $u^4+u^2+u+1+\bar a$, of factor degrees 1 and 3 for either residue. This excludes two quadratics by Gauss's lemma. For an arbitrary denominator prime $p$ with $v_p(a)=-b<0$, the Newton polygon of (1) has a single edge from $(0,-9b)$ to $(4,v_p(9))$. Indeed at abscissas 1, 2 and 3 the line is below zero even for $p=3,b=1$. Every root has valuation $-(9b+v_p(9))/4$. A rational quadratic factor forces twice this value to be integral by taking the valuation of its constant term in monic form. Hence $b$ is even at every denominator prime, proving the denominator assertion.

To state the remaining curve explicitly, translate $u=y+5/6$ and divide (1) by nine. A factorization must be $(y^2+ty+b)(y^2-ty+c)$, with $t\ne0$ since the linear coefficient is $-17/27$. Comparing coefficients gives $b+c=t^2-7/6$ and $t(c-b)=-17/27$. Substituting in the constant term and putting $z=3t$ shows that a counterexample for $n=9$ is equivalent to a rational point with $z\ne0$ and allowed $a$ on
$$
 36z^2 a^9=(z^3-3z^2-6z+17)(z^3+3z^2-6z-17).
$$
The reverse implication follows by solving the two linear conditions for $b,c$. The [Picard curve argument](Ninth.md) therefore also excludes all such rational points.

## 7. An independent preliminary obstruction at exponent nine

Write $z=U/V$ with coprime integers $U,V$ and $V>0$. Put
$$
 A=U^3-3U^2V-6UV^2+17V^3,\qquad B=U^3+3U^2V-6UV^2-17V^3.
$$
The equation in Section 6 is equivalent to
$$
 AB=36U^2V^4 a^9 .                                                       \tag{2}
$$
All factors are nonzero. We will use congruences of valuations modulo 9, so signs can always be absorbed into ninth powers.

* Both $A$ and $B$ are odd by primitivity. A prime dividing $V$ divides neither form. A prime dividing $U$ can divide either form only if it is 17. A common prime divisor away from $UV$ would divide $U^2-6V^2$ and $3U^2-17V^2$, which is impossible by subtraction.
* For each prime outside $2,3,17$ at most one of $U,V,A,B$ has positive valuation. Equation (2) makes that valuation a multiple of 9.
* At 2 exactly one of $U,V$ is even by (2). Its valuation is respectively 8 or 4 modulo 9, since $2+2v_2(U)+4v_2(V)\equiv0\pmod9$.
* At 3 the same alternatives apply if $3\mid UV$. Otherwise $U\equiv V$ or $-V\pmod3$. In the former case $A=(U-V)^3-9V^2(U-V)+9V^3$ has valuation exactly 2 and $B$ is a unit. In the latter case the roles reverse, by replacing $U$ by $-U$.
* At 17, if $17\nmid U$, all valuations are multiples of 9 by the same coprimality argument. If $17\mid U$, put $e=v_{17}(U)$. For $e>1$, both forms have valuation one, hence $e\equiv1\pmod9$. For $e=1$ at least one form has valuation one by their difference, and (2) forces the other valuation to be 1 modulo 9 as well.

This gives just $2\cdot4\cdot2=16$ choices of multipliers of ninth powers in $(U,V,A,B)$. The [integer verifier](nine.py) tests them modulo 19 and 109, including the cases where $U$ or $V$ vanishes in the residue field. The only surviving multiplier vectors are
$$
 (1,6^4,1,1),\qquad (17\cdot6^8,1,17,17).
$$

The first is impossible. In fact if $A$ is a cube, put
$$
 G=U^3-9U^2V+24UV^2-19V^3,\qquad H=U^2-5UV+7V^2.
$$
The identity $A^2+3G^2=4H^3$ gives
$$
 (A+G)^3+(A-G)^3=8AH^3.
$$
Since $H>0$, Fermat's theorem for cubes forces $A+G=0$ or $A-G=0$. In the first case $z^3-6z^2+9z-1=0$, which fails the rational root test. In the second, $A-G=6V(U-2V)(U-3V)$ gives $z=2$ or 3. Then $V=1$ and $B=-9$ or 19, neither a cube.

Consequently a counterexample must have
$$
 U=17\cdot6^8 c^9,\quad V=b^9,\quad A=17w^9,\quad B=17t^9,
 \qquad a=\frac{wt}{36c^2 b^4}.
$$
This last fraction is reduced. No prime of $V$ divides $AB$, and a prime of $U$ dividing $AB$ can only be 17. If $17\mid c$ both forms have valuation exactly one there. Also $2,3\mid U$ and neither divides $AB$.

For every prime $p\equiv1\pmod{18}$ below 10,001 the verifier tests the remaining case as follows. If $p\nmid V$ divide $U,V$ by $V$ and $A,B$ by $V^3$, preserving the ninth-power cosets. Test every nonzero possible $U/V$. If $p\mid V$, scale by a ninth power so the pair becomes $(17\cdot6^8,0)$. Whenever both searches fail, $p\mid U$ and hence $p\mid c$. The 31 primes so obtained are
$$
 \begin{gathered}
 19,37,109,127,163,181,271,307,487,613,739,829,883,919,937,1009,\\
 1153,1171,1549,1567,1621,1657,1747,1783,1801,1873,2053,2539,2791,2953,4483 .
 \end{gathered}
$$
Thus the reduced denominator is divisible by the square of six times their product. This square has 180 decimal digits. The projective boundary $U=0$ survives every such test. The separate rank and local integration proof closes the remaining case.

## Checks and scope

The separate [exponent 12 checker](twelve.py), [exponent 13 checker](local13.py) and [exponents 14, 15 and 21 checker](powers.py) use Python 3 and SymPy. The exponent 13 checker verifies the torsion bound, the sieves at 41 and 59 and the local coefficients. [Thirteen.lean](Thirteen.lean) checks seven identities and inequalities. The quintic checker computes all 18 possible divisor classes and tests the product spaces by exact rational linear algebra.

The [Lean file](Identities.lean) verifies the sextic algebra, the contact identity, the conic substitution, the mixed coefficients, and the final numerical genus inequality over the specified fields. The [symbolic checker](check.py) verifies the conic spans, the folded expressions and related identities, and the critical-value multiplicities by discriminants for $2\le n\le22$. Run it with Python 3 and SymPy. Run `python3 nine.py` for the exact residue sieve and the denominator bound. The cubic descent and resolvent expansion also have Lean checks. The monodromy, arithmetic geometry and specialization arguments are written proofs. The elliptic-curve steps use the published database ranks and torsion.

Prior work includes low-degree point results on Fermat curves and the general method of Faltings applied to exceptional specializations. These methods, and finiteness of low-degree points in existing settings, predate this note. I found no prior statement of the full wreath-product conclusion for this family or the exponent-eight conic obstruction in the sources checked. Independent review and priority confirmation are pending.
