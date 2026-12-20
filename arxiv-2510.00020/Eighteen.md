# Exponent 18 via the Picard curve at two

**Theorem.** For rational $a\notin\{0,1,-1\}$, $K=x^{18}+(1-x)^{18}+a^{18}$ is irreducible over $\mathbb Q$.

We use the rank bound and local expansions of [Ninth.md, §§2–4](Ninth.md). The extra ingredient is a three-point cancellation at $a=1$ and a uniform estimate in the parameter $a^2-1$. For the exact arithmetic run [eighteen.py](eighteen.py) with Python 3 and SymPy.

## 1. Three possible local divisors

Write $v=v_2$ with $v(2)=1$. If $v(a)=-b<0$, the Newton polygon of $K$ has a single edge from $(0,-18b)$ to $(18,1)$, since the intermediate coefficients are integral and the line is negative at 17. Its slope has denominator 18. Hence $K$ is irreducible already over $\mathbb Q_2$.

Suppose $a$ integral at two. There are nine distinct reflected pairs of roots by positivity and [the source paper, Theorem 1.3(a)](https://arxiv.org/pdf/2510.00020). A split across a transitive set of pairs would require odd-degree factors, impossible since there are no real roots. Thus reducibility would give a rational factor of degree at most four of the folded polynomial in $u=x(1-x)$
$$
 f=B^3-3u^6B+a^{18},\qquad B=1-6u+9u^2-2u^3=x^6+(1-x)^6.
$$

The two highest coefficients of $f$ are $-2,81$. The reversed polynomial has a simple root at zero modulo two and lifts to a root of valuation one, giving one root $P$ of $f$ of valuation $-1$. The other eight roots are integral. The following table uses monic polynomials $h,g$ lifted as written. The second column gives the reduction of $f$, and the last two columns give remainders modulo four.

| $a$ | $f\bmod2$ | $h$ | $g$ | $f\bmod h$ | $f\bmod g$ |
|---|---|---|---|---|---|
| even | $(hg)^2$ | $u+1$ | $u^3+u^2+1$ | $2$ | $2u^2$ |
| odd | $(hg)^2$ | $u$ | $u^3+u+1$ | $2$ | $2u^2+2$ |

The cubics are irreducible modulo two. At the unramified lift of each root of $h$ or $g$ given by that polynomial the value of $f$ has valuation one, the linear coefficient vanishes modulo two and the quadratic coefficient is a unit. Thus each disk contains a ramified pair at displacement of valuation $1/2$. The six roots above $g$ form one local orbit since each has residue degree divisible by three and even ramification index. The pair above $h$ is one local orbit $T$. A rational factor of degree at most four must therefore select $P$, $T$ or $P+T$.

## 2. The logarithm constraint

Send a folded root to
$$
 C:\quad 3Y^3=X^4-X,\qquad X=-a^6/B,\quad Y=a^2u^2/B .
$$
This follows immediately from $f=0$, and $B$ cannot vanish. Sum the resulting points with multiplicities, subtracting the same number of copies of the point at infinity $O$. We use $P,T$ also for the resulting divisor classes.

By the descent in [Ninth.md](Ninth.md), $\operatorname{Jac}(C)(\mathbb Q)$ has rank one. For $\eta_0=dX/Y^2$, $\eta_1=X\eta_0$, $\eta_2=Y\eta_0$, let $L$ be the corresponding 2-adic logarithm. All rational classes have logarithms proportional to the reference vector $L(D_0)$ of that proof. Computing a few more terms gives
$$
 L(D_0)\equiv(2,10,12)\pmod{16}. \tag{1}
$$
In particular, for a nonzero rational logarithm the first coordinate has strictly lower valuation than the third, and $L_1/L_0\equiv5\pmod8$.

At $O$ use $t=X/Y=-a^4/u^2$. The three primitives start with $-t^5/5,-3t^2/2,-3t$ and their remaining degrees are at least $14,11,10$ respectively with integral coefficients before integration. At $P$ the factor $B^2-3u^6$ has valuation $-6$ since $v(B)\ge-2$. Thus $v(B)=18v(a)+6$, and the image reduces to $O$. We have $v(t)=4v(a)+2$. This point alone violates (1) by comparing the first and third entries.

If $a$ is even, both members of $T$ have $u\equiv1$ in the residue field, so $B$ is a nonunit, $v(B)=18v(a)$ and they too reduce to $O$. Write $w=4v(a)\ge4$. Their two values of $t$ have valuation $w$ and sum of valuation $w+1$. Indeed $u_1+u_2$ is even and $u_1u_2$ is odd, so $u_1^{-2}+u_2^{-2}$ is twice a unit. The optional $P$ contributes only in valuation $w+2$ or higher to the third coordinate. Hence for $T$ and $P+T$ the third entry has valuation $w+1$, while the first has valuation at least $5w$. These estimates follow termwise since integrating in degree $j$ costs at most $v(j)$. This excludes even $a$.

## 3. The odd parameter disk

For $a$ odd put $b=a^2-1\in8\mathbb Z_2$. The two roots of $T$ have valuation $1/2$, so $B$ is a unit and their images reduce to $(1,0)$ with $v(Y)=1$. This center differs from $O$ by torsion. Let $V(b)=L(T)$ and $W(b)=L(P+T)$, computed by local integration. These vectors depend only on $b$.

We first prove $W(0)=0$ exactly. At $a=1$ represent the roots by $[x:1-x:-1]$ on the degree-18 Fermat curve. The minus sign puts the points on the permutation-invariant line $X+Y+Z=0$ and leaves all squared coordinates unchanged. The six roots represented by $P+T$ are exactly those reducing to a point with a zero coordinate. They reduce to the three permutations of $[0:1:1]$ in characteristic two. The other twelve lie over $g$ and have all coordinates nonzero on reduction. Thus the selected set is stable under coordinate permutations. A transposition fixing a projective point would give a zero coordinate or two equal coordinates. The latter would give $[1:1:-2]$ up to permutation, which fails the Fermat equation. An order-three stabilizer would force the coordinates proportional to $1,\omega,\omega^2$ with $\omega^3=1$, impossible for exponent 18. The selected set is therefore a single orbit of size six.

Write $U,V_*,W_*$ for the three squared coordinates of one such point. With $S=U^3+V_*^3+W_*^3$ and $M=UV_*W_*$ the three Picard images are given by cycling the formula
$$
 X=-W_*^3/(U^3+V_*^3),\qquad Y=M/(U^3+V_*^3).
$$
Here $S\ne0$ since otherwise the sum of the cubes of $U^3,V_*^3,W_*^3$ would be $3M^3\ne0$. The three sixth powers of the original coordinates are distinct. Otherwise by permutation and normalization there would be a common root of $x^6-1$ and $K$ at $a=1$, ruled out by the polynomial gcd. Hence these three distinct points and $(1,0)$ lie on $SY=M(1-X)$. This line cuts out a hyperplane section, linearly equivalent to $4O$ by the line at infinity. Since $(1,0)-O$ is torsion, the sum of the three image classes is torsion, proving $W(0)=0$.

## 4. Why two evaluations control the entire disk

Both $V$ and $W$ have power series in $b$ with the coefficient of degree $h\ge1$ of valuation at least $-\lfloor\log_2 h\rfloor$. To see this, over the complete local ring $R=\mathbb Z_2[[b]]$ the quadratic factor for $T$ lifts uniquely from $u^2$ modulo $(2,b)$ by coprime factor lifting (or Weierstrass preparation at $u=0$). Its root algebra is free of rank two. There $u^2\in(2,b)$, $B$ is a unit, and $Y\in(2,b)$. For $P$ the reversed simple root lifts in $R$ and $t\in(2,b)$. In the local primitive a term of degree $j$ therefore contributes to degree $h$ in $b$ with valuation at least
$$
 \max(0,j-h)-v(j)\ge-\lfloor\log_2 h\rfloor.
$$
This remains true after tracing the quadratic algebra. The bound tends to infinity for fixed $h$ as $j$ grows, justifying the expansion.

The certificate gives
$$
 V(0)\equiv(0,0,4)\pmod8.
$$
Thus for all $b\in8\mathbb Z_2$, $V(b)$ has this same reduction, contradicting (1) if $T$ is rational.

Since $W(0)=0$, write $W(b)/b=C_1+C_2b+\cdots$. All terms coming from degree $h\ge3$ of $W$ vanish modulo 16 here, since $3(h-1)-\lfloor\log_2 h\rfloor\ge4$. For the first two entries the checker gives
$$
 (W_0(b),W_1(b))/b\equiv(10,10)\pmod{16}
 \quad\text{at } b=8,48 \quad(a=3,7).
$$
The difference $48-8=40$ generates $8\mathbb Z_2$. The affine expression thus has that same reduction throughout $8\mathbb Z_2$. For $b\ne0$ this forces $W_1/W_0\equiv1\pmod8$, contradicting (1). This closes the last case.

## 5. Reproducing the finite precision values

The checker Hensel lifts the reversed root and the quadratic factor modulo $2^{16}$. For the latter it computes $Y$ in the quadratic algebra and uses the trace and norm recurrence for its power sums. For (1) it lifts the even root of $X^3+6X^2+9X+8$, computes $Y=2(X+1)/(X+3)$, and subtracts its powers from the power sums of the three roots of $Y^3-6Y^2+6Y-4$. At $(0,0)$ and $(1,0)$ it solves $X^4-X=3Y^3$ through degree 20 in $Y^3$ and integrates the three resulting series. The first omitted primitive degree is at least 61. All ordinates have valuation at least $1/2$, so $j/2-v(j)>16$ for $j\ge61$. The retained denominators lose at most five bits. At $O$ only leading terms are needed since $v(t)\ge2$. These margins allow the division by $b$ at the two displayed samples, costing at most four additional bits.

The proof relies on the earlier Picard descent. The local and geometric arguments are written mathematics pending independent review.
