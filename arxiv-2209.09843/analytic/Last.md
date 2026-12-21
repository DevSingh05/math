# The remaining five-weight list is impossible

Let $a$ be the real root of $a^3+a=1$. Suppose
$$
 A=U+aP,\qquad B=J+bQ+cR+dD+eS,
$$
where all capital letters on the right are nonempty binary masks, disjoint within each die. Both endpoint weights are one. We exclude the list
$$
 b=1-a,\qquad c=a^2-b,\qquad d=1-2a^2,\qquad e=2a^2-a.
$$
No assumption about the number of representations of a sum is needed. The proof uses exact integer certificates for four intervals of a ratio between label counts.

## 1. Quadratic scores on representation counts

Number the ten pair types from zero to nine in the order
$$
 UJ,UQ,UR,UD,US,PJ,PQ,PR,PD,PS.
$$
For a sum $n$, let $r(n)$ be the ten counts of representations by the corresponding types. For a difference $k$, use $m(k)$ in the same order. If the product $C=AB$ is binary, every nonempty sum has weight one. The checker enumerates all 123 nonnegative integer rows of weight one in the cubic field, by [the exact row routine](check_twofive.py). This routine bounds counts by the positive residual, optionally solving three independent columns by Cramer's rule, with rational sign checks in the cubic field. The row
$$
                   (0,1,0,0,0,1,0,0,0,0)
$$
must occur at the first fractional position by the usual endpoint comparison.

For an integer coefficient vector $c_*$ of length 65, write
$$
 F(m)=\sum_i l_i m_i+\sum_{i\le j}c_{ij}m_i m_j.
$$
The first ten entries are $l_i$, and the remaining 55 entries are $c_{ij}$ in lexicographic order, including the diagonal. Write $\Gamma F$ for the polynomial keeping the linear part and replacing each quadratic monomial $m_i m_j$ with
$$
 r_{5\lfloor i/5\rfloor+(j\bmod 5)}
 r_{5\lfloor j/5\rfloor+(i\bmod 5)}.
$$
Swapping the two second-die labels of an ordered pair of representations converts equal differences to equal sums, and conversely. Thus
$$
                \sum_k F(m(k))=\sum_n (\Gamma F)(r(n)). \tag{1}
$$

The possible difference rows are contained in the following three sets, where unspecified coordinates range over all nonnegative integers.
* Both $m_0=m_5=0$.
* $m_0=1$, $m_1=\cdots=m_5=0$.
* $m_5=1$, $m_0=\cdots=m_4=0$.

Indeed at most one pair can use a second-die unit. Two such pairs would cross to a sum receiving at least $2a>1$. When such a pair occurs, any other pair using a first-die unit would cross to a sum containing both a unit pair and another positive contribution.

## 2. Four interval certificates

Write
$$
 s=\frac{P(1)}{U(1)+P(1)},\qquad
 M_s(r)_j=(1-s)r_{5+j}-s r_j\quad (0\le j<5).
$$
Then $\sum_n M_s(r(n))=0$ since each column has the same ratio of total counts on the two first-die masks.

The [integer data](last.json) give two scores $F_0,F_1$ and two integer five-vectors $\lambda_0,\lambda_1$ on each of the intervals with endpoints
$$
                       0,\quad 3/10,\quad 6/10,\quad 9/10,\quad 1.
$$
For endpoints $u<v$ and $s=(1-t)u+tv$, $0\le t\le1$, interpolate $F=(1-t)F_0+tF_1$ and $\lambda=(1-t)\lambda_0+t\lambda_1$. The certificates verify two properties.

First, $F_0,F_1$ are nonnegative on all three sets of difference rows. Section 3 explains the verification on these unbounded sets.

Second, for every one of the 123 possible nonempty sum rows, each of
$$
\begin{aligned}
 (\Gamma F_0)(r)+\lambda_0\cdot M_u(r),\\
 (\Gamma F_0+\Gamma F_1)(r)+\lambda_0\cdot M_v(r)+\lambda_1\cdot M_u(r),\\
 (\Gamma F_1)(r)+\lambda_1\cdot M_v(r)
\end{aligned}
$$
is nonpositive. Each is strictly negative at the forced first fractional row. These three quantities are the coefficients of $(1-t)^2,t(1-t),t^2$ respectively in
$$
                       (\Gamma F)(r)+\lambda\cdot M_s(r).
$$
The checker multiplies these tests by ten to use integers only. Summing at the actual value of $s$ yields a strictly negative total for $\Gamma F$, contradicting (1).

## 3. Proof on all integer difference rows

Here is the exact finite method implemented in [integer_quad.py](integer_quad.py). Write
$$
                   2F(x)=x^{\mathsf T}H x+2 l^{\mathsf T}x
$$
with $H$ symmetric integral. The free coordinates of any of the three difference sets lie in $I=\{1,2,3,4,6,7,8,9\}$.

**Growth at infinity.** The checker proves $x^{\mathsf T}Hx>0$ for every nonzero real $x\ge0$ supported in $I$. Minimize this quadratic form on the simplex $\sum x_i=1$ and choose a minimizer of least support. On that support the Hessian restricted to the tangent space is positive definite. Indeed it is positive semidefinite by minimality, and any flat direction would give a constant segment all the way to a proper face, since the first derivative vanishes. For each nonempty subset of $I$ we eliminate its last coordinate using the simplex equation. If the resulting quadratic part is positive definite, we solve for the unique stationary point and check strict positivity of its value when interior. This includes singletons with no remaining variables. Thus the quadratic grows uniformly to infinity along the nonnegative orthant of free variables.

**Testing the integer lattice.** Each node represents $x=m+y$, where $m$ is a fixed nonnegative integer vector and $y$ is nonnegative supported on a subset $E\subseteq I$. The initial nodes are the three sets in §1, with the indicated fixed coordinates set in $m$. Set $g=l+Hm$ and $v_0=2F(m)$. A real minimum exists by growth and has a least-support minimizer. As above its nonempty support $L\subseteq E$ must have $H_{LL}$ positive definite. Its positive coordinates are
$$
              y_L=-H_{LL}^{-1} g_L
$$
and the value of $2F$ there is $v_0+g_L^{\mathsf T}y_L$. If the support is empty, the value is $v_0$. We check $v_0\ge0$ at each node. When all candidate minima are nonnegative this node is finished.

Otherwise choose a coordinate $j$ positive at a negative real minimizer. Cover the integer points by two smaller searches, one fixing $y_j=0$, the other replacing $m$ by $m+e_j$ while retaining $E$. These exhaust the node's integer points. This is finite since every latter step increases $\sum m_i$ while all negative real points lie in a bounded region, and the former steps strictly decrease $|E|$. The code also imposes a node limit that fails the verification if exceeded.

**Arithmetic.** The procedure tests positive definiteness by positive leading principal minors and stores each inverse as an adjugate divided by a positive determinant. For a positive-definite block $A$ with adjugate $N$ and determinant $d$, bordering by column $b$, row $b^{\mathsf T}$ and diagonal $k$ gives determinant $e=dk-b^{\mathsf T}Nb$. For $e>0$ the new adjugate has upper block $(eN+(Nb)(Nb)^{\mathsf T})/d$, final column $(-Nb,d)^{\mathsf T}$ and matching final row. Thus every comparison is integral.

Run `python3 -B check_twofive.py` with [check_cone.py](check_cone.py), [integer_quad.py](integer_quad.py) and [last.json](last.json) in the same directory. The two scores on the four intervals visit respectively $(481,557)$, $(825,847)$, $(775,983)$ and $(707,609)$ nodes. No numerical optimizer is required to check the data. Linear programming was used to find the scores.

A [second implementation](independent.py) verifies the same integer data with a separate row generator and fraction-free Gauss–Jordan elimination. It branches at the first negative stationary point it encounters and visits 7,612 nodes. Run `python3 -B independent.py` to reproduce it.
