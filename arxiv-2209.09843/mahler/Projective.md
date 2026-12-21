# A bound for projective point–hyperplane coincidences

Consider the possible exceptions to [DoubleTransitive.md](DoubleTransitive.md). In an unfair factorization there is a class of noncyclotomic irreducibles of the same degree $d$, with equivalent augmentation representations, satisfying (1) and (2) of that note. Equivalent root actions within the class have already been excluded.

**Proposed extension.** If this class consists of the point and hyperplane actions of a projective space over $\mathbb F_q$, with any numbers of repetitions of each action, then
$$
                  q\le 1+\frac{4\log d}{\log\varphi},\qquad d<\exp(72).
$$
Here $\varphi=(1+\sqrt5)/2$. The large absolute bound on $d$ is for simplicity. The first bound is effective for small projective dimensions too. No assumption on acting independently of the other classes is needed. This is one type of exceptional pair in [Kantor's classification of doubly transitive symmetric designs](https://darkwing.uoregon.edu/~kantor/PAPERS/Classif2-TraSymDes.pdf). We assume the stated geometry directly, without needing the classification.

## 1. Testing the tensor identity on complementary dimensions

Let $V=\mathbb F_q^m$, $m\ge3$, $d=v_m$, $v_j=(q^j-1)/(q-1)$. Write $M$ for the point-by-hyperplane incidence matrix, with hyperplanes indexed by points of $V^*$. On centered vectors $U=M/q^{(m-2)/2}$ is an isometry, since distinct points lie together on $v_{m-2}$ hyperplanes and each point lies on $v_{m-1}$. It intertwines the two actions. In the matrix identities of DoubleTransitive §2 use the point model and transport all hyperplane vectors by $U$.

Let $t$ count all factors in this class and $S=\sum_\nu\log M(P_\nu)$, where $M(P)$ denotes Mahler measure. We have
$$
 t\le(d-1)/2,\qquad S< H=\log d,\qquad t<5H. \tag{1}
$$
Indeed the first reversal positions are distinct, the sublist bound of [Alternating.md](Alternating.md) gives $\exp(2S)<\exp(1)(dt+2)/2<d^2$, and each factor contributes at least $\chi>1/5$.

Put $r=\lfloor m/2\rfloor$, $s=m-r$. For two $r$-spaces $R,R'$ in $V$ write $x=1_R-1_{R'}$ on projective points, and $x'=1_{R^\perp}-1_{R'^\perp}$ on dual points. Then
$$
 M^t x=q^{r-1}x',\qquad U^t x=q^{(r-s)/2}x'.
$$
Indeed a hyperplane meets $R$ in either $v_r$ or $v_{r-1}$ points. For an analogous difference $y$ of $s$-spaces the dual multiplier is $q^{(s-r)/2}$. Hence the multipliers cancel in every tensor contraction against $x\otimes y$.

Let $L$ be the nonzero low tensor at the first changed degree $f$. Choose $x$ with $x^t L\ne0$ and $y$ with $x^t L y\ne0$. Such choices exist since differences of equal dimensional subspace indicators span the centered vectors, by double transitivity of the full projective group or by the variance formula below. For each point factor use signed multiplicities $a_\nu y$, with $a_\nu=\langle x,b_\nu\rangle$. For each hyperplane factor use $a'_\nu y'$, with $a'_\nu=\langle x',b_\nu\rangle$. Here $b_\nu$ are the original binary allocation indicators. These are integral lists. By (1) and (2) of DoubleTransitive, all signed power sums of inverse roots below $f$ and of roots through $f$ vanish, but the signed inverse-root power sum at $f$ is nonzero. The signed-root estimate of [Mixed.md, §1](Mixed.md) implies their total absolute height, counting the multiplicities, is at least $\tfrac12\log\varphi$.

The crude bounds $|a_\nu|\le v_r$, $|a'_\nu|\le v_s$ give total height at most
$$
 2 S v_r v_s/d < \frac{2H}{q-1}.
$$
This proves the first assertion. From now on we may assume $q\le10H$ and $H\ge72$.

## 2. Bounds for the root vectors

For either action, assemble the centered vectors of the first powers of the roots in a matrix $X$ as columns. We claim
$$
       \tfrac12 d\|u\|^2\le\|Xu\|^2\le2d\|u\|^2. \tag{2}
$$
This estimate uses small height compared with degree. Here is an elementary derivation.

Take either the $d$ labeled values of one root $\alpha_i$ or the ratios $w_i=\alpha_i/\beta_i$ of two distinct factors with the same labeled action. The ratios are distinct, since otherwise double transitivity would make all equal. Their common value would be a rational unit $\pm1$, impossible by equality of first reversal positions. Thus in either case we have $d$ distinct conjugate units $w_i$ with $\sum_i\log^+|w_i|\le H$ by (1).

Write $u_i=\exp(-|\log|w_i||)w_i/|w_i|$. For $i\ne j$,
$$
 |w_i-w_j|\le \max(1,|w_i|)\max(1,|w_j|)|1-u_i\bar u_j|.
$$
There is equality for opposite sides of the unit circle, and the other case follows from $|u_i-u_j|\le|1-u_i\bar u_j|$. Put $\rho=1-1/d$. Use $|1-z|\le\rho^{-1/2}|1-\rho z|$ for $|z|\le1$, take logs over ordered distinct pairs and use the nonzero integral discriminant. Adding the diagonal terms in the logarithmic series costs at most $d\log d$. We obtain
$$
 \rho\left|\sum_i u_i\right|^2\le
 \sum_{k\ge1}\frac{\rho^k}{k}\left|\sum_i u_i^k\right|^2
 \le2(d-1)H-\frac{d(d-1)}2\log\rho+d\log d .
$$
Thus $|\sum u_i|\le2\sqrt{dH}$. By the golden-ratio annulus in [Packing.md, §4](Packing.md), the complex numbers $\alpha_i\bar\beta_i$ have modulus at most $\varphi^2$. They have the argument of $u_i$, and the difference of their absolute values from $|u_i|$ is at most $(1+\varphi^2)(|\log|\alpha_i||+|\log|\beta_i||)$ by comparison with one. The sum of these errors is less than $8H$. The same estimate applies for a single factor with $\beta_i=1$.

Hence each uncentered root sum and each off-diagonal Hermitian inner product has modulus at most $3\sqrt{dH}$. Centering increases the latter bound by at most $9H$, giving $4\sqrt{dH}$. The uncentered diagonal entries lie in $[d,3d/2]$ by the norm bound and the same annulus estimate. After centering they decrease by at most $9H$. Since $t<5H$ and $H\ge72$, diagonal dominance gives (2).

In the high tensor identity at order one test against an arbitrary centered point vector $z$ in the first argument. The two coefficient lists are
$$
 A_\nu=\langle z,b_\nu\rangle,\qquad B_\nu=\langle U^t z,b_\nu\rangle
$$
on point and hyperplane factors respectively. Their linear combinations of centered root vectors are negatives after the isometry. Thus (2) gives $\|B\|\le2\|A\|$ and $\|A\|\le2\|B\|$. In particular, for every centered binary point mask $b$ in the class,
$$
                         \|U^t b\|_\infty\le2\sqrt t. \tag{3}
$$
To see this, take $z$ to be the image by $U$ of a centered dual point indicator. Conversely for our vector $x$ in §1,
$$
                         \|a'\|\le2 q^{(s-r)/2}\|a\|. \tag{4}
$$

## 3. A mixed fourth moment

For any nonzero centered complex function $z$ on the projective points and any centered mask $b$ satisfying (3), sample an $r$-space $R$ uniformly. Write $z(R)=\sum_{j\in R}z_j$ on projective points, and similarly for $b$. The elementary second moment is
$$
 V_z=\mathbb E |z(R)|^2
 =\frac{v_r(d-v_r)}{d(d-1)}\sum_j |z_j|^2.
$$
In particular $V_b\le v_r$, since $|b_j|\le1$. We claim
$$
 \frac{\mathbb E |z(R)|^2 |b(R)|^2}{V_z}
 \le 8\left(1+18q^{r+1}+4t q^{r-s}\right).
 \tag{5}
$$

Extend the functions to $V$ by giving each nonzero vector the value of its projective point and assigning zero at the origin. Denote these extensions by $Z,F$. Their sums vanish. Let the Fourier transform on $V$ have unitary normalization $q^{-m/2}$ and use any fixed nontrivial additive character on $\mathbb F_q$. At nonzero dual vectors $\widehat F$ is exactly $U^t b$: summing the character over the nonzero vectors on a line gives $q-1$ on the annihilator and $-1$ otherwise. Thus $\|\widehat F\|_\infty\le2\sqrt t$.

Temporarily replace $R$ by the kernel of a uniform random linear map $V\to\mathbb F_q^s$. Conditioning on surjectivity restores the desired law. This costs at most a factor two in the nonnegative mixed moment, since the probability of full rank is at least $1-\sum_{j=0}^{s-1}q^{j-m}\ge1/2$.

Expand the mixed moment of $(\sum_R Z,\sum_R F)$ over vector quadruples $x_1,\ldots,x_4$, with summand $Z(x_1)\overline{Z(x_2)}F(x_3)F(x_4)$. If the quadruple has relation space $E\subset\mathbb F_q^4$, the probability of lying in the kernel is $q^{-4s}|E|^s$. Count the $s$-tuples of relations by their span $W\le E$. For each particular $W$ of dimension $j$ the count depends only on $j$ and is at most $q^{sj}$. Thus we may sum over all $W\le\mathbb F_q^4$, bounding the resulting sum for quadruples satisfying those relations.

* Dimensions zero and four give zero by centering and the value at the origin.
* In dimension three all four vectors are multiples of one vector. A coordinate identically zero gives no contribution. There are $(q-1)^3$ possible lines $W^\perp$ with all entries nonzero. By homogeneity and $|F|\le1$, the bound is $(q-1)^3 q^{-s}\|Z\|^2$.
* In dimension two the four vectors are linear combinations of two free vectors. For each of the two nonzero coordinate forms used by $Z$ the sum of squared absolute values over the two free vectors is $q^m\|Z\|^2$. Cauchy–Schwarz and $|F|\le1$ thus give $q^m\|Z\|^2$ per choice, or zero if a coordinate is identically zero. The number of two-spaces is $(q^2+1)(q^2+q+1)$, by counting ordered independent pairs. The bound is $(q^2+1)(q^2+q+1)q^{m-2s}\|Z\|^2$.
* In dimension one any missing coordinate in the relation gives a free centered sum, hence zero. The remaining $(q-1)^3$ relations, up to scale, all give the same sum by homogeneity, using $x_1+x_2+x_3+x_4=0$. Fourier inversion bounds its modulus by $q^m\|\widehat F\|_\infty^2\|Z\|^2$, by Plancherel and Cauchy–Schwarz on the two transforms involving $Z$. This contributes at most $(q-1)^3 q^{m-3s}4t\|Z\|^2$.

For the desired projective sums divide by $(q-1)^4$. Also $V_z\ge q^{-s}\|Z\|^2/(4(q-1))$. Using $(q^2+1)(q^2+q+1)\le18q(q-1)^3$ gives (5).

## 4. Choosing a nonzero test

Pick a nonzero column $z$ of $L$, a centered vector. For independent $R,R'$ let $x$ be as in §1. Then $\mathbb E|\langle x,z\rangle|^2=2 V_z$. For a point mask $b$, expanding the two differences and applying $|u-v|^2\le2(|u|^2+|v|^2)$ gives
$$
 \frac{\mathbb E |\langle x,z\rangle|^2|\langle x,b\rangle|^2}{2V_z}
 \le4\left(8(1+18 q^{r+1}+4t q^{r-s})+v_r\right)
 \le700 q^{r+1}+128t .
$$
Summing over point masks, there exists an $x$ with $x^t L\ne0$ and
$$
                       \|a\|^2\le t(700q^{r+1}+128t).
$$
Choose $y$ with $x^t L y\ne0$. By (4), $q^{(s-r)/2}v_r\le v_s$, and $v_s/d<q^{-r}$, the signed list used in §1 now has total absolute height at most
$$
 4H q^{-r}\sqrt{t(700 q^{r+1}+128t)} .
$$
Its square is below $10^6 H^4 e^{-H/2}$, using $t<5H$, $q\le10H$ and $q^r\ge\sqrt{d/2}$. This is below $1/25$ at $H=72$ and decreases thereafter. Thus the height is below $1/5<\tfrac12\log\varphi$, contrary to §1. This proves the stated bounds.

## 5. Why at most two projective actions occur

Suppose three pairwise inequivalent actions with the same character are linked in pairs by projective point–hyperplane incidence. Use incidence matrices $M_{12},M_{23},M_{13}$ oriented to have the smaller block size $k_{ij}<d/2$, and write $l_{ij}=k_{ij}-\lambda_{ij}=q_{ij}^{m_{ij}-2}$ for the nonconstant Gram eigenvalue. Then
$$
 M_{12}M_{23}=\delta M_{13}+cJ,\qquad
 \delta^2=l_{12}l_{23}/l_{13}
$$
where $J$ is the all-ones matrix. Indeed the invariant matrices between the first and third actions have dimension two by irreducibility of the augmentation module. The scalar identity follows by restriction to it, and both $c,\delta$ are integers by the entries of $M_{13}$.

Permuting the three actions shows each $l_{ij}$ divides the product of the other two. As these numbers are nontrivial prime powers, all have the same prime $p$. Consequently $q_{ij}=p^{v_p(d-1)}$ by the projective formula for $d$, so all three parameter pairs $k,l$ agree. Taking row sums gives $k^2\equiv\delta k\pmod d$. But $d=1+qk$ implies $\gcd(d,k)=1$, whereas $|\delta|=\sqrt l<k<d/2$. This is impossible.

For context, a projective degree $d=1+q+\cdots+q^{m-1}$ for $m\ge3$ is never a power of two. For odd $q$ and even $m$ the factor $1+q^2+\cdots+q^{m-2}$ is either odd and larger than one or divisible by $q^2+1\equiv2\pmod8$, itself larger than two. In all other cases $d$ is odd. Thus the other unbounded family of parameters in Kantor's theorem cannot intervene here.
