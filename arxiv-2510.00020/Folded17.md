# Exponent 17 — the folded octic via integration at 67

**Theorem.** Let $a\in\mathbb Q\setminus\{0,1,-1\}$. The degree-eight polynomial $f_a$ defined by
$$
 f_a(u(1-u))=K_a(u)=u^{17}+(1-u)^{17}+a^{17}
$$
is irreducible over $\mathbb Q$. Together with the [separate proof excluding reflected octics](Seventeen.md), this proves the seventeenth-power case of [Karapetyan–Hambardzumyan, Question 1.2](https://arxiv.org/pdf/2510.00020).

A factor of $f_a$ of degree at most four gives a rational divisor $D$ consisting of $2,4,6$ or $8$ roots of $K_a$, stable under reflection $u\mapsto1-u$. All roots are simple by Theorem 1.3(a) in the source. We exclude such a divisor. The [exact certificate](coleman17.py) runs with Python 3 and SymPy beside [local13.py](local13.py), from which it imports finite-field arithmetic.

## 1. A rank-one condition

Use the curve $F:X^{17}+Y^{17}=1$ with $(X,Y)=((u-1)/a,-u/a)$. The quotient
$$
 q:F\to C,\quad (t,v)=(X^{17},X^3Y),\qquad v^{17}=t^3(1-t)
$$
has genus eight. We use the smooth projective models. The deck group acts by $(X,Y)\mapsto(\zeta X,\zeta^{-3}Y)$ for $\zeta^{17}=1$. For $J=\operatorname{Jac}(C)$ we use $\operatorname{rank}J(\mathbb Q)\le1$.

Here is the exact rank input. In [McCallum, *On the Shafarevich-Tate group of the Jacobian of a quotient of the Fermat curve*, p. 665, remark 2 after Theorem 7.5](https://www.academia.edu/1050802/On_the_Shafarevich_Tate_group_of_the_Jacobian_of_a_quotient_of_the_Fermat_curve), the two classes at 17 other than $(1,2,14)$ have rank one over the cyclotomic integers over $L=\mathbb Q(\zeta_{17})$. Our triple is $(3,1,13)$. Permuting and scaling $(1,2,14)$ only gives ratios $2,9,14,11,5,7$ of distinct entries modulo 17, excluding 3. The rational rank is at most that cyclotomic rank. Indeed a minimal $L$-linear dependence of rational classes in $J(L)\otimes\mathbb Q$, normalized with one coefficient 1, would be fixed by Galois by uniqueness, hence already rational. The semilinear action here comes from $v\mapsto\zeta_{17}v$.

Write $p=67$. All integrals start at $(1,0)$ unless indicated otherwise. The eight holomorphic forms
$$
 \eta_{ij}=X^{i-17}Y^{j-1}dY,\quad
 (i,j)=(3,1),(6,2),(9,3),(12,4),(1,6),(4,7),(7,8),(2,12)
$$
descend through $q$ since $i-3j\equiv0\pmod{17}$. For a divisor $E$, let $I(E)$ denote their vector of Coleman integrals summed over its points. This pairs the logarithm of $q_*(E-\deg(E)(1,0))$ with the descended forms. It vanishes on cusp differences, since $t$, $1-t$ have divisors 17 times the respective differences with the cusp at infinity. The same rank constraint applies after any rational permutation of the three homogeneous Fermat coordinates before projecting.

Take as reference $E_*$ the two points $(1-u,u)$ with $u^2-u+1=0$. The calculation below gives
$$
 I(E_*)/p\equiv g=(44,4,39,23,44,29,20,17)\pmod p. \tag{1}
$$
In particular this vector is nonzero and all eight entries have the same valuation. Thus for any rational $D$, $I(D)$ is proportional to $I(E_*)$ over $\mathbb Q_p$. Two consequences will suffice. If $I(D)\in p\mathbb Z_p^8$, the vector $I(D)/p$ modulo $p$ must lie on the line through $g$. Also the entries of $I(D)$ cannot have unequal valuations.

## 2. Exact integration to two digits

We spell out the precision bound and arithmetic to make the finite test reproducible. We use change of variables by a Frobenius lift, integration of exact differentials, Galois equivariance and local power series as in [Balakrishnan–Tuitman, Theorem 3.1 and Remark 3.9](https://arxiv.org/pdf/1710.01673#page=5). The Fermat curve has good reduction at 67. Write $r=X^{17}$. Use the lift
$$
 \phi(Y)=Y^p,\qquad \phi(X)=X^p(1+B)^{1/17},\qquad
 B=\frac{1-(1-r)^p-r^p}{r^p}.
$$
It fixes the base point. On the ordinary affine region with $X$ a unit and $Y$ integral, $B$ is divisible by $p$. The formulas converge on a strict neighborhood of this region, excluding disks about $X=0$ and infinity as needed.

For any of the eight pairs, or its complementary pair $(a',b')=(17-i,17-j)$, reduction uses
$$
 \phi^*\eta_{ij}
 = p\,r^{4i-67}(1-r)^{4j-1}(1+B)^{(i-17)/17}\eta_{a'b'}.
$$
The complementary forms are of the second kind (at infinity an exponent giving a residue would require $i+j\equiv0\pmod{17}$). Reduce the Laurent terms to
$$
 \phi^*\eta_{ij}=c_{ij}\eta_{a'b'}+dR_{ij}
$$
by the identity
$$
 d(X^{a'}Y^{b'}r^k)=
 \big((a'+b'+17k)r^{k+1}-(a'+17k)r^k\big)\eta_{a'b'}.
$$
Eliminate negative powers upward, positive powers downward, leaving only degree zero. Each primitive vanishes at the base point.

**Precision.** In binomial term $m$ the initial coefficients have valuation at least $m+1$ by integrality of the binomial series. Each individual contribution propagated through the recurrence is multiplied by a quotient of products of arithmetic progressions of step 17. The denominator has either as many factors as the numerator or one more. At each power $p^h$, the number of divisible factors in the denominator exceeds that in the numerator by at most one, since 17 is a unit and each progression uses consecutive indices. The absolute values of these nonzero factors are bounded by $17\cdot67(m+1)+34$, since $B$ has powers from $-66$ to $-1$ and the initial Laurent factor has powers between $-63$ and 61. Thus the loss is at most
$$
 \left\lfloor\log_{67}(17\cdot67(m+1)+34)\right\rfloor.
$$
For $m\ge2$ this is at most $m-1$, by checking $m=2$ and then geometric growth. It also grows only logarithmically, so the reduced primitive series is overconvergent. Hence all terms with $m\ge2$ contribute zero modulo $p^2$ to the coefficients and primitive values at unit $X$. The checker reduces $m=0,1$ over the exact rationals before taking residues. For each holomorphic index it checks that $c_{ij}$ and the coefficients of $R_{ij}$ are multiples of $p$, that the complementary data are integral, and that $c_{ij}c_{a'b'}\equiv-p\pmod{p^2}$.

For an unramified orbit of centers $P=(X,Y)$ with unit coordinates, write $L_{ij}$ for the sum of its integrals. Let $\sigma$ be arithmetic Frobenius on the unramified extension. Put
$$
 \delta_{ij}=\operatorname{Tr}\left((X^p)^{i-17}(Y^p)^{j-1}(Y^p-\sigma Y)\right).
$$
This is the sum of the tiny integrals from $\sigma P$ to $\phi P$ modulo $p^2$ by the local expansion in $Y$. By change of variables,
$$
 L_{ij}+\delta_{ij}\equiv c_{ij}L_{a'b'}+\operatorname{Tr} R_{ij}(P)\pmod{p^2}.
$$
More precisely the two equations for complementary indices hold exactly with the true tiny integrals and full reductions. Their determinant is a unit, so both sums are integral, and the holomorphic sum is divisible by $p$. Thus for holomorphic indices
$$
 L_{ij}\equiv\operatorname{Tr}R_{ij}(P)
   +c_{ij}\operatorname{Tr}R_{a'b'}(P)-\delta_{ij}\pmod{p^2}. \tag{2}
$$
The code lifts Frobenius on the monogenic unramified algebra by one Newton step from the $p$th power of its generator. It checks every such computation using a second lift, interchanging $X,Y$ and $i,j$, which negates the differential. Equation (1) uses (2) in the étale algebra of $u^2-u+1$.

## 3. Unit parameters

Write $a\equiv a_0+p\ell\pmod{p^2}$ with $1\le a_0\le66$. All roots are integral at $p$ because 17 is a unit. For every $a_0$ enumerate the monic reflection-invariant divisors of $K_{a_0}/17$ over $\mathbb F_p$ of degrees 2, 4, 6 and 8, allowing repetitions. There are 326 candidates. Every root has multiplicity at most two.

For a residue orbit off $0,1$, lift its monic irreducible polynomial by least nonnegative coefficients and take a root $T$. Put $Y=-T/a_0$, and lift $X$ by Newton from $(T-1)/a_0$ to satisfy the Fermat equation. This gives the center used in (2). Write
$$
 K_a(T+s)=f_0+f_1s+f_2s^2+f_3s^3+\cdots.
$$
If we take the whole cluster of $e$ roots in this disk, the sums $t_1=\sum s$, $t_2=\sum s^2$ are given modulo $p^2$ by
$$
 \begin{array}{c|cc}
 e&t_1&t_2\\ \hline
 1&-f_0/f_1&0\\
 2&-f_1/f_2+f_3f_0/f_2^2&-2f_0/f_2 .
 \end{array}
$$
For the second row factor out $s^2-t_1s+c$ by Hensel lifting. Both $c,t_1$ vanish modulo $p$. The constant and linear terms of the remaining unit are $f_2,f_3$ modulo $p$, respectively. Comparing the constant and linear terms of the product gives the row.

Set $w=X^{i-17}Y^{j-1}$ and $w'=w((j-1)/Y+(17-i)Y^{16}/X^{17})$. To $e$ times the integral at the center add the trace of
$$
 w\left(-\frac{eT+t_1}{a}-eY\right)+\frac{w't_2}{2a^2}.
$$
This is the Taylor expansion in $Y$ through order two. For double clusters $v_p(s)\ge1/2$, so terms of integrated degree $n\ge3$ have valuation at least $n/2-v_p(n)>1$. Their sum over the cluster and orbit is rational over $\mathbb Q_p$, hence zero modulo $p^2$. At a cusp $u=0$ the contribution is $(1+a^{17})/17$ for $j=1$ and zero otherwise, by expanding at $(1,0)$. At $u=1$ it is the negative of that expression for $i=1$ and zero otherwise.

**Selecting only one root of a double cluster.** Exactly two candidates require this. Both have $a_0=20$ and contain one copy of $u^2-u+34$, irreducible modulo 67, occurring twice in $K_{20}$ modulo 67. The selected root in each disk must be unramified since inertia preserves the selected set and fixes its reductions. Take $T^2-T+34=0$. Then $K_a(T)\equiv0\pmod{p^2}$ is necessary, since $K_a'(T)\equiv0\pmod p$, forcing $\ell=31$. The selected pair is stable under reflection and local Galois, hence has polynomial $u^2-u+34+pz$ modulo $p^2$ with $z\in\mathbb F_p$. Its displacement from $T$ is $pz/(1-2T)$ modulo $p^2$. The checker tests all 67 choices in both cases. None gives a vector on the required line.

**Results for whole clusters.** The normalized vectors modulo $p$ are affine in $\ell$, by the formulas above. The checker evaluates them at 0 and 1, verifies that summing over the full polynomial gives zero in both cases, and tests all $\ell$. Exactly three candidates pass, each only at $a_0=\ell=66$:
$$
 U=u(u-1),\qquad G=u^2-u+1,\qquad UG.
$$
Here the reduction of the full polynomial is squarefree. For each of the three, the difference between the two vectors at $\ell=1,0$ is nonzero after projection modulo the line of $g$.

This last check rules out the whole punctured disk. Indeed the selected simple roots vary by integral power series in $a+1$ about $-1$. At $-1$ their divisor consists of the two cusps, the reference pair or their sum. Its integral is on the exact reference line. The vector derivative there reduces to the difference just calculated, by expansion through first order modulo $p^2$. Thus when $a+1\ne0$ the difference of integrals divided by $a+1$ is off the reference line modulo $p$. The higher terms vanish after this division because $n v_p(a+1)-v_p(n)>v_p(a+1)$ for $n\ge2$. Pairing with the exact reference vector divided by $p$ via $2\times2$ minors gives a contradiction.

## 4. Parameters reducing to zero

Use homogeneous coordinates $[U:V:W]=[u:1-u:a]$. As $D$ is reflection invariant, we may swap $U,V$ in our projection, using $X=-U/W,Y=-V/W$. The reduction at zero has eight distinct reflection-invariant irreducible quadratic factors. All roots lift in unramified extensions. For each center at $a=0$, write $U=1,V=y_0(1+z^{17})^{1/17},W=z$ with $y_0^{17}=-1$. Then $z=a(1+V)$ and $y_0=(1-u_0)/u_0$ for the center root $u_0$. These centers map to the cusp at infinity on $C$.

With $k=17-i-j$ the primitive from that center has leading coefficient up to sign
$$
 \frac{y_0^j(1+y_0)^k}{k}a^k .
$$
Indeed substitute $X=-1/z,Y=-V/z$ into the form. The expansion has higher terms of valuation greater than $k v_p(a)$, since $k\le13$ and integration only loses $v_p(n)$ in degree $n$.

The first entry has $k=13$. For every one of the $8+28+56+70=162$ subsets of one through four quadratic factors, the checker finds at least one other entry with nonzero sum of leading coefficients modulo $p$. It uses the traces of $y_0^j(1+y_0)^k$ in the residue algebras. That entry has valuation strictly below $13v_p(a)$, unlike the first. This contradicts (1).

## 5. A pole at 67

All points now reduce to $[1:-1:0]$. Write $U=1,V=-H,W=z$ where $H=(1+z^{17})^{1/17}$. The line equation gives
$$
 s=z\left(17(H-1)/z^{17}\right)^{1/16},\qquad s^{16}=-17/a .
$$
The change of variable and its inverse have unit linear coefficient and integral power series. Write the selected roots as $s=\xi s_0$ for a fixed solution $s_0$ and a subset $I\subset\mu_{16}$. Reflection takes $s$ to $-s$, since $z$ goes to $-z/H$ and the quotient of the two parameters is a sixteenth root of unity reducing to $-1$. Thus $I$ consists of one through four opposite pairs.

Here use the permutation giving $X=-U/V=1/H$, $Y=-W/V=z/H$. The center is the base point and the primitive of $\eta_{ij}$ starts with $s^j/j$. Put $w=v_p(s_0)\ge1/16$. Each higher term of degree $n>j$ has valuation greater than $jw$, since $j\le12$ and $67^r>12+16r$ for $r\ge1$.

At least one of $\sum_{\xi\in I}\xi^j$ for $j=2,4,6,8$ is a unit. Otherwise the first four power sums of the distinct squared representatives of the opposite pairs vanish in the residue field, impossible by Newton's identities for at most four nonzero elements. All four indices occur among the eight forms. One entry therefore has valuation at most $8w$, while the entry with $j=12$ has valuation at least $12w$. This contradicts proportionality and completes the proof.

## Review scope

The proof uses McCallum's rank bound and Coleman integration. The checker verifies the finite arithmetic and compares two lifts. It does not formalize the geometric and analytic steps. In particular, independent review should examine the precision estimate in §2 and the passage from the finite test to the full disk at $-1$ in §3.
