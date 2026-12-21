# A mixed-energy obstruction on an integral cubic cone

**Proposed theorem.** Let $a$ be the real root of $a^3+a=1$. Suppose $A=U+aP$, where $U,P$ are disjoint binary indicator polynomials, $P\ne0$ and $U$ contains both endpoints. If $B$ is nonnegative monic of constant term one and $AB$ is binary, at least one coefficient
$$
                        x+y a+z a^2
$$
of $B$ must satisfy $z<0$ or $3x+2y+z<0$. Here $x,y,z$ are integers by formal division since $AB$ is integral and $A(0)=1$.

There is no bound on the number of weights of $B$, on the supports or on multiplicities. The cubic reduction for a two-weight die appears in [TwoFour.md, §1](../cubic/TwoFour.md). The argument below uses a mixed conjugation, extending the difference energy used in [the totally real criterion](https://hexagonmath.org/pdf/2612.00827v1).

## 1. The inequality

For the field $K=\mathbb Q(a)$ let $\lambda$ be the nonreal root in the upper half-plane, and write $\sigma(a)=\lambda$. Define
$$
 L(x+y a+z a^2)=x+\frac{73}{100}y+\frac{39}{100}z.
$$
Call an element of $\mathbb Z[a]$ admissible in this note if its real value, $z$, and $3x+2y+z$ are all nonnegative.

For any two admissible elements $X,Y$, put
$$
          t=X+aY,\qquad Z=\sigma(X)+\bar\lambda\sigma(Y).
$$
We claim
$$
              \frac{18t^2+7|Z|^2}{25}\ge L(t), \tag{1}
$$
with equality only at $(X,Y)=(0,0),(1,0),(0,1+a^2)$. Section 3 gives the complete finite verification.

## 2. Application to the dice

Suppose every coefficient of $B$ is admissible. For each difference $k$, let $X_k,Y_k$ be the sums of the corresponding second-die weights over pairs giving that difference, classified by whether their first-die labels belong to $U,P$. The quantities $X_k,Y_k$ are admissible by addition.

Write $N=C(1)$ for $C=AB$. In the physical embedding, the sum over $k$ of $t_k$ is $N$ and that of $t_k^2$ is $N$ as well, by Parseval applied to $\overline{A(z)}B(z)$ on the unit circle. The bars here denote conjugation of values. In the nonreal embedding the Laurent coefficients of $\overline{\sigma(A)(z)}\sigma(B)(z)$ are precisely the $Z_k$, using differences in second-minus-first order. Its modulus there is $|C(z)|$ since $\sigma(A)\sigma(B)=C$. Thus $\sum_k|Z_k|^2=N$ also. Summing (1) gives equality since $L(N)=N$.

Let $f$ be the first lighter label of $A$. The usual initial coefficient comparison gives $B_f=1-a$ and all earlier $B$ coefficients binary. At the difference corresponding to position $f$ of the reversed first die multiplied by $B$ there is just the contribution $B_f=1-a$ from the endpoint unit. Indeed a reversed first-die label at $f$ is impossible by fullness of the original sum at $\deg A$. A further pair with a positive first-die offset $s<f$ would use a unit on the second die. Crossing with the reversed endpoint pair would overfill an original sum with one unit pair and another positive contribution. Hence this difference has $(X_k,Y_k)=(1-a,0)$, giving strict inequality in (1), a contradiction.

## 3. Exact verification of (1)

Put
$$
 b=1-a,\qquad c=5-8a+a^2,\qquad d=3a-2.
$$
These form an integral basis for $\mathbb Z[a]$. In fact for $X=x+ya+za^2=mb+nc+rd$ we have $m=3x+2y+z$, $n=z$, and $r$ is integral since $b,d$ form a unimodular basis of $\mathbb Z+\mathbb Za$. Write
$$
 X=mb+nc+rd,\qquad Y=ub+vc+sd.
$$
Here $m,n,u,v$ are nonnegative integers, $r,s$ arbitrary integers subject to $X,Y\ge0$.

Let $w_j,Z_j$ denote the columns giving the real value $t$ and the complex value $Z$ of the six individual basis contributions in this order. Set
$$
 g_j=1150w_j-59\Re Z_j-11\Im Z_j-1000 L(w_j).
$$
The script checks $g_3,g_6>0$, $g_jw_3>g_3 w_j$ for $j=1,2$ and $g_jw_6>g_6w_j$ for $j=4,5$. Hence the combined gap is at least $(g_3/w_3)X+(g_6/w_6)aY\ge0$. This proves
$$
 L(t)\le 1.15t-0.059\Re Z-0.011\Im Z
      \le 1.15t+0.061|Z|.
$$
Consequently (1) is strict when $t\ge1.7$ or $|Z|\ge1.7$. Indeed $0.72t^2-1.15t$ is increasing for $t\ge1.7$, with value above $0.12$ there, and bounded below by $-0.46$ everywhere. The term $0.28|Z|^2-0.061|Z|$ is bounded below by $-0.004$ and exceeds $0.70$ for $|Z|\ge1.7$.

For the remaining comparison choose real $\alpha,\beta$ making $w_j+\alpha\Re Z_j+\beta\Im Z_j=0$ for the two signed columns $j=3,6$. The script verifies by interval arithmetic that these two equations have a unique solution with $|\alpha|+|\beta|<0.014$ and the adjusted weights on the other four columns exceed $0.33,0.14,0.23,0.06$, respectively. Thus
$$
                33m+14n+23u+6v<173.
$$
For each such quadruple, Cramer's rule on the two real components of $Z$ with $\Re Z,\Im Z\in[-1.7,1.7]$ bounds the two remaining integers $r,s$. Negative $X$ or $Y$ can be discarded.

The standard-library checker [check_cone.py](check_cone.py) performs all these steps with integer intervals, bounding $a$ between $6823278038/10^{10}$ and $6823278039/10^{10}$ and using $\lambda=-a/2+i\sqrt{1+3a^2/4}$. It visits 1,256 quadruples and 954 candidate sextuples after the interval and sign bounds. Only
$$
 (0,0,0,0,0,0),\quad (3,0,1,0,0,0),\quad (0,0,0,4,1,4)
$$
fail to give a strict inequality by these intervals. They give exactly the three equality cases by $3b+d=1$ and $4b+c+4d=1+a^2=1/a$. At $Y=1/a$ the mixed value is $\bar\lambda/\lambda$, of modulus one. This proves (1).
