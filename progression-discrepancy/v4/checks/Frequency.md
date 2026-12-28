# Frequency computations for the third edition

The two programs in [the verification guide](https://github.com/DevSingh05/math/blob/3ad1db3f4d61e134f120657d0c1b683253209a70/progression-discrepancy/v3/REPRODUCE.md) check the lower coefficient 6.848. This note gives the enclosures and partition used for Section 9 of the paper.

## Multipliers

Write $F_{ij}(v)=C_i(v)+C_j(v)-1-C_{i+j}(v)$, where $C_i(v)=\cos(2\pi i v)$. Let $H$ be the sixteen-pair polynomial of *Chords*, put $E=H-1$, and define $A=10^{-5}\sum a_{ij}F_{ij}$, $D_3=10^{-5}\sum d_{ij}F_{ij}$ with the following triples.

~~~
(i,j,a_ij)
(1,2,9381)   (1,7,3272)   (1,16,4353) (1,17,2314)
(2,2,5202)   (2,4,9446)   (3,3,13098) (3,9,4242)
(4,9,2475)   (4,10,1453)  (5,5,5420)  (5,10,9441)
(6,6,3716)   (6,9,4555)   (6,11,14623) (8,8,6652)
(9,9,22)

(i,j,d_ij)
(1,7,1188) (4,5,269) (5,10,805) (6,6,673) (6,11,328) (6,12,1480)
~~~

The product coefficients sum to $0.99665$ and $0.04743$ after scaling. Put $g=\gcd(q,12)$, $v=\alpha/24$. The following table gives the **weighted** multiplier $P_g(v)$ as $W_g$ plus its correction.

| $g$ | $W_g$ | $P_g(v)-W_g$ |
|---|---|---|
|1|1.331|$A(v)+0.00136F_{9,9}(4v)$|
|2|0.758|$0.021 W_2 E(v)+0.02567 F_{9,9}(v)$|
|3|1.054|$D_3(v)$|
|4|0.958|0|
|6|0.569|$0.017 W_6 E(v)$|
|12|0.567|0|

The weights have mean one modulo twelve. For an unweighted correction divide the third column by $W_g$. In finite words take $v=\lfloor q/24\rfloor\|q\theta\|$ and replace the argument $4v$ by $2\lfloor q/12\rfloor\|q\theta\|$. These two arguments use ambient lags $l_q$ and $l_{2q}$ from Section 8. Thus the single product with $i=j=9$ interlaces the first two classes. The phase $4v$ is used only after replacing both floors.

## Transfer

The largest ordinary index sum is 18. Each shared block has at most $3q/2$ terms at step $q$, so the total ambient span is at most $3q^2$. The cut and rare-violation estimates of Section 8 apply. All unweighted multipliers at the exact finite arguments are at least $1/200$. For class 1 use $0.01399-4(0.00136)>W_1/200$. For classes 2, 3 and 6 use $E\ge-1$, $F_{9,9}\ge-4$ and $D_3\ge-0.089$. They are bounded above by $11/8$ by the bound $F_{ij}\le1/2$ and the sums of coefficients. In the near-pole case both arguments are below $1/48$. Each product contribution is then nonnegative since $i+j\le18$ at either exact argument. The same derivative argument permits replacing the two phases by $v,4v$ in the logarithmic lower bound.

For the large-digit argument, $R\ge2$ gives $v=1/(24R)\le1/48$, so all ordinary terms are nonnegative. The extra term at $4v$ costs at most $4(0.00136)$ in class 1. Every weighted multiplier is thus at least $0.567>0.399$, sufficient for the original large-digit argument because the target is below 6.864.

## A nonuniform continued-fraction partition

The graph target is $6.848$. Compared to Section 8 keep the 24 residue classes. On each axis divide by 10000 the sorted union of the following integers.

* $\lfloor10000i/140\rfloor$ for $0\le i\le140$.
* $10a,10a+8,10a+16,\ldots$ through $10b$ inclusive when reached, for $(a,b)$ in $\{(270,285),(377,396),(409,425),(556,566),(576,590),(605,644),(702,728),(778,788)\}$.
* $x+3j$ for $-4\le j\le4$, with $x$ in $\{3816,3874,4133,4190,5806,5857,6128,6200,6325,7076,7210,7237\}$.

This yields 423 closed intervals. The extra cuts refine the regions near short periodic continued fractions. Their choice has no bearing on coverage. For each digit $1\le a\le11$ and successive cuts $l_i,r_i$ and $l_j,r_j$ intersect
$$
 [l_i,r_i]\cap[1/r_j-a,1/l_j-a],
$$
taking the upper endpoint infinite for $l_j=0$. Keep every nonempty intersection including singletons. Pair these segments for $u,w$ independently as before. The reverse implementation first tests $(a+l_i)l_j\le1\le(a+r_i)r_j$, which is equivalent.

Use $1\le m\le18$ for $b=0$. For $b>0$ use $1\le m<ab$ with $b\le18$ when $a\le3$ and $b\le5$ otherwise. Omitting the other terms is valid by nonnegativity. All pairs are among the old pairs. Each contributes $P_g(1/(24R))R^2/2$. Use the same separate supporting slopes after replacing each weighted multiplier by a fixed lower bound on the rectangle. The logarithmic charge and both slope discounts use $6.848/2$. The original and reverse potential computations store one signed 32-bit cost per edge and reconstruct endpoints in construction order.

Both programs use 4,294,296 vertices and 57,625,176 edges. The first pass with no changes is pass 12 going forward and pass 14 going backward. The minimum stored potentials are $-2180980$ and $-1143772$, respectively. The final scans verify every inequality and a potential in $[-6,0]$. For the reverse program, if $f$ is its stored integer function, take $h=-6-f/2^{19}$.

## Rounding and arithmetic

For each of $P_g,W_1+A,D_3,H$ use
$$
 \|P''\|_\infty\le40\cdot2(18^2+0.00136\cdot72^2).
$$
Indeed the ordinary product coefficients have sum below one and $i^2+j^2+(i+j)^2\le2(i+j)^2$. The shared product on the second clock has coefficient $0.00136$ with index sum 72 in the limiting argument. The linear interpolation error is at most this bound divided by $8Q^2$, below $2\cdot10^{-7}$ for $Q\ge2^{17}$.

**Forward check.** In TightForward.cpp use $Q=2^{18}$ and the cosine procedure of Section 5. The sample error is below $3.1\cdot10^{-7}$ by the three cosine terms in each $F_{ij}$. At the grid points the program checks the approximations $W_1+A\ge0.014$, $D_3\ge-0.0885$ and $H\ge0.006$. Thus everywhere
$$
 W_1+A\ge0.01399,\qquad D_3\ge-0.089,\qquad H\ge1/200.
$$
For the four weighted multipliers, form the integers on scale $10^{10}\cdot10^9$, divide down to millionths, then subtract four further units. Their minima in order $1,2,3,6$ are $12986,640192,965815,559415$. Since $F_{9,9}(4v)=F_{36,36}(v)$, each is a polynomial in one variable. Use the cyclic interval minima of Section 5 for $1/(24R)$.

For classes 4 and 12 the multiplier is one before multiplying by $1000 W_g$. In the other classes use the already weighted multiplier with external weight 1000. All multipliers are at most $1.9$ in the program and the external weights are at most 1000. The largest decreasing-slope products before division are bounded by
$$
 1900\cdot1000\cdot(1.9D)\cdot4D^4 <1.5\cdot10^{37},
 \qquad D=10^6.
$$
This is within signed 128-bit range, as are the smaller sums. In particular the weighted cosine numerators use signed 128-bit arithmetic. The comparison of rational cut bounds uses denominators at most 10000 and numerators bounded by 120000.

The logarithm upper bound of *Six*, Section 3, uses internal scale $S=10^9$ in place of $10^6$. Compute the odd powers with upward rounding on that scale, add one unit for the tail, then round the result up to units of $1/D$. The tail guard suffices because $2S(0.847)^{129}/[129(1-0.847^2)]<0.028$. Products of three scaled powers use signed 128-bit arithmetic.

**Backward check.** FineReverse.cpp uses $Q=2^{17}$ and the independent cosine calculation in [the preceding rounding note](InterlacedReverse.md). Expand each $10^{10}P_g$ into cosines by adding the coefficient of each $F_{ij}$ at indices $i,j$ and subtracting it at $0,i+j$. The sums of absolute integer coefficients in order $1,2,3,6$ are
$$
 22773000000,\quad8215713912,\quad11354000000,\quad5764327332.
$$
The error of a cosine is bounded by $8/10^{12}$, so the weighted sample error is below $2\cdot10^{-11}$. Round down to millionths and subtract two further units. The guarded minima are $12988,640194,965817,559417$. After summing the base and increments for each of the four weighted multipliers, use external coefficient $10^6$. The remaining two classes use the plain sum with external coefficient $10^6W_g$.

The direct ratio and exponential tests are unchanged. In the reverse arithmetic bound replace $1367\cdot1000\cdot1.5$ by $10^6\cdot1.9$ and 6842 by 6848. The bound remains below $3\cdot10^{29}$. For both programs the cost is checked before conversion to a signed 32-bit integer.
