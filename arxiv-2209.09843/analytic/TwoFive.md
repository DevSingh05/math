# Two probability values against five

**Proposed theorem.** Let $X,Y$ be independent integer-valued random variables of finite support. Suppose $X$ has at most two distinct positive probabilities and $Y$ has at most five. If $X+Y$ is uniform on its support, both variables are uniform on their respective supports.

There is no bound on the number of labels or representations of a total. The proof uses the [extra-weight bound](PlusOne.md), the [cubic reduction](../cubic/TwoFour.md), and the two companion arguments [on an integral cone](ConeEnergy.md) and [on one exceptional alphabet](Last.md). The standard-library checker [check_twofive.py](check_twofive.py) verifies the finite calculations, including both companion results with their supporting files.

## 1. Normalization and coordinates

Normalize the supports to start at zero and divide the probabilities on each die by their respective maxima. The common weight of each attainable sum is one, since some sum receives a pair of maxima and the lowest sum has just one pair. Both endpoints on each die therefore have weight one. If either die already has one weight, division of the product as an integral power series gives the conclusion.

Assume unfairness and write
$$
 A=U+aP,\qquad 0<a<1,\qquad AB=C,
$$
where $U,P$ are the unit and lighter indicators of the first die, $B$ is the second die, and $C$ is binary. Write $[F]_i$ or $F_i$ for a coefficient, with zero at negative indices. The extra-weight bound and totally real criterion used there give $[\mathbb Q(a):\mathbb Q]=3$ and exactly five positive weights on $B$. Section 1 of TwoFour.md gives
$$
 a^3+a=1,\qquad b=1-a,\qquad T=ab.
$$
In particular $2/3<a<7/10$. All weights belong to $\mathbb Z[a]$ by division. We use two obstructions, both independent of the orientation:
* By [Projection.md](../cubic/Projection.md), a rational linear map sending $1,a$ to one cannot map all weights on $B$ to bits. Write $\phi$ for the map sending $1,a,a^2$ to one.
* By [ConeEnergy.md](ConeEnergy.md), the weights on $B$ cannot all satisfy $\gamma(z)\ge0$ and $m(z)\ge0$, where for $z=z_0+z_1a+z_2a^2$ we put $\gamma(z)=z_2$ and $m(z)=3z_0+2z_1+z_2$.

Let $f$ be the first lighter index. Then $P_f=1$ and $B_f=b$. Let $J,Q$ denote the masks of $1,b$ on the second die. With
$$
 V=P/U=x^fW,\qquad H=\frac C{U(1+V^2+V^3)},
$$
we have
$$
 B=H(1-aV+(1+a^2)V^2),\qquad
 \gamma(B)=HV^2. \tag{1}
$$
Thus $H$ is the constant coordinate of $B$ minus its quadratic coordinate and $HV$ is its negative linear coordinate. In particular $H=J$ below $f$ and $H_f=1$.

## 2. The first change

Let $w>0$ be the first positive exponent with $W_w\ne0$, which exists since otherwise $P=x^fU$ contradicts degree. Put $N=f+w$, $M=2f+w$. Then $W_w=P_N-U_w=\varepsilon=\pm1$. For every $n<N$ the number $B_n+a B_{n-f}$ is integral by $(1+aV)B=C/U$, hence is zero or one. On a progression of step $f$ a first positive coefficient must be one, and subsequent coefficients follow $z\mapsto1-az$. This sequence begins
$$
                      1,\ b,\ c_0=1-T,\ a^2,\ a,
$$
using $ac_0=1-a^2$. At $N$ we have $B_N+a(B_w+\varepsilon)\in\mathbb Z$. Also
$$
 \gamma(B_i)=H_{i-2f}\quad(i<M),\qquad
 \gamma(B_M)=H_w+2\varepsilon. \tag{2}
$$
Whenever we refer to a *double-light* contribution, both paired weights are below one.

We first show $w\le f$. Suppose $w>f$. Then $B_{2f}=c_0$. If $w>3f$, all five initial weights above occur, contrary to projection. If $\varepsilon=-1$, then $U_w=1$, $B_w=0$ and $B_N=a$. At $M$ the contributions $c_0+a^2$ exceed one. Thus $P_N=1$ and $B_w=1,c_0$ are excluded since $a+a B_w>1$.

**If $B_w=b$**, then $B_N=b^2$ and $\gamma(B_M)=3$. For $w>2f$ this gives six weights since $B_{3f}=a^2$. Otherwise $f<w<2f$. At $3f$ the only double-light contribution is $ac_0$, since $P=x^fU$ through $2f$ and $[UQ]_{2f}=0$ by fullness. The residual is $a^2$, and $\gamma(B_{3f})=1$ by (2). Thus $B_{3f}=b^2$ since $c_0>a^2$. There is no further quadratic weight there by comparison of quadratic coordinates. But $a^2-b^2=2a-1$ is less than $a$ and is not an integer multiple of $b$.

**If $B_w=0$**, then $B_N=b$, filling $N$ together with $a$. At $M$ the quadratic coordinate is two for the first time. If $w>2f$, then $B_{3f}=a^2$. If $f<w<2f$, the same residual and quadratic coordinate at $3f$ as above imply $B_{3f}=a^2-jb$ for some $j\ge0$: the label there is the only possible new weight besides $B_M$, and the coordinate one permits just one copy. For any lighter mask $Z$ on $B$ we have
$$
                        [PZ]_M=[UZ]_N+Z_f
$$
by the order of $P-x^f U$. Thus the only double-light products at $M$ are two copies of $T$. The residual is smaller than $a$ and its quadratic coordinate is exhausted by $B_M$, so $B_M=1-2T-j'b$. All weights map to bits under $\phi$, impossible.

**If $B_w=a^2$**, then $w=3f$, $P_{4f}=1$, and $B_{4f}=0$ by fullness from $a+a^3$. Suppose first that $W$ has a next change $v=3f+h$ with $0<h<f$, and write $N'=4f+h$, $M'=5f+h$. Before $N'$ we have
$$
 B_n+a(B_{n-f}+B_{n-4f})\in\mathbb Z.
$$
At $n=4f+t$ for $0\le t<h$, if $B_t=1$ then $B_{3f+t}=a^2$ and the two terms using $P_f,P_{4f}$ fill the total. Otherwise $B_t=0$ and the ordinary progression rule applies. Only $1,b,c_0,a^2$ have occurred so far.

Now $W_v=P_{N'}-U_v-U_h=\pm1$, since the two unit terms cannot both be one by $B_{3f}>0$. Either unit would imply $B_v=0$, as $U_h=1$ gives contributions $a^2+ac_0$ at $v$ via $U_h,P_{f+h}$. This also forces $B_h=0$. Thus $W_v=-1$ would give the forbidden fifth weight $B_{N'}=a$. For $W_v=1$, the label $P_{N'}$ rules out $B_h=1$ and $B_v=1,c_0$ by fullness, hence also $B_v=a^2$ since it requires $B_h=1$. If $B_v=b$ the fifth weight is $b^2$, also forbidden. Therefore $B_v=B_h=0$ and $B_{N'}=b$.

At $M'$ the quadratic coordinate is $H_v+2H_h+2=2$. At earlier indices it is a bit: below $5f$ use $H_{i-2f}$, and at $5f+t$ for $t<h$ use $H_{3f+t}+2H_t$ with $B_t=1\Rightarrow B_{3f+t}=a^2$. For any lighter mask $Z$,
$$
 [PZ]_{M'}=[UZ]_{N'}+[UZ]_{f+h}+Z_f.
$$
The middle term can only involve $Q$, in which case it is $[UJ]_h$. But $U_iJ_{h-i}=1$ would give an additional positive term at $N'$ via $P_{f+i}B_{3f+h-i}$, contradicting fullness from $a+b$. Again $B_{M'}=1-2T-j'b$ and projection gives a contradiction.

There is thus no further change below $4f$. At $4f$ the coefficient of $W$ is $P_{5f}$ since $U_{4f}=U_f=0$. We now have $B_{5f}=1-T-aP_{5f}$. If $P_{5f}=1$ this is the forbidden fifth weight $b^2$. Otherwise $B_{5f}=c_0$ and $6f$ receives $2ac_0>1$. This finishes the proof that $w\le f$.

## 3. Sign and orientation

At $w=f$ the sign is positive by $U_f=0$. If $w<f$ and $\varepsilon=-1$, then $U_w=1$, $B_w=0$, $B_N=a$ and $\gamma(B_M)=-2$. Together with $c=B_{2f}$ of quadratic coordinate one this exhausts the five weights. The row at $2f$ gives $c=1-T-Ia-jb$, $0\le I\le1$. At $N$ the labels $U_w B_f$ and $B_N$ fill the total, and $[PZ]_M=[UZ]_N-Z_f$ for every lighter mask. Thus the only double-light contribution at $M$ is $a^2$. The contribution $U_w B_{2f}=c$ is forced, and there are no further copies of $c$ by the quadratic coordinate or of $a$ by size. Hence $B_M=1-a^2-c-j'b$. The functional sending $1,a,a^2$ to $1,1,I$ sends $c,B_M$ to $0,1-I$ respectively, impossible. The sign is therefore positive. For $w<f$, this gives $B_w=0$ by $2a>1$ and $B_N=b$.

In fact $w<f$ in both orientations. We include the short argument as it also relates the spacings at the two ends. Put $G=\gcd(U,P)$ monic and
$$
 U'=G(U/G)^*,\qquad P'=G(P/G)^*,
$$
with primitive reversals padded to $\deg(U/G)$. By [TwoFour.md, §1](../cubic/TwoFour.md) these are disjoint binary masks and $C'=(U'+aP')B^*$ is a binary product. Their quotient $V'=P'/U'$ is that for the other orientation. Write $g,w',M'=2g+w'$ for its corresponding indices. Applying §§1–2 to this pair is legitimate since the weights are unchanged and the projection and cone restrictions depend only on them. Define $G_a(z)=1+z^2+z^3$. Reversing the primitive norm in $C,C'$ gives binary polynomials
$$
 K=C(U'/U)^3 G_a(V')/G_a(V),\qquad
 K'=C'(U/U')^3 G_a(V)/G_a(V').
$$

Suppose $M<M'$, exchanging orientations if needed. Below $M$ the ratio in $K$ apart from the unit factor is $1-x^{2f}+x^{2g}$. Thus $U,U'$ agree below $M$: a first change would add $\pm3$ to a number in $[-1,2]$, impossible. At $M$ both unit coefficients vanish by $B_M>0$, using fullness at $M$ and at the first die's top endpoint in $(U'+aP')^*B$. At $M$ the term $G_a(V)$ acquires an additional coefficient $r=2+\mathbf1_{w=f}$, so
$$
 K'_M=C'_M+C'_w-C'_{M-2g}+r.
$$
But $C'_M\ge C'_{M-2g}$, since every unit pair below offset $w'$ is copied by the two lighter masks shifted by $g$. This gives $K'_M\ge2$. Therefore $M=M'$.

Take $f<g$ (equality is impossible by endpoint fullness). If $w=f$ then $w'<g$. Again $U,U'$ agree through $M$. We have $C_{w'}=0$. Indeed $P'J$ is binary, since $(P')^*J$ is binary by the genuine pair $(U'+aP')^* B$ and $2a>1$, and integral reversal preserves binarity. Its coefficient at $g+w'$ is $1+[U'J]_{w'}$, so $[U'J]_{w'}=0$. Since $w'<f$ this equals $C_{w'}$. Thus $K_M=1-C_f+C_{w'}-1=-1$ from the two added coefficients $3,2$. This proves $w<f$ in both orientations.

## 4. The fifth weight must occur late

Write $c=B_{2f}$, $e=B_M$, with quadratic coordinates one and two by (2). Call the fifth weight $d$ and its first position $q$, and write $R,D,S$ for the masks of $c,d,e$. We have $q>N$. The only double-light terms at $2f$ and $M$ are one and two copies of $T$ respectively, since $[PZ]_M=[UZ]_N+Z_f$ for any lighter mask and $N$ is filled by $a+b$.

Suppose $q<M$. If $q<2f$ the first row at $q$ gives $d=1-hb$ with $h=1,2,3$, since a contribution of $a$ would leave at most $b$. These values have $m(d)=3-h\ge0$. If $2f<q<M$, put $t=q-2f$. By the initial copies of $P,Q,R$,
$$
 k=[PQ]_q=[UJ]_t,\qquad [UR]_q=k-J_t,\qquad \gamma(d)=J_t.
$$
If $J_t=1$ then $d=1-T-i'a-j'b$. If $J_t=0$ then $d=1-k(c+T)-i'a-j'b$. With $k=0$ this again gives $1-hb$. With $k=1$ the residual after $c+T$ is $ia+jb$ where $c=1-T-ia-jb$ and $2i+j\le2$ by positivity. Subtracting further copies of $a,b$ leaves as possible new affine weights only $1-hb$ or $2b$.

Every affine weight in this list has nonnegative $m$ and is at least $b$ times its $m$ value, since $1>3b$ and $a>2b$. The quadratic weight $c$ is obtained from $1-T$ by removing affine contributions, and similarly for $d$ when quadratic. Since $1-T<3b$, the removed $m$ is at most two, so $m(c),m(d)\ge0$. At $M$ only affine contributions besides $e$ can occur in the residual $1-2T$ by quadratic coordinates. Since $1-2T<2b$, likewise $m(e)\ge0$. This contradicts the cone obstruction.

Thus $q>M$ and
$$
 c=1-T-ia-jb,\quad 2i+j\le2,\qquad
 e=1-2T-u b,\quad u=0,1. \tag{3}
$$
All four known weights satisfy both bounds of the cone and have binary values under $\phi$. Hence $d$ must fail a cone bound and have $\phi(d)\notin\{0,1\}$. Put $y=3f+w$.

## 5. The initial row tests

At any nonunit occupied total use the counts of
$$
 (PJ,UQ,UR,UD,US,PQ,PR,PD,PS)
$$
with weights $(a,b,c,d,e,T,ac,ad,ae)$. At $3f$ the last three counts are $(1,0,0)$, and at $y$ they are $(1,0,1)$. Indeed $[UR]_M=0$ since the quadratic coordinate of $e$ fills the residual, and $(P-x^fU)R$ starts at $y$ with coefficient one. At $q+f$ there is exactly one $ad$.

For $c=1-T,a^2,b^2$ the checker verifies that no row at $y$ can be formed without $d$. Thus $q\le y$. At $q$ use one copy of $d$ and the following possible counts of $ac,ae$:
$$
 \begin{array}{c|c}
 M<q<3f &(0,0)\\
 q=3f &(1,0)\\
 3f<q<y &(0,0)\text{ or }(1,0)\\
 q=y &(1,1).
 \end{array}
$$
Indeed before $y$, $[PR]_q=[UR]_{q-f}$, and between $3f$ and $y$ the latter equals $[UJ]_{q-3f}$ by the early copies. Subtract arbitrary copies of $a,b,c,e,T$ to get the possible positive values of $d$, imposing §4. Require the indicated rows at $3f,y,q+f$, with $[UD]_n=0$ before $q$ and $[UD]_q=1$.

**The cases $c=1-T,a^2$.** The surviving triples $(j,u,d)$ all have $q=y$, $d=-2+a+3a^2$ and $(j,u)=(0,1),(1,0),(1,1)$. There are respectively seven, eight and nine possible nonunit rows. In each table, with $Z=D+S$, the products $UZ,PD$ are binary and $UD,PZ$ have the same support.

This is impossible. With $|L|=L(1)$ for nonnegative polynomials, common support and integrality give
$$
 \max(|UD|,|PZ|)\le\langle UD,PZ\rangle
 =\langle U^* Z,P^*D\rangle
 \le\min(|UZ|,|PD|).
$$
The middle equality counts crossed pairs, and the last uses binarity after integral reversal with common padding. The products of the two quantities at each end agree, so all four are equal. Thus $UD=PZ$ is binary and $U^* Z=P^*D$. Cancellation gives $UU^*=PP^*$, impossible since $U$ contains both endpoints and $P$ neither.

**The case $c=b^2$.** The test gives $u=1$, $q\ge3f$ and 18 possibilities for the pair consisting of $d$ and the range of $q$ in the table above. Require also a row with
$$
                  [PD]_{4f+w}=[UD]_y+D_{3f},
$$
by the order of $P-x^f U$. This leaves 13 pairs, all with $q>3f$. We will finish this case in §7.

## 6. A second change

There remain $c=b^2$ and $c=a^2-b$. For $0\le t<f$ put
$$
 L_t=[UJ]_t,\quad X_t=[PJ]_{f+t}=[UQ]_{f+t},
 \quad Y_t=Q_{f+t},\quad k_t=[PQ]_{2f+t}.
$$
The equality in $X_t$ follows by comparing linear coordinates below $2f$, where only $b$ is lighter on the second die. Both $L_t,X_t$ are bits as $2a>1$. Use zero at negative subscripts. We have $[WJ]_t=Y_t$ and $[W UJ]_t=X_t$. Set $\Omega=(W-1)^2J$. Then
$$
 \gamma(B_{2f+t})=2Y_t-J_t+\Omega_t,\qquad
 k_t=2X_t-L_t+[U\Omega]_t. \tag{4}
$$
These follow from (1) and $W^2=2W-1+(W-1)^2$.

Let $v>w$ be the next nonzero exponent of $W$, or infinity if absent. For $t<v+w$ in (4) the last terms reduce respectively to $J_{t-2w},L_{t-2w}$. If $v<f$, put $\eta=W_v$. Then
$$
 P_{f+v}=U_v+U_{v-w}+\eta,\quad
 Y_v=J_v+J_{v-w}+\eta,\quad
 X_v=L_v+L_{v-w}+\eta.
$$
As $L_i\ge U_i+J_i$ at positive positions and all left sides are bits, the change is $\pm1$. For a positive change $L_v=L_{v-w}=0$. For a negative change $L_v=L_{v-w}=1$, with one unit on each die among the two positions. Also $L_{v-2w}=0$ since $X_{v-w}=L_{v-w}+L_{v-2w}$.

For $c=b^2$ we know $q>3f$. For $c=a^2-b$ we first record the possible earlier $d$. Suppose $q=2f+t<3f$. After the one copy of $d$, write $I,j',r,s,k$ for the counts of $a,b,c,e,T$ there. Since $\phi(d)=1-I-r-s$ is not a bit, $I+r+s\ge2$. Thus
$$
                 \gamma(d)=k-r-2s\le1,
$$
with equality requiring $r=2,k=3$. Indeed if $I=1$ then $k=0$ by $c+T>b$ and $e>c$. Otherwise $r+s\ge2$ and $k\le3$ by $2c+4T>1$.

If also $t<v+w$, (4) gives
$$
 \gamma(d)=2Y_t-J_t+J_{t-2w},\quad
 k=2X_t-L_t+L_{t-2w},\quad
 r\le L_t+L_{t-2w}-J_t-J_{t-2w}. \tag{5}
$$
The last inequality counts the possible earlier copies of $c$, each requiring $J_i+J_{i-2w}\ge1$ by parity in (4). The checker enumerates these six bits with $J_t\le\min(X_t,L_t)$, $Y_t\le X_t$, $J_{t-2w}\le L_{t-2w}$, and subtracts the allowed weights at $q$. Subject to §4, only $u=1$, $d=2-2a-a^2$, $k=2$ remains. In this temporary case every nonunit row has $PS$ count below three, and every row with $US$ positive and $PR,PD,PS$ absent has $PQ$ count at least two.

A negative change $\eta=-1$ with $v<f$ must have $U_v=J_{v-w}=1$. Indeed $J_v=1$ would give $\gamma(B_{2f+v})=-1$ with $k_v=1$. No earlier negative coordinate is possible since $Y_t=J_t+J_{t-w}$ for $t<v$, so this contradicts (5) or $q>3f$.

If $h=v+w<f$ in this negative case, $X_h=1$ and $Y_h=0$ since $U_v Q_{f+w}=1$. Also $\Omega_h=J_{v-w}-2=-1$, $[U\Omega]_h=L_{v-w}-2=-1$. Thus
$$
 \gamma(B_{2f+h})=-1-J_h,\quad k_h=1-L_h,\quad [US]_{2f+h}\ge1.
$$
This is impossible for $c=b^2$. For $c=a^2-b$ it forces $q=2f+h$ by the earlier-row check in (5). Enumerating $J_h\le L_h$ and this row gives only $u=1$, $d=1-2a^2$. The [exceptional-alphabet certificate](Last.md) excludes exactly this list.

## 7. A positive second change before the boundary

Suppose $h=v+w<f$ and $W_v=1$. As $L_v=L_{v-w}=0$, the quadratic coordinate at $2f+v$ is $2+J_{v-2w}$, so $B_{2f+v}=e$ by §6. At $2f+h$, equation (4) gives
$$
        \gamma(B_{2f+h})=2Y_h-J_h+2,\qquad k_h=2X_h-L_h+2.
$$
If the coordinate is one, then $J_h=L_h=X_h=1$ and $k_h=3$.

**First let $c=b^2$.** At both $2f+v$ and $2f+h$ there is exactly one $US$ pair. Indeed below $3f$ the quadratic equation gives $[UR+2US]_{2f+t}=k_t$, so each $e$ together with its two associated copies of $T$ costs $e+2T=a>1/2$. If the label at $2f+h$ is $c$ with $k_h=3$, the alternative to one $US$ pair would be three copies of $c$. But $3(c+T)=3b$ leaves $1-3b$ strictly between zero and $b$, too little for the other available terms $a,b$.

Put $n=3f+h$. Since $P=x^f U+x^{f+w}U+x^{f+v}$ through $f+v$, we obtain $[PS]_n=3$ from the two $US$ counts above and the label $S_M=1$. There is no $PD$ at $n$ since $h<f$. At $3f+v$ both $PR,PS$ are positive by $P_{f+v}R_{2f}$ and $P_f S_{2f+v}$. Only three of the 13 tables from §5 have an available row at $n$ with these $PS,PD$ counts, and all three require $q=y$. Thus the same three terms of $P$ give
$$
 [PD]_{4f+h}=[UD]_n+[UD]_{3f+v}+[UD]_y.
$$
For the three tables the pairs (minimum right side, maximum left side) are $(3,2),(3,2),(4,1)$, by the checker. This is impossible.

**Now let $c=a^2-b$.** We must have $B_{2f+h}=e$. Indeed if its quadratic coordinate were one, there could be no earlier copy of $c$ contributing at that total by the same parity bound as in (5), since $L_h=J_h=1$ and $L_{h-2w}=L_{v-w}=0$. Thus $d$ cannot first occur there, since that would require two copies of $c$. The label would have to be $c$ itself. Since any earlier $d$ has nonpositive quadratic coordinate, the three copies of $T$ would require at least one $e$ as well, contrary to $3T+c+e>1$. Larger quadratic coordinates force $e$ directly by §6.

The three first-die positions $f,f+w,f+v$ now give at least three copies of $ae$ at $n$. This already rules out $u=0$ by $3a(1-2T)>1$. It also excludes an earlier $d$ by the row check in (5). Thus $q>2f+h$. At each of $2f+v,2f+h$ there are just two copies of $T$ and one $e$, since a third $T$ would require another $c$ or $e$, again overfull. In particular $L_{v-2w}=0$ by (4) at $v$, and $X_h=L_h=0$ by $2X_h-L_h=0$.

We obtain $[PS]_n=3$ as in the first case and $[PD]_n=0$ by $q>2f+h$. We have $[PR]_n=0$ as well. In fact the three terms $x^fU+x^{f+w}U+x^{f+v}$ give zero using the $UR$ counts at $2f+h,2f+v$ and $R_M=0$. The remaining error in $P$ starts after $f+v$, so we may use $R=x^{2f}J$ below $M$. Its contribution is $X_h-L_h-L_{h-w}-J_w=0$.

The residual after $3ae$ is smaller than $4c$ and $a$. Its image under $\phi$ is four, so at least one copy of $d$ occurs and $\phi(d)\ge2$. Indeed the only other available terms $b,c,e,T$ have images $0,1,1,0$, fewer than four of $c,e$ in total can fit, and $\phi(d)$ cannot be a bit. The checker subtracts these possible terms and divides by every possible positive count of $d$, which must divide the three residual coordinates. Of six possibilities satisfying §4 and $\phi(d)\ge2$, none admits a row at $q+f$ with exactly one $ad$.

## 8. No second change before the boundary

We are left with $v+w\ge f$, allowing also the absence of $v$. Then $[(W-1)^2J]_t=J_{t-2w}$ for every $t<f$.

For $c=b^2$, a negative change at $v=f-w$ would force $U_v=1$ by §6, violating $[UQ]_{2f}=0$ because $Q_{f+w}=1$. Hence $[(W-1)^2J]_f\ge0$. Since $[WJ]_f=1$ by the linear coordinate of $c$ in (1), we obtain $\gamma(B_{3f})\ge3$ by expanding $HW^2$. This contradicts $q>3f$ from §5.

For $c=a^2-b$, each of the two $UQ$ pairs at $2f$ forces an $e$ at $3f$ paired with the same unit. Indeed for a contributing unit at $i$ put $t=f-i$. Then $0\le t<f$, $Y_t=1$, $J_t=0$ by $[UJ]_f=0$, and (4) forces $B_{2f+t}=e$. In particular $u=1$ by $2(1-2T)>1$. At $3f$ we also have $ac$, so $[PQ]_{3f}\le1$ by $2T+ac+2e>1$. Use
$$
 PQ=x^f(PJ+UQ)-x^{2f}UJ+(P-x^f U)(Q-x^fJ).
$$
At $3f$ the linear part contributes two. The correction is $[(W-1)^2 UJ]_f$, since both differences start after $f$ and the copies for $Q$ are valid below $2f$. It can be negative only if $2w<f$, $v=f-w$ and $W_v=-1$. Thus $U_v=J_{v-w}=1$ by §6, and the correction is $L_{f-2w}-2=-1$. In particular $[PQ]_{3f}=1$.

Now $[WJ]_f=-2$ by the linear coordinate of $c$. Therefore
$$
 \gamma(B_{3f})=1-4+J_{f-2w}-2=-4.
$$
This forces $q=3f$ by (5). At that total $T+ac+2e$ is already present. The residual has quadratic coordinate $-4$, exhausted by $d$, and is smaller than $b$, so $d=1-T-ac-2e=3a-4a^2$.

One $UQ$ pair at $2f$ uses $U_vQ_{f+w}$. Write the other as $U_i Q_{f+t}$ with $i+t=f$. We must have $t>v$. Indeed $Y_v=0$ by the negative change. If $t<v$, then $Y_t=J_t+J_{t-w}$ requires $J_{t-w}=1$, giving a second pair in $[UJ]_v$ in addition to $U_v J_0$. Thus $i<w$. As $S_{2f+t}=1$, we must have $P_{f+w+i}=0$ or there would be a second pair in $[PS]_y$ besides $P_f S_M$. But $P_{f+w+i}=1$ if $w+i<v$ by $U_i=1$ and the copies up to $v$. Hence $v\le w+i<2w$, or $3w>f$.

Below $2f+2w$, equation (4) now gives $R=x^{2f}J$ and $S=x^f(Q-x^fJ)$ since there are no negative quadratic coordinates there. At $4f$ we may therefore replace $R,S$ by these respective copies in terms multiplied by $P-x^fU$, since $3f+3w>4f$. It follows that
$$
 [PR]_{4f}=[UR]_{3f}+[PJ]_{2f}-[UJ]_f=0,\qquad
 [PS]_{4f}=[US]_{3f}+[PQ]_{3f}-[PJ+UQ]_{2f}+[UJ]_f=1.
$$
Also $[PD]_{4f}=1$ as $q=3f$. The checker verifies that this remaining list has no such row. This completes the proof.

## Reproduction

Run `python3 -B check_twofive.py` with [check_cone.py](check_cone.py), [integer_quad.py](integer_quad.py) and [last.json](last.json) alongside it. All use only the Python standard library. The finite tables use integer coordinates in $1,a,a^2$ with sign checks by rational bounds at the unique real root of $x^3+x=1$. At every residual the program enumerates all nonnegative counts of the available terms up to that residual. For exact equalities it can leave three independent counts to solve by Cramer's rule. [ConeEnergy.md](ConeEnergy.md) and [Last.md](Last.md) explain the other two exact verifications.

A [second implementation](independent.py) verifies all 123 sum rows and the full four-interval certificate separately.

This is a proposed written and computer-assisted proof for independent review. The unrestricted conjecture remains open in this argument.
