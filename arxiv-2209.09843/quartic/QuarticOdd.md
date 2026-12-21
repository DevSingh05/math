# The odd mixed coefficient in the second split

This completes the early exclusions under the hypotheses of [QuarticEarly.md](QuarticEarly.md). In particular the field has degree four, both lists of weights are independent, $f<p<2f$, and $1,a,u,a^2$ are independent. The last case to consider is $u+c=b$ and $\mu=-1$. By (9) there,
$$
  f=2d,\qquad p=3d,\qquad T=\operatorname{Tr}a=1.
$$
Use $x=a,\ y=c,\ z=u,\ b=1-x=y+z$ and write $X$ for the series variable. The polynomial variable in the minimal polynomial is denoted $Z$. Thus the dice are
$$
             F+xP+zR,\qquad J+bQ+yS+wW .
$$
Put $U=\operatorname{Tr}z$. The first share at $3d$ is $x+z$, so $U=0,1$. As before $m(Z)=Z^4-Z^3+LZ^2-MZ+N$ is the minimal polynomial of $x$. We know $J_d=1,F_d=0$.

## 1. The four-, five- and six-step coefficients

After splitting each one-light copy of $b$ into $y+z$, let $A,B,C$ count $x,y,z$ respectively at $4d$ and let $A',t,r$ count them at $5d$. Equation (3) of QuarticEarly gives $[FW]_{5d}=0$. The rows are
$$
 \begin{aligned}
 Ax+By+Cz+w+xb&=1,\\
 A'x+t y+r z+zb+xy&=1 .
 \end{aligned}
 \tag{1}
$$
We have $C\ge1$ by the labels at $3d,d$, hence $AB=0$. Write $j$ for the actual count of $b$ at $5d$, so $0\le j\le\min(t,r)$.

We need that the actual count of $b$ at $4d$ is zero. Put $p_0=P/F,\ r_0=R/F$. We have $p_0=X^{2d}+O(X^{3d+1})$ by the copies in QuarticEarly and $F_d=0$. Through degrees less than $4d$,
$$
           (Q+S)/J=p_0,\qquad S/J=r_0 .
$$
Through degrees less than $6d$, $W/J=p_0^2-p_0r_0$. For $0\le i<d$ put $\delta_i=[J(p_0-X^{2d})]_{3d+i}$. Then
$$
 Q_{3d+i}=J_{d+i}+\delta_i-S_{3d+i},\qquad
 W_{5d+i}=J_{d+i}+2\delta_i-S_{3d+i}.
$$
Thus $Q_{3d+i}=1$ requires $\delta_i\le0$ and $J_{d+i}=1$. We conclude $[FQ]_{4d}\le [FJ]_{2d}=0$, since $Q_{4d}=0$ and the earlier primary copies hold. The adjusted trace at $4d$ therefore gives
$$
                   Q_0=A+UC+L\in\{1,2\}.
 \tag{2}
$$

The second row in (1) gives
$$
        2xz=-x^2+I x+\beta z+D,\qquad
        I=1+A'-t,\quad \beta=1+r-t,\quad D=t-1,
 \tag{3}
$$
with $\beta$ odd by (9) of QuarticEarly. Write $\gamma=\ell(z^2)$ for the coordinate of $x^2$ in $1,x,z,x^2$. At $6d$ we claim
$$
                 e=W_{6d}=2A-B-C+\gamma+\beta/2.
 \tag{4}
$$
Indeed through the relevant degrees,
$$
 \begin{aligned}
   (Q+S)/J&=p_0+(B-A)p_0^2+O(X^{5d}),\\
   S/J&=r_0+(B-C)p_0^2+O(X^{5d}),\\
   W/J&=p_0^2-p_0 r_0+\gamma r_0^2+(\beta/2)p_0^3+O(X^{7d}).
 \end{aligned}
$$
Use (2) and (6) of QuarticEarly for these expansions, noting $x^2=w+A+(C-1-A)b+(B-C)y$. Thus $[Jp_0]_{4d}=A-B$ and $[Jr_0]_{4d}=C-B$. The square of $p_0-X^{2d}$ only begins after $6d$, giving (4).

## 2. An adjusted trace at $5d$

Define
$$
   q_X=A'+U(r-j)+L-\operatorname{Tr}(xz),\qquad
   q_Y=4-U-q_X.
$$
Taking traces in (3) gives
$$
                2q_X=A'-3t+4+U(t+r-2j-1).
 \tag{5}
$$
The crossed orientation and the norm identity (15) of [QuarticSplit.md](QuarticSplit.md) apply here. We give the details determining the needed digits. In this section $\widehat c$ denotes the digit at $5d$ of the product with both primitive parts reversed, and $j_1,j_2$ are the digits of the two rational reversal groups of multiplicity one and two on the first die.

The opposite orientation starts at $f'>f$ with $x,b$, the only complementary pair. Its first further weight cannot occur before $3d$. Indeed if it occurs before $2f'$ then its split is forced to be $z+y=b$, and the same parity argument (6)–(9) of QuarticEarly forces its index to be $3f'/2>3d$. That argument only needs the already known trace and the integral coordinates. Hence at $5d$ all double products of the opposite orientation are $xb$, say $k'$ copies. The same holds for double products in each crossed orientation.

All unit transfers and the proof of (15) in QuarticSplit use only the early rows and hold here. The sole required change to its evaluation is the first primary count. In the unhatted row $[P(Q+S)]_{5d}=[PS]_{5d}=1$, $[RS]_{5d}=0$, so the quadratic correction in (15) from this orientation is $-L+\operatorname{Tr}(xz)$. The hatted correction is $-Lk'$, and the crossed corrections cancel the crossed double products since both use only the primary pair. Also
$$
                     j_1+j_2=1+\widehat c-U .
 \tag{6}
$$
To verify this use the identity in the proof of (15), with $Z_1,Z_2$ the changes made by the two groups. The correction to the sum of the binary digits is $-[Z_1 Z_2/(AB)]_{5d}$, where $AB$ here means the true product of the dice. Below $4d$ the changes are the differences between hatted and unhatted nonunit row indicators grouped by first-share trace. If $U=0$ all early rows have trace one. If $U=1$ the first row of trace two is at $3d$ with negative change, and the first change of trace one is the negative change at $2d$. This proves (6).

If the first share at $5d$ is positive, the opposite orientation has no unit pair or second share there by crossing. No combination just of $x,z,xb$ can give one by independence. Thus $\widehat c=k'=0$, and (15) gives
$$
               q_X=1+j_1\in\{1,\ldots,2-U\}.
 \tag{7}
$$
If the first share vanishes, $A'=0,r=j$ and the second share is positive. The opposite orientation can only have a second share and $k'$ copies of $xb$. If its digit is one, comparison of the $x^2$ coordinate forces $k'$ copies of $w$. The $x$ coordinate in $x,y,z$ after substituting (1) requires $k'(1-A)=1$. Thus $k'=1,A=0$, and the other two coordinates require $B\ge C$, since the opposite second share besides $w$ comes only from $b,y$. The parallel trace identity for this crossed product gives
$$
 q_Y=2+\widehat c+j_2-Lk',\qquad
 q_X=2-U-\widehat c-j_2+Lk'.
 \tag{8}
$$
For clarity, the identity for the other crossed product has linear part twice the original binary product plus the hatted binary product plus the second reversal group, and the same quadratic correction as (15). This follows by expanding the norm with exponents one and two. The sum $4-U$ of our two adjusted traces also follows directly from (1) since $\operatorname{Tr}(zb+xy)=U+2L-2\operatorname{Tr}(xz)$.

### Classifying the counts

For $U=0$, (7) would give $A'=3t-2$ or $3t$. If $t>0$ then $A'\ge2$ is impossible, since $A'x+t y+r z<2x-x^2+(1-2x)y$. The case $A'=t=1$ would have $r=0$, since all three positive counts overfill the row. This gives even $\beta$. Thus a positive first share needs $A'=t=0$ and $r$ even positive. With vanishing first share, (8) would give $q_X\ge1$, using $L=Q_0$ when $\widehat c=1$. This is impossible as $t$ must then be positive and even by (5).

For $U=1$ and a positive first share, (7) gives $A'+r+1=2(t+j)$. If $A'>0$ then $j=0$ and $t>0$, impossible as above. Hence
$$
                   A'=0,\qquad r=2t+2j-1,\qquad t\ge1\ \text{odd}.
 \tag{9}
$$
Odd $t$ follows from odd $\beta$. If instead the first share vanishes, then $A'=0,\ r=j$. Equation (5) gives $2q_X=3-2t-j$. Thus $j,t$ are odd and positive by integrality and odd $\beta$. Equation (8) with (6) requires $\widehat c=1$, since otherwise it gives $q_X=1$. Consequently
$$
      A=0,\quad B\ge C,\quad C=Q_0-j_2+t+(j-3)/2.
 \tag{10}
$$
In fact $C\le t$. We have $C b<1$, while $t b\ge t y+j z=1-zb-xy>1-b$. This proves the claim, so $j\le3$.

## 3. The norm and a real identity

Put
$$
 R_0=-\beta^2+2I\beta+4D,\qquad
 q=1-4\gamma=1-4e+8A-4B-4C+2\beta .
$$
Then $q\equiv3\pmod4$. By (8) of QuarticEarly,
$$
 q\mid R_0,\qquad R_0\ne0,\qquad
 \operatorname{Norm}(2x-\beta)=R_0^2/q .
 \tag{11}
$$
Indeed $\chi(z^2)=U-I+1/2$ by the trace of multiplication by $z$. Since $x^3-z^2$ has integral coordinates, $2\chi(x^3)$ is integral. This proves the divisibility via (8) there.

We will use the real equation
$$
 4L=-3\beta^2+4\beta b+4xb+
                \frac{H(4U+2-8I+4\beta-H)}{q},
 \qquad H=\beta-2I+4z+2x.
 \tag{12}
$$
For verification, $(2x-\beta)H=R_0$ by (3). Put $\nu=R_0/q$. Taking the trace of $4z=-2x+2I-\beta+R_0/(2x-\beta)$ and using (11) gives
$$
 \begin{aligned}
 8M&=4\beta^3-6\beta^2+8L\beta+(4U+2-8I+4\beta)\nu,\\
 16N&=R_0\nu-\beta^4+2\beta^3-4L\beta^2+8M\beta.
 \end{aligned}
 \tag{13}
$$
Now write the equation for $2x-\beta$ and divide by its square. Its linear coefficient is $-(4U+2-8I+4\beta)\nu$ and the constant is $R_0\nu$, giving (12).

If $U=0$ we know $\beta=1+r\ge3,I=1,D=-1$. Since $rz<1$, we have $0<4z+2x<3$. The numerator in (12) is strictly between zero and $3\beta^2$, and a positive $q$ is at least three. Thus $4L<-2\beta^2+4\beta+1$. This forces $A>\beta^2/2-\beta+3/4$ by (2), so $B=0$. By (1), $C<\beta$ since $Cz<1-xb=(\beta-2x)z$. Consequently
$$
             8A-2\beta+1\le q\le |R_0|=\beta^2-2\beta+4 ,
$$
which contradicts the lower bound on $A$ for $\beta\ge3$.

It remains that $U=1$. All counts have $A'=0$. Put
$$
       w_0=\beta+2t,\qquad \eta=z-y,
       \qquad P_0=(w_0+2\eta)(3w_0-2-2\eta).
$$
Then $R_0=-(\beta-2)w_0-4$ and $P_0$ is the numerator of the fraction in (12).

For (10) we have $q<0,w_0=1+j+t\ge3$ and $P_0>0$. If $t\ge5$, then $\beta=1+j-t\le4-t<0$, whence $4(1-t)\le 4L<-3(t-4)^2+1$. This forces $t\le7$. For (9) with $t=1$ we have $r=1,3$ and $|P_0|<105$ since $w_0\le5$. Thus $4L>-132$ and $A+C\le35$.

## 4. Bounding the last family

Take (9) with $t\ge3$. Then $t\le\beta=t+2j\le3t$, $w_0\le3\beta$ and $b<1/t$ by (1). Therefore $A=0$. If $q<0$, substitution of $4L=4Q_0-4C$ and the formula for $q$ into (12) gives
$$
 4B=-3\beta^2+4\beta b+4xb+P_0/q-4Q_0-q+1-4e+2\beta .
$$
Using $-q\le(\beta-2)w_0+4$ from (11), this implies
$$
                   4B<-4j\beta+8j/t-4t+6<0 ,
$$
impossible.

Hence $q>0$ and $C\le(\beta-1)/2$. In (12),
$$
 3\beta^2+4L-4\beta b-4xb>\tfrac32\beta^2,\qquad
 0<P_0<28\beta^2.
$$
Indeed $L\ge1-(\beta-1)/2$ and $|\eta|<1/3$. It follows that $q\in\{3,7,11,15\}$. The integer
$$
 F_0=4Lq+3\beta^2q-3w_0^2+2w_0
     =4\beta b q+4xbq+4(w_0-1)\eta-4\eta^2
 \tag{14}
$$
is a multiple of four by odd $\beta,w_0$ and $q\equiv3\pmod4$. Since $b<1/t,\ w_0\le5t$, the right-hand side gives $|F_0|<221$.

Suppose $t\ge200$. Put $R_1=\beta q-w_0^2/\beta$. We have $|R_1|<13$ by $3\beta R_1=F_0-4Lq-2w_0$ and $|L|\le\beta/2$. Also
$$
 \frac{F_0}{4}=\frac{2w_0}{\beta}(1+x\eta)
               +R_1 b+ qxb-\eta-\eta^2.
$$
For this equality use $ty+(\beta+t)z=1+x\eta$ from (1). Hence
$$
 \left|F_0-\frac{8w_0}{\beta}\right|<142/t,\qquad
 8\left|\sqrt q-\frac{w_0}{\beta}\right|
    =\frac{8|R_1|}{\beta(\sqrt q+w_0/\beta)}<32/t
$$
using $w_0/\beta\ge5/3$. In particular $|F_0-8\sqrt q|<1$. But each of $8\sqrt3,8\sqrt7,8\sqrt{11},8\sqrt{15}$ is more than one away from every multiple of four, as follows by squaring. This proves $t<200$.

## 5. Exact arithmetic

Run [quartic_odd.py](quartic_odd.py) in Python with assertions enabled. It covers (10) with $t\le7,j=1,3$, then (9) with $t=1,A+C\le35$, and finally (9) with odd $3\le t<200$. In the first two cases it uses the divisors in (11). In the last case it uses the four choices of $q$ and the interval for $L$ from $|F_0|<221$. In all branches $B$ is determined by the formula for $q$. Possible duplicates do not affect exclusion.

The 397 integral candidates with nonzero $m(0),m(1)$ are checked by interval bisection in $0\le x\le1$. The check bounds each term of the quartic separately. On intervals where $\beta-2x$ is bounded away from zero it also uses
$$
              z=\frac{x^2-(t-1)(1-x)}{\beta-2x},\qquad y=1-x-z
$$
and discards impossible shares by $Ax+By+Cz+xb<1$. All bounds use exact rational arithmetic. The recursion asserts failure if it ever reaches depth twenty without an exclusion. It excludes every interval.

This completes the second odd split. Together the quartic notes treat $p<2f$ when $1,a,u,a^2$ are independent. They do not yet exclude a quadratic expression for $u$ in this range, or a first secondary weight at or beyond $2f$.

