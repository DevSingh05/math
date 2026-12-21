# Simultaneous weights with a late first change

Continue [the simultaneous case](Simultaneous.md) and [the exclusion of single transfers](Transfer.md). We prove a further necessary condition when both secondary weights first occur at $2f$. The first change off the multiples of $f$ must occur **strictly between $f$ and $2f$**.

Write
$$
 A=F+aP+uR,\qquad B=J+bQ+cS+wW,\qquad b=1-a .
$$
The weights $1,a,a^2,u$ are independent. Use $n$ for the first nonmultiple where one of the ratios
$$
 t=P/F,\quad v=R/F,\quad q=Q/J,\quad s'=S/J,\quad z'=W/J
$$
has a nonzero coefficient. Put $Y=X^f$ for the polynomial variable $X$, and $D=FJ$. We suppose $n>2f$. By Simultaneous §4 and Transfer, the only case left is
$$
 [t]_n=[q]_n=1,\qquad [v,s',z']_{n+f}=(e,0,1),\qquad e\in\{0,1\}.
$$
There is no off-grid coefficient in $v,s',z'$ below $n+f$. No unit occurs earlier in the residue of $n$, and $P_n=Q_n=1$.

## 1. Recovering individual indicators from a doubled count

We have $D_{n-jf}=0$ for $j\ge0$. Indeed the row at $n$ is filled by the two primary weights. If a pair of units had sum $n-jf>0$ with $j>0$, both unit positions would be positive by the absence of earlier units in this residue. A contributing pair at $jf$ would transfer to another pair at $n$ by the copies below $n$, a contradiction. To see these copies directly, the positive grid positions below $n$ are free of units and filled by grid pairs, as in [the first-change argument](Simultaneous.md#1-the-first-departure). Multiplying a ratio back by its unit indicator therefore transfers the corresponding grid digits at all earlier positions.

At $2f$ the row contains just $ab,u,c$. Indeed the two primary indicators are copies of the units shifted by $f$ through that row except at $2f$ itself, where neither primary occurs, and $D_f=0$. At $n+f$ there are two products $ab$ and the secondary digits $e,0,1$. This follows by multiplying the ratios by $D$, using its zeros in that residue. The two products exclude a unit pair. Write
$$
 c=1-ab-u,\quad w=A_w+B_w a+2a^2-eu,\quad
 A_w=1-J_0,\quad B_w=-2-H,\quad H=I-J_0,\quad
 (I,J_0)=[PJ,FQ]_{n+f}.
 \tag{1}
$$
Here $I J_0=0$ by $a+b=1$. Also $W_{n+f}=1$, $R_{n+f}=e$, so $Q_{n+f}=eP_{n+f}=0$.

We claim that each of the three series
$$
       S/J,\qquad (W-YQ)/J,\qquad (R-eYP)/F
       \tag{2}
$$
has only grid terms strictly below $n+2f$. First compare the coefficients of $a,a^2,u$ in $(1+at+uv)(1+bq+cs'+wz')$, a rational series. Off the grid, $q=t$ below $n+f$, and below $n+2f$ one has
$$
           s'+2z'=2Yq,\qquad v=s'+ez'.
$$
In the quadratic coordinate $tq$ and $2Yq$ agree off the grid in this range since $2n>n+2f$. Every other nonlinear term includes a secondary ratio, so its first possible off-grid contribution is at or after $n+2f$.

In particular $(S+2W-2YQ)/J$ starts at $2f$ or later and has only grid terms below $n+2f$. At an off-grid index $k<n+2f$, the numerator is either zero or a copy of a grid digit of that numerator. Indeed only units at indices at most $k-2f<n$ in this residue can enter, and there is at most one by the first-change argument. The ratio digits at the relevant multiples equal the original digits since all needed positive grid units below $n$ vanish. Taking parity recovers the bit $S_k$ itself. Thus $S$ agrees through this range with $J$ times the grid part of $S$, proving the first claim of (2). The other two follow by the displayed equations and the agreement of $t,q$ off the grid below $n+f$.

## 2. The exact counts

Put
$$
 (i,j,r,s,z)=[PJ,FQ,RJ,FS,FW]_{3f},\quad
 (x,y,w_*)=[R,S,W]_{n+2f},\quad
 (P_3,Q_3)=[P,Q]_{3f},\quad (R_4,S_4,W_4)=[R,S,W]_{4f}.
$$
We have $ij=0$, $i\ge P_3$, $j\ge Q_3$. The counts $r,s,z$ are the indicator bits at $3f$ by (2) or the absence of earlier off-grid secondary terms, so $P_3+r\le1$ and $Q_3+s+z\le1$.

Here are the counts of the secondary weights paired with units and of all double-light products.
$$
\begin{array}{c|ccc|cccccc}
   &RJ&FS&FW&PQ&PS&PW&RQ&RS&RW\\ \hline
3f&r&s&z&0&1&0&1&0&0\\
n+2f&x+e I&y&w_*+J_0&I+J_0&1&1&1+e&0&0\\
4f&R_4+e(i-P_3)&S_4&W_4+j-Q_3&i+j&s&z&r&1&0
\end{array} \tag{3}
$$

For the first three columns at $k=n+2f$ or $4f$, multiply (2) by $D$ and compare with multiplication by the individual unit indicator. All terms at lower grid positions give zero in the difference, using $D_f=D_{2f}=0$ or the zeros in the residue of $n$. A term exactly at $k$ cancels in the difference. This proves the counts including any contributions from shifted copies. For $PQ$ use
$$
 PQ=Y(PJ+FQ)-Y^2 D+D(t-Y)(q-Y).
$$
The last summand starts too late since $2n>n+2f,4f$. The other products follow by multiplying the two ratios by $D$, using the first off-grid digits at $n,n+f$ and the grid digits through $3f$. In particular the term $ac$ at $n+2f$ excludes any unit pair there. Every row shown has total weight one.

## 3. Two coordinates determine the parameters

Write $m(Z)=Z^4-TZ^3+LZ^2-MZ+N$ for the minimal polynomial of $a$ and set $\lambda=L-T+1$. Then
$$
 T\in\{1,2\},\qquad U=\operatorname{Tr}u=Q_0-\lambda,\qquad Q_0\in\{1,2\}.
$$
This uses [the adjusted share bound](../cubic/Shares.md) and the multiplicity bound in [QuarticEarly §1](QuarticEarly.md). Explicitly, reversing the primitive part of the first die leaves just the second share at $2f$ in the crossed product. Its adjusted trace is four minus the multiplicity of a changed factor, or four if unchanged. The adjusted traces of $u,c$ sum to four and both are positive. Thus the first adjusted trace equals the multiplicity, at most two.

Set
$$
 a^3=A_0+B_0 a+C a^2+d u,\quad d\ne0,\qquad
 E=s+2z,\quad \tau=1+r-s-ez,\quad
 B_1=i-j+1-s+B_w z,\quad D_1=j+s-1+A_w z .
$$
The $3f$ equation reads
$$
         2au=a^3+(E-1)a^2+B_1 a+D_1+\tau u. \tag{4}
$$
Taking the trace of multiplication by $a$ gives $d=2(T-C)-\tau$. The $n+2f$ equation, after substitution of (4), gives two equations from the coefficients of $a^2,u$. With $h=2-e$ they are
$$
\begin{aligned}
 2H-h C &= y+2w_*-2-(1+e)E+e,\\
 eH-2h C &= -x+y+e w_*-(1+e)(1-\tau)-h(2T-\tau).
\end{aligned} \tag{5}
$$
Thus $H,C$ are fixed by the bits and $T$. In particular $hC$ and $d$ are integers.

Write $V=T-C$ and $\mu=C+E-1$. Multiplication of $a^3$ by $a$ gives
$$
 B_0=VC-L-d\mu/2,\qquad
 M=A_0+(dB_1-\tau B_0)/2,\qquad N=(\tau A_0-dD_1)/2 .
$$
Taking traces in the expression for $a^3$, using $\operatorname{Tr}(a^2)=T-2\lambda$ and $\operatorname{Tr}(a^3)=T-3T\lambda+3M$, gives
$$
 A_0=3dB_1/2-(3\tau/2+T)B_0+T(1-C)-3T\lambda+2C\lambda-dU .
$$

It remains to fix $i,j,\lambda$. Use $\ell,\chi$ for the coordinates of $a^2,u$ respectively. Multiplying (4) successively and taking the trace of multiplication by $u$ yields
$$
\begin{aligned}
 l_2=\ell(a^2u)&=(\mu T+B_0+B_1)/2,\qquad
 \chi(a^2u)=\mu d/2+V^2,\\
 l_3=\ell(a^3u)&=V l_2+\big(\mu(TC-L)+(B_0+B_1)C+A_0+D_1\big)/2,\\
 \ell(u^2)&=(l_3-C l_2-B_0\mu/2)/d,\qquad
 \chi(u^2)=U-(B_0+B_1)/2-l_2 .
\end{aligned}
$$
For those two coordinates the left side of the $4f$ row in (3) is
$$
\begin{aligned}
 \chi_4={}&R_4+e(i-P_3)-S_4-e(W_4+j-Q_3)
 +s(d-V)+z(2d-eV)\\
 &+r(1-V)+1-V+\mu d/2+V^2-\chi(u^2),\\
 \ell_4={}&S_4+2(W_4+j-Q_3)-i-j+s(C-1-\mu/2)\\
 &+z(B_w+2C-e\mu/2)-r\mu/2-\mu/2+l_2-\ell(u^2).
\end{aligned}
$$
Both must vanish. The first is affine in $i-j$ with slope $1+e$ and independent of $\lambda$. Thus $ij=0$ determines both counts. The second is now affine in $\lambda$ with slope $-1/4$. Indeed the slopes of $B_0,A_0,l_2,\ell(u^2)$ are $-1,\tau/2,-1/2,-1/4$. This step avoids any cutoff on the coefficients of the minimal polynomial.

## 4. Reproduction

Run [sim_double_late.py](sim_double_late.py) with Python 3. Equation (5) allows 29 choices of $(e,T,r,s,z,x,y,w_*)$ after the disjointness and integrality tests. With the remaining bits and $Q_0$, the equations at $4f$ leave 160 choices, 47 with integral $L,M,N$ and $m(0)m(1)\ne0$. The script reconstructs $u,c,w$ in the power basis and multiplies modulo $m$. At $n+2f$ and $4f$ it subtracts all terms in (3) from one. The remainder must be $i'a+j'b$ with nonnegative integers $i',j'$ and $i'j'=0$. Already the first of these tests leaves only
$$
 m(Z)=Z^4-Z^3+2Z-1,\qquad u=-1+a^2-a^3<0,
$$
a contradiction. The calculation uses only integer and rational arithmetic. This excludes $n>2f$ under the simultaneous hypotheses. The case $n<2f$ requires additional terms because $2n<n+2f$.
