# Binary multiples of a coordinate polynomial

We give a proposed extension of the [binary projection obstruction](../cubic/Projection.md) to arbitrary normalized dice and to binary multiples. We use the rational reversal facts of [Trace.md](../cubic/Trace.md). Neither die is required to have independent weights.

Let $A B=C$ be binary, where $A,B$ are monic nonnegative polynomials of constant term one and at least one coefficient is fractional. Orient so the first fractional position $f$ from the left occurs before the first from the right. Write $a=A_f$, $b=B_f=1-a$, $K$ for the coefficient field, $d=[K:\mathbb Q]$ and $T=\operatorname{Tr}_{K/\mathbb Q}(a)$. As in Trace.md use $X^*=x^{\deg X}X(1/x)$.

**Proposition.** Suppose $\phi:K\to\mathbb Q$ is linear over $\mathbb Q$, $\phi(1)=1$, and $D\in\mathbb Q[x]$ has constant term one with $\operatorname{supp} D\subseteq\operatorname{supp} A$. If $D\phi(B)$ is binary, put $s=\phi(a)$. Then
$$
\begin{array}{c|l}
T=0 & D_f=s=0\\
T>0 & D_f\in\{0,1\},\quad s\in\{D_f,D_f+1\}.
\end{array}
$$
Here $D_f$ denotes the coefficient of $x^f$, taken to be zero if needed. The case $T=0$ forbids the full support mask of $A$ as a multiplier for *any* such coordinate polynomial. With $D=1$ it also implies that the weights of $B$ are dependent over the rationals, since otherwise one can assign $\phi(b)=0$ and bits on the remaining weights.

## The rational factor shared by the conjugates

Let $G$ be the maximal monic rational divisor of $A$, put $H=A/G$, and let $L$ be the monic least common multiple of the conjugates of $H$. The latter polynomial is rational by Galois invariance. It divides $C/G$, since every conjugate does. Hence $F=C/(GL)$ and $L$ are monic integral of constant term one, and
$$
 B=F(L/H),\qquad \phi(B)=F M,\qquad M=\phi(L/H).
$$
The monic rational polynomial $M$ has constant term one. It is integral whenever $D\phi(B)$ is binary, by Gauss's lemma applied to this product. The same is true of $D$, which is monic by the leading coefficient of the product.

We claim that $M^*-M$ vanishes below $f$ and has coefficient at $f$ equal to
$$
 s-\epsilon,\qquad \epsilon=\mathbf 1_{T>0}. \tag{1}
$$
Indeed $H,H^*$ agree below $f$ by the normalization in Trace.md, where it is also shown that all nonreciprocal irreducible factors $P$ appearing in the norm of $H$ have reversal ratio $P^*/P$ agreeing with one below $f$. These are precisely the nonreciprocal factors of $L$. The difference $H_f-H_f^*$ is $a+k$ for some integer $k$ by division by $G,G^*$, using $A_f^*=0$. In the norm of $H^*/H$ the coefficient at $f$ is therefore $-T-kd$. There is at most one contributing irreducible $P$ and its multiplicity $m$ in the norm is less than $d$. If present its first change must be $-1$ since $CP^*/P$ is binary and $C_f=1$. Put $m=0$ if absent. We have $T+kd=m\in\{0,\ldots,d-1\}$. Since $0\le T\le d$, we have $k=0$ if $T<d$ and $k=-1$ if $T=d$. The coefficient of $L^*/L$ at $f$ is $-\mathbf 1_{m>0}$ by simplicity of the nonreciprocal factors. Thus the reversal of $L/H$ changes the coefficient at $f$ by $a+k-\mathbf 1_{m>0}=a-\epsilon$, giving (1).

## Four bits

The coefficient of $D\phi(B)$ at $f$ is $D_f+1-s$, since no pair $(i,f-i)$ with $0<i<f$ contributes to the original product by fullness at $f$. The coefficient of $D^*\phi(B)$ at distance $f$ from the upper end is also easy to compute. It equals $[x^f]D\phi(B^*)=D_f$. Indeed $B_f^*=0$ by fullness at $\deg B$, and if $0<i<f$ and $D_i B^*_{f-i}\ne0$, the pairs $(i,\deg B)$ and $(f,\deg B-f+i)$ would give an overfull total. The first pair has weight one since $i<f$.

Independently reverse $D$ and $M$ in the binary product $D F M$. All four choices are binary. The two indicated coefficients before and after reversing $M$ must therefore give bits
$$
 D_f+1-s,\qquad D_f+1-\epsilon,\qquad D_f,\qquad D_f+\epsilon-s.
$$
These imply the proposition.

For the two-weight form $A=U+aP$ with $T=0$, take $D=U$ or $D=U+P$. Writing $Y_i=[x^i]PB$ at any occupied total, the conditions imply that neither of the following systems can be satisfied by a rational linear $\phi$ with $\phi(1)=1$:
$$
\begin{aligned}
 &\phi(a)=1,\qquad \phi(aY_i)\in\{0,1\}\quad\text{for every }i,\\
 &\phi((1-a)Y_i)\in\{0,-1\}\quad\text{for every }i .
\end{aligned}
$$
Indeed the first produces a binary $U\phi(B)$ and the second a binary $(U+P)\phi(B)$. Thus the test can use attainable shares at totals in place of the original weights.
