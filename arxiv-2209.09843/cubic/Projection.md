# An obstruction from binary linear projections

Let $A=U+aP$ be one normalized die with weights $1,a$ where $0<a<1$, with the same conventions and orientation as [Basis.md](Basis.md). Let the other die be $B$ and suppose $C=AB$ is binary. There is no assumption on the number of weights of $B$. Put $K=\mathbb Q(a)$ and $T=\operatorname{Tr}_{K/\mathbb Q}(a)$.

**Proposed necessary condition.** We have $T\in\{0,1\}$. If $T=0$, then every rational-linear functional $\ell:K\to\mathbb Q$ sending $1$ to $1$ and all the positive weights of $B$ to bits must send $1-a$ to one. In particular such a functional cannot send $a$ to one.

To prove this, let $G=\gcd(U,P)$ be monic and write $U=G U_0$, $P=G P_0$. The primitive factor $A_0=U_0+aP_0$ has degree $m$ and rational conjugate product $N=\operatorname{Norm}(A_0)$. The conjugates are relatively prime by $\gcd(U_0,P_0)=1$ and divide $C/G$. Hence $H=C/(GN)$ is integral and monic of constant term one.

Write $U_0',P_0'$ for the reversals padded to degree $m$. By the rational reversal argument in [TwoFour.md, §1](TwoFour.md), valid in any degree, $U_0'=U_0$ through the first lighter index $f$, and $P_0'$ starts later. Indeed a difference below $f$ would be multiplied by $[K:\mathbb Q]>1$ on reversing $N$, contrary to binarity of $C N^*/N$. Equality at $f$ follows by reversing the rational part $G$ of $A$ and using the endpoint constraint. It follows that $[x^f](C N^*/N)=1-T$, a bit.

Now put $q_j=[z^j]\prod_{\sigma\ne\mathrm{id}}(1+\sigma(a)z)$ for embeddings of $K$. These lie in $K$ by division by $1+az$. With $d=[K:\mathbb Q]$,
$$
 \ell(B)=H M,\qquad M=\sum_{j=0}^{d-1}\ell(q_j)U_0^{d-1-j}P_0^j.
$$
The polynomial $M$ is monic of constant term one by $\ell(1)=1$, and is integral by division of the binary polynomial $\ell(B)$ by $H$. Since $q_1=T-a$, the reversal $M^*$ agrees with $M$ below $f$ and
$$
 [x^f](M^*-M)=\ell(a)-T.
$$
Reversing $M$ in $\ell(B)$ preserves binarity. From the other end, $B_{\deg B-f}=0$ by fullness at $\deg B$ since $A_f>0$. At that position $HM^*$ consequently has coefficient $T-\ell(a)$. This is nonnegative. Since $\ell(a)=1-\ell(1-a)\in\{0,1\}$, the claim follows.

This rule restricts the rational dependencies among the weights. It does not assert the existence of a binary projection when those weights are dependent.
