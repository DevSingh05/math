# Reversing a shared divisor in a binary submask

This gives a second extension of the [projection obstruction](Multiple.md). It also gives an inequality when the coordinate polynomial is only integral. Use normalized $AB=C$ as in that note, with first fractional index $f$ on the left preceding the first on the right. Let $a=A_f$, $b=B_f=1-a$, $K$ the field of all labels, $d=[K:\mathbb Q]$, and $S=\operatorname{supp} A$. Assume $\operatorname{Tr}_{K/\mathbb Q}(a)=0$.

**Proposed proposition.** Choose a rational linear functional $\phi_s:K\to\mathbb Q$ independently for each $s\in S$. Suppose
$$
 X=\sum_{s\in S} x^s \phi_s(B)
$$
is integral. Then
$$
 \sum_i X_i(X_i-1)\ge (\phi_f(1)-\phi_0(a))^2. \tag{1}
$$
In particular, if $X$ is binary then $\phi_f(1)=\phi_0(a)$ and $X_f=X_0$. For a die $A=U+aP$, take $\phi_s=\psi$ on the lighter positions and zero elsewhere. **Every binary polynomial of the form $P\psi(B)$ must have $\psi(1)=0$**. Thus if $Y_i=[x^i]PB$, there is no rational linear map sending $1$ to one and every attained $Y_i$ to a bit.

## Proof

Let $F$ be the maximal monic rational divisor of $B$, and $N=B/F$. Write
$$
 B^\dagger=F^*N,\qquad C^\dagger=AB^\dagger=CF^*/F.
$$
By [Trace.md](../cubic/Trace.md) with the dice exchanged, $N,N^*$ agree below $f$. Their difference at $f$ is $b+k$ for an integer $k$. In the ratio of the norms of $N^*$ and $N$, the coefficient at $f$ is $-d-kd$ of absolute value below $d$, since $\operatorname{Tr}(b)=d$. Thus $k=-1$ and $N_f-N^*_f=-a$. Consequently $B^\dagger$ agrees with $B^*$ below $f$ and $B^\dagger_f=-a$, using $B_f^*=0$. By rational reversal $C^\dagger$ is binary. At $f$,
$$
 C^\dagger_f=0,\qquad
 X^\dagger_f=\phi_f(1)-\phi_0(a),
 \qquad X^\dagger=XF^*/F=\sum_{s\in S}x^s\phi_s(B^\dagger).
$$
Indeed $A_s B^*_{f-s}=0$ for $0<s<f$ by crossing back to the original product, as in Multiple.md. Also $X^\dagger$ is integral since every coordinate polynomial is divisible by $F$ over the rationals and $X$ is integral.

We have $\operatorname{supp}X\subseteq\operatorname{supp}C$ by positivity of the original dice. Reversing a common factor preserves the coefficient inner product of any two multiples. Hence
$$
 \sum_i X_i(X_i-1)=\langle X,X-C\rangle
 =\langle X^\dagger,X^\dagger-C^\dagger\rangle
 \ge \sum_{i:C^\dagger_i=0}(X^\dagger_i)^2.
$$
The final inequality holds termwise since $X^\dagger$ is integral. This proves (1). In the binary case $X_f=\phi_f(1)+\phi_0(b)=\phi_0(1)=X_0$.

## More forced zeros for the two-weight case

Suppose $A=U+aP$ as above, and $J^*$ is the reversed unit indicator of $B$. The right hand side of (1) for $X=P\psi(B)$ can be strengthened to
$$
 \psi(1)^2 \sum_{i<2f}([x^i]P J^*)^2. \tag{2}
$$
Indeed $X^\dagger_i=\psi(1)[x^i]P J^*$ for $i<2f$. At such a position occupied by $P J^*$ the product $AB^*$ has coefficient $a[x^i]P J^*$, since no two light labels can occur together and a pair using a first-die unit would cross back to an overfull unit pair in $C$. Thus its trace is zero. In the notation of [Trace.md, the second coordinate](../cubic/Trace.md), the quantity $q_i$ for this mixed product equals that trace for $i<2f$. If $C^\dagger_i=1$ then $q_i\ge1$, since at most one reversal changes that bit and its multiplicity is strictly below $d$. Thus $C^\dagger_i=0$, proving (2).

The argument with the common divisor also applies to positions of any binary product where a rational flip is known to create zeros. Formula (1) gives a necessary condition independently of the number of weights.
