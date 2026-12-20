# How close can one lighter label be to an endpoint?

**Proposed necessary condition.** Suppose a finite integer die with exactly one label of smaller positive probability, and all remaining labels equally likely, has an independent finite integer partner giving a sum uniform on its support. Translate the first support to start at zero and reflect both supports so the lighter label is closer to zero. Write $m$ for the span, $t$ for the lighter label and $r$ for the first gap between maximum-weight labels. Then
$$
 mr < 9t^2 .
$$
This holds for arbitrarily many maximum-weight labels and with no bound on the partner. For instance a support with first gap 100, a lighter label at 150 and span at least 2,025 is excluded, regardless of the positions of the remaining maxima. The bound is scale invariant.

There are further restrictions involving the algebraic degree and the number of runs, defined below. Section 5 strengthens the asymptotic bound when $t/r$ is large. It excludes all sufficiently long spans for fixed $t/r$. It does not settle the unrestricted [Letac problem](https://arxiv.org/pdf/2209.09843).

## 1. Notation and inputs

We use [One lighter label in Letac's dice problem (OL), Theorems 1–3 and Lemma 6](https://hexagonmath.org/pdf/2612.03716v1) and the [four-unit case](Proof.md). Hence the unit positions, meaning positions of maximum weight, form a symmetric set $S$ with at least five members, least gap $r$, and endpoints $0,m$. We have $r<t<s=m-t$ and $s>2r$ since $m\ge4r$. Also $t\ne2r$ because then $s=(m-r)-r$ is a difference of units, whereas $s$ has positive partner weight after reflection. Write $\delta=s-t$. Denote by $c$ the number of runs of units at spacing $r$, so a gap strictly larger than $r$ starts a new run.

Let $U=\sum_{u\in S}x^u$, and $C=(U+a x^t)B$, with $B=\sum b_i x^i$ the normalized partner, $0<a<1$ irrational, and $C$ binary. The unit matrix in OL Lemma 6 gives $b_{t+r}=a$ and $b_{t-(u-v)}=0$ for all units $u>v$. We use zero for coefficients at negative indices. Below $t$ the coefficients of $B$ are binary.

Use the same conjugate product $G$, reversal $J$, difference $Z=J-C$ and identity (1) as in the [five-label note, §§1–2](Proof.md). None of those definitions requires exactly four units. In particular
$$
 \begin{aligned}
 1/G(z)&=1-z+f z^k+b z^{k+1}+\cdots,\qquad 4\le k<\deg_{\mathbb Q}(a),\quad f\ne0,\\
 E&=UZ+x^t C-x^s J
   =\sum_{i\ge k}[z^i](1/G)\,U^{1-i}(x^{it}C-x^{is}J).
 \end{aligned} \tag{1}
$$
The integer $b$ here is a series coefficient, distinct from the partner weights $b_i$. Our two intermediate claims are
$$
 (k-1)(k-2)\le4c+4,\qquad s\le(k+1)t+r. \tag{2}
$$

Two facts about zeros will be useful. Put $T=C/U$, $D=J/U$, $n=kt$.

1. If $b_i=0$ and $i<dt$, where $d=\deg_{\mathbb Q}(a)$, then $T_i=0$. Indeed expansion of $C/(U+a x^t)$ gives $b_i$ as a polynomial in $a$ of degree below $d$, with constant coefficient $T_i$.
2. If $i<s$, then $Z_i\le0$. To see this use $C=U^d G(x^t/U)H$ and $J=U^d G(x^s/U)H$. If $C_i=0$ then $b_{i-u}=0$ for every $u\in S$. As in [OL (3)](https://hexagonmath.org/pdf/2612.03716v1#page=4), the coefficients of $G(z)/(1+az)$ are a rational basis by triangularity in $1,a,\ldots,a^{d-1}$. In the corresponding expansion of $B$ its first coordinate polynomial is $P_0=U^{d-1}H$. Thus $[x^{i-u}]P_0=0$ for every unit $u$. Below $s$, $J$ agrees with $UP_0$, giving $J_i=0$.

## 2. Bounding the departure index

Set $e=[x^{2r}]U$, $g=J_{r-k\delta}$, $I=J_{2r-k\delta}$ and $V=C_{2r-t}$. The only possible units through $2r$ are $0,r,2r$. As in the five-label proof,
$$
 C_{n+jr}=C_{n-t+jr}=1\quad (0\le j\le2),\qquad C_{n+t}=C_{n+t+r}=1.
$$
The only changed support test is $[x^{2r}]C/U^k=C_{2r}-k(1+e)+\binom{k+1}2>0$.

For $\Delta_i=E_i-E_{i-r}$ we have $|\Delta_i|\le M=2c+1$ at $i=n+2r$ and $i=n+t+r$. This follows from (1), because $(1-x^r)U$ has just two signed endpoints per run, the two $C$ terms cancel and the two $J$ terms differ by at most one. The first of these comparisons is
$$
 \Delta_{n+2r}=\left(\binom k2-1-(k-1)e+C_{2r}-I+kg\right)f+bV. \tag{3}
$$
The reversed $b$ term vanishes since $2r-t-(k+1)\delta<0$.

If $V=0$ the parenthesis is at least $\binom{k-1}2-1$, using $C_{2r}\ge e$. This proves the first part of (2).

**If $V=1$**, we have $t<2r$, $b_{2r-t}=1$, $C_{2r}=1$, $e=0$ and $b_{2r}=1-a$. We claim $m+r\ge n$. Otherwise for every $i<n$,
$$
 Z_i=D_{i-s}-T_{i-t},
$$
by dividing (1) by $U$. At $i=m+r-u$ for $u\in S$ we show $Z_i\le0$. This is automatic if $C_i=1$. If $u=0$, indeed $C_{m+r}=1$ via unit $m-r$ and $b_{2r}$. If $C_i=0$ then $b_{i-t}=0$ and hence $T_{i-t}=0$. For $u>r$, $D_{i-s}=D_{t+r-u}=b_{t-(u-r)}=0$ by the unit matrix. For $u=r$ we use $D_t=0$ from $J_t=0$ and $D_{t-v}=b_{t-v}=0$ for every positive unit $v$. This proves the claim about the signs. At $u=m-r$ the sign is strict since $Z_{2r}=b_{2r-s}-b_{2r-t}=-1$. Finally $J_{t+r}=1$ by $Z_{t+r}=b_{r-\delta}-b_r\ge0$ and $C_{t+r}=1$. Thus $E_{m+r}<0$, a contradiction.

It follows that $\delta\ge(k-2)t-r>r$. We now have
$$
 \Delta_{n+2r}=\binom k2 f+b,\qquad
 -\Delta_{n+t+r}=k b+(k-1)f.
$$
For the second identity expand (1) at $n+t$ and $n+t+r$. Any extra unit $u$ between $2r$ and $t+r$ samples $C_{t+r-u}=b_{t-(u-r)}=0$. The terms on the reversed side are too late. Eliminating $b$ gives
$$
 \left(k\binom k2-(k-1)\right)|f|\le (k+1)M .
$$
The factor in parentheses is at least $(k+1)(\binom{k-1}2-1)$, proving the first bound of (2) also in this case.

## 3. A long initial comparison cannot persist

Suppose $s>n+t+r$. Then $Z_i\le0$ and $E_i\le1$ for $i<s$ by §1. Since $E_{n+r}=-(k-2)f$ and $E_n=f$, we get $f=1$.

If $V=1$, then $E_{n+2r}=\binom{k-1}2+1+b\le1$, so $b\le-3$. But $E_{n+t+r}=2-k-(k-1)b>1$ as in §2, impossible. Thus $V=0$. If $e=0$ we now have $E_{n+2r}\ge\binom{k-1}2>1$. If $e=1$ then $C_{2r}=1$ and $E_{n+2r}=\binom{k-2}2$. Hence only $k=4$ and $e=1$ remain.

In this case, for $0\le i<t$,
$$
 E_{n+i}=[x^i]C/U^3=[x^i]B/U^2\le1. \tag{4}
$$
**Every multiple of $r$ below $t$ is a unit.** Suppose $jr<t$ is the first missing multiple. Then $j\ge3$. The run from zero through $(j-1)r$ has no other units interspersed, by the minimal gap. Through degree $jr$, $U$ is the truncated geometric series $(1-x^{jr})/(1-x^r)$. The coefficient on the right of (4) is
$$
 b_{jr}-2b_{(j-1)r}+b_{(j-2)r}+2b_0\ge2
$$
since $b_{(j-1)r}=0$ by fullness. This is impossible. In particular $1/U$ agrees with $1-x^r$ below $t$. All units below $t$ are in this run by the minimum gap. Put $p=\lceil t/r\rceil$, so the run ends at $(p-1)r$ or later. We do not assume that $pr$ itself is a unit.

**Three isolated units.** We have $E_n=1$, $E_{n+r}=-2$, $E_{n+2r}=1$. In each case the $C$ term of (1) equals one and the $J$ term is absent. All sampled changes are nonpositive. Therefore
$$
 Z_{n-u}=Z_{n+2r-u}=0\quad(u\in S),
 \qquad\#\{u\in S:Z_{n+r-u}=-1\}=3.
$$
Each of the three units $u$ is isolated at spacing $r$, since either $u-r$ or $u+r$ in the set would force the change to be zero by one of the two surrounding comparisons. Thus $u>t$. Indeed the initial run has at least two members and its last known member $(p-1)r$ forbids any further unit before $pr\ge t$.

**The three changes cannot coexist.** For each such $u$ put $i=3t+r-u$, $j=i-t$. We have $i<3t$ and $j<t+r$. Dividing (1) by $U$ below $n$ gives $Z_{t+i}=-T_i$ there, since $s>n$. Thus $T_i=1$ and, by the same argument, $T$ is binary below $3t$.

We claim $T_j=0$. For $j<t+r$, division gives $T_j=b_j+a b_{j-t}$ because $B/U$ agrees with $B$ below $r$. Here $b_{j-t}=b_{t-(u-r)}=0$ by the unit matrix. If $T_j=1$ then $b_j=1$, overfilling $j+u=2t+r$, which already receives $a b_{t+r}=a^2>0$.

The expansion of $B$ now gives
$$
 b_i = T_i-a[x^j]T/U + a^2[x^{j-t}]T/U^2
     = 1-a[x^j]T/U.
$$
Indeed $j-t<r$ and $T_{j-t}=b_{j-t}=0$. Terms of higher degree cannot enter since $i<3t$. Through indices strictly below $t+r$, the inverse of $U$ is
$$
 1/U\equiv 1-x^r+x^{pr}-\sum_{v\in S,\,pr\le v<t+r}x^v
 \pmod{x^{t+r}}.
$$
To see this multiply $U$ by $1-x^r$. All new terms after the constant have degree at least $pr\ge t$, and their products with $x^r$ and each other are beyond the cutoff. Consequently
$$
 [x^j]T/U\le T_{j-pr}=b_{j-pr},
$$
since $T_j=0$, $T$ is nonnegative below $3t$ and $j-pr<r$. Each right side is binary. At most one of the three can be one because all the corresponding weights contribute via their respective units at the **same** total $j-pr+u=2t+r-pr$. Thus at least two of the three $b_i$ are at least one. They contribute at the same total $i+u=3t+r$, which is impossible. This proves the second inequality in (2).

## 4. Consequences

Here we count only those units that can contribute to the two differences in §2. Write $T_0=t/r>1$ and $M_0=m/r$. For either index $i=n+2r$ or $i=n+t+r$ we have $i\le(k+1)t+r$. The contribution of unit $u$ is
$$
 Z_{i-u}-Z_{i-u-r}.
$$
It vanishes for $u>i-t$ by (1) or the reversal formula, since $Z$ vanishes below $t$. Its absolute value is at most one when $u>i-s$, since both entries are then nonpositive by §1. All other contributions have absolute value at most two. The number of units at most $x$ is at most $\max(0,1+x/r)$ by the gap condition. Including the single bit difference from $J$ gives the bound
$$
 M'=kT_0+3+\max(0,(k+2)T_0+2-M_0).
$$
Replacing $M$ in §2 by this bound gives
$$
 (k-1)(k-2)\le 2M'+2,\qquad M_0\le(k+2)T_0+1.
$$

Suppose $M_0\ge9T_0^2$. Then $9T_0< k+3$ and $k\ge7$ since $T_0>1$. We have
$$
 M'\le\max\left(\frac{k(k+3)}9+3,\frac{(k+1)^2}9+5\right)
$$
by completing the square in $(2k+2)T_0+5-9T_0^2$. For $k\ge7$ both terms are strictly smaller than $(k-1)(k-2)/2-1$. This is immediate on substituting $k=7+j$ and comparing coefficients for $j\ge0$. This contradiction proves $mr<9t^2$.

The [Lean file](Spacing.lean) checks the integer elimination, two early coefficient inequalities and the last real inequality from the displayed hypotheses. The power series and support arguments are written mathematics. The result is conditional on the cited prior theorems in exactly the same way as the [five-label proof](Proof.md). The unrestricted conjecture remains open here.

## 5. Growth for large $t/r$

In fact, as $T_0=t/r$ tends to infinity, the necessary bound is
$$
 m/t=O\left((\log T_0/\log\log T_0)^2\right).
$$
This also limits the number of runs needed to test for given $t/r$, since $c\le1+m/r$.

Here is an explicit version convenient for using the bound. For each integer $j\ge1$ with $jr<t$ and $4j^2\le k-1$,
$$
 \binom{k+j-2}{j}\le \tfrac32(kT_0+2). \tag{5}
$$
Read (1) at $n+jr$. Only the first departure term is visible, giving $f$ times the coefficient of $x^{jr}$ in $(C-x^{k\delta}J)U^{1-k}$. Put $Q=U-1$. In the negative binomial expansion, the term in $Q^j$ contributes exactly $(-1)^j\binom{k+j-2}j$, because $Q$ begins with $x^r$ and the other factor has constant term one. No higher term contributes.

For $\ell<j$, the coefficient from $(C-x^{k\delta}J)Q^\ell$ has absolute value at most $\binom{j}{\ell}$. Indeed, if the positive unit positions are $u_1,u_2,\ldots$, then $u_i\ge ir$. Any contributing ordered tuple has index sum at most $j$. There are $\binom{j}{\ell}$ such tuples of positive indices, and every coefficient of $C-x^{k\delta}J$ has absolute value at most one. With $h=j-\ell$, the total error relative to the leading binomial coefficient is at most
$$
 \sum_{h=1}^j\binom jh\left(\frac{j}{k-1}\right)^h
 \le\sum_{h=1}^j\left(\frac{j^2}{k-1}\right)^h<1/3 .
$$
On the other hand at most $kT_0+1$ unit shifts can sample nonzero $Z$ there since $jr<t$ and $Z$ vanishes below $t$. Hence $|E_{n+jr}|\le kT_0+2$. Since $|f|\ge1$, this gives (5).

For completeness, §4 gives $k=O(T_0)$ directly by dropping the negative $-M_0$ in the maximum defining $M'$. For unbounded $k$ take $j=\lfloor\sqrt{k-1}/2\rfloor$, which satisfies $j<T_0$ for all sufficiently large $T_0$. The left side of (5) is at least $((k-1)/j)^j$. Taking logarithms gives $\sqrt{k}\log k=O(\log T_0)$ and hence $k=O((\log T_0/\log\log T_0)^2)$. Apply (2). This last section is independent of the Lean computations.
