# A formal parameter on one die suffices

**Proposed theorem.** Suppose $AB=C$ with nonnegative monic dice of constant coefficient one and a binary product. Suppose one die has three and the other four distinct positive weights. Orient them so the first fractional position $f$ is earlier than the first from the right. Choose **either** die, say $A$, and write
$$
 A=F+aP+\sum_r u_r R_r,\qquad T=P/F,
$$
where $F$ marks its units, $P$ its first lighter weight $a$, and the other indicators $R_r$ start later. If every $R_r/F$ is a formal power series in $T$ over the rationals, such a pair cannot exist. We make no assumption on the partner's indicator ratios.

In particular the case $f=1$ is excluded, by formal compositional inversion. The proof uses [the first trace bound](../cubic/Trace.md) and builds on the shifted-copy argument in [twinheterodox, §3](https://hexagonmath.org/pdf/2612.03877v1).

## 1. Degree and starting terms

The partner's weight at $f$ is $b=1-a$. Both weights are algebraic integers in $(0,1)$. In fact each has degree at least three. For a quadratic $a$, the trace bound in the common field, divided by the relative degree over $\mathbb Q(a)$, gives an integral quadratic trace $t\in\{0,1,2\}$. But $a(t-a)$ is nonzero of absolute value less than one, impossible for its norm. The rational case is immediate.

Write $T=x^f L$, with $L\in\mathbb Z[[x]]$ and $L_0=1$. Each $R_r/F$ starts with $T^{h_r}$ for some integer $h_r\ge2$, with leading coefficient one. We prove that as long as the consecutive totals $jf$ are filled by fractional contributions, we can do the calculation using **only positions divisible by $f$**.

## 2. Why labels between the multiples do not interfere

Assume that for $1\le k\le m$ the totals $kf$ have weight one, use only pairs of multiples of $f$, and have no unit pair. This holds for $m=1$ by the definition of $f$. In particular $F_{kf}=B_{kf}^\mathrm{unit}=0$ on these positions.

**Claim.** There is no nonzero $L_i$ for $0<i<(m+1)f$ with $f\nmid i$.

Let $i$ be the first exception. All the ratios $P/F,R_r/F$ below degree $i$ are supported on multiples of $f$. Their coefficients on those multiples up to $mf$ and below $i$ are the corresponding indicator digits, since $F$ vanishes at the positive multiples in that range.

No two unit positions $r<s\le i$ of $A$ differ by a multiple $kf$ of $f$. Otherwise $1\le k\le m$, and the filled total $kf$ has a contributing pair $A_{jf},B_{(k-j)f}$ with $j<k$. Indeed $A_{kf}<1$ cannot suffice alone. If $j=0$ then $A_r>0$. If $j>0$ the indicator of $A_{jf}$ has a copy at $r+jf<s$ by the ratio observation above. Its coefficient there is a sum of nonnegative digits and includes the unit at $r$ times the digit at $jf$. Now $A_{r+jf}B_{(k-j)f}>0$ overfills the total $s$, already filled by $(s,0)$.

Fix any $R=R_r$ and $h=h_r$. Reading $R=F(T^h+\cdots)$ gives
$$
 R_{hf+i}=h L_i+
     \sum_{j=0}^{\lfloor i/f\rfloor} R_{(h+j)f}\, F_{i-jf}. \tag{1}
$$
Indeed after removing $x^{hf}$ from $R/F$, its first possible term off the progression is $hL_i$ at $i$, and its earlier digits on the progression equal those of $R/x^{hf}$ by the zeros of $F$. At most one term of the sum can be nonzero by the unit restriction just proved. Since $h\ge2$, (1) contradicts binarity. This proves the claim.

It follows that below $(m+1)f$ every occupied nonzero residue class modulo $f$ starts with a unit on **each** die. On $A$ this follows by multiplying the ratios by $F$. On $B$ compare the first occupied index of its residue class in
$$
 C/F=\left(1+aT+\sum_r u_r R_r/F\right)B .
$$
The left side has integral coefficients and all earlier terms of that residue of $B$ vanish, so the first weight there is integral.

Suppose some pair of positive multiples $if,(m+1-i)f$ with $1\le i\le m$ contributes at the next total. It is a pair of lighter labels, so no unit pair can occur there. Any representation by nonmultiples would shift down on both dice to positive unit indices summing to a positive multiple of $f$ at most $(m+1)f$. This is excluded both at the new total and at all earlier multiples. Thus the hypothesis of the claim holds with $m+1$.

This argument works for any number of weights on the other die, and for any number of further classes in $A$ provided there is at least one.

## 3. Eleven equations

In this section put the three-weight die first, interchanging the notation if necessary. Write $A_j,B_j$ for the entries at $jf$, and $a,b$ for the two entries at $f$. Each time §2 applies we have
$$
 A_n+B_n+\sum_{i=1}^{n-1} A_i B_{n-i}=1,\qquad
 A_n\in\{0,a,u\},\quad B_n\in\{0,b,v,w\}. \tag{2}
$$
Here zero denotes absence, and the two new weights on the second die are named in order of first use **on the progression**. Either or both may never occur there. The first test at $n=2$ uses $ab>0$. In rows two and three both new entries cannot be zero. At two this follows from $ab<1$ and at three from $a B_2+b A_2<1$. In every row a single positive product would be strictly less than one, so at least two terms must contribute. In any row with an earlier positive contribution the simultaneous entries $a,b$ are impossible.

The [exact checker](smooth.py) tests the existence of the required interior pair **before** each use of (2), for every surviving prefix. Replace $a$ by $x$, $b$ by $1-x$. At a new weight's first appearance solve for it linearly. If two new weights appear together, retain $u$ as a second indeterminate and solve for the other. This can happen only once. Drop any proposed positive weights identically zero or duplicated on their own die.

Each equation without new weights gives an integer polynomial in $x,u$. The following univariate polynomials must vanish at $a$.

* Every constraint independent of $u$.
* The resultant in $u$ of any two constraints of positive degree in $u$.

If all such polynomials are zero, keep the prefix. Otherwise their gcd must have a monic irreducible integer factor of degree at least three. We use these necessary conditions only, allowing extraneous candidates.

Running the script with Python and SymPy gives the following exact counts.

| Last row $n$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Prefixes | 5 | 30 | 213 | 1156 | 130 | 19 | 9 | 2 | 2 | 0 |

Every prefix through row ten has an interior pair at the next total. Hence all uses of the recurrence are justified, and the empty last row proves the theorem.
