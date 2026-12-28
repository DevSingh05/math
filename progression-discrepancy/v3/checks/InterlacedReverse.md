# A backward check for the two clocks

**InterlacedReverse.cpp** verifies that for digits $1\le a\le11$ there is a potential $h$ in $[-6,0]$ satisfying

$$
 h(t)-h(s)\le \tfrac12\sum_{b,m} W'(bp+mq)R^2 T_g(1/R)
      -\tfrac{6.842}{2}\big(\log(a+u)+\log(a+w)\big)
$$

on every transition $s\to t$. Here $\alpha=1/R$, and $T_g(\alpha)$ is the factor in the table below. The check uses $J=347$, $D=2^{19}$, direct ratio bounds, a separate cosine calculation and an exponential test for logarithms. The lane inequalities and the analytic reductions require separate arguments.

In a fresh directory containing the source, use a C++17 compiler with signed 128-bit integers and the count-leading-zeros intrinsic.

~~~sh
c++ -std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all InterlacedReverse.cpp -o reverse
./reverse
~~~

With undefined-behaviour checks enabled, the program verified 2,889,816 vertices and 37,918,008 edges. The first pass with no changes was pass 13. The minimum integer potential before conversion was $-1{,}275{,}266$. Peak resident memory was about 184 MB.

## The frequency bound

Expand the sixteen products to obtain $10^4 H(v)=\sum_{j=0}^{17}\beta_j\cos(2\pi jv)$. Starting with $10^4$ in the constant term, each pair adds its integer coefficient at both indices and subtracts it at zero and at their sum. The resulting list in the program has $\sum|\beta_j|=17684$.

Set $Q=2^{17}, P=10^{12}, M=10^6$. Reflect each grid angle into the first quarter period and restore its sign after computing the cosine. For the reduced index $m$ use

$$
 t=\lfloor6283185307179\,m/Q\rfloor,\qquad y=\lfloor t^2/P\rfloor.
$$

The angle differs from $t/P$ by less than $2/P$. The bound $6283185307179<2\pi P<6283185307180$ follows, for example, by bracketing both arctangents in Machin's formula with their ten- and eleven-term partial sums.

Starting at $z=P$, for $k=16,\dots,1$ take

$$
 z\gets P-\left\lfloor zy/(P(2k)(2k-1))\right\rfloor .
$$

This evaluates the degree-32 cosine polynomial with rounding. Since $0\le z\le P$ is checked and $(t/P)^2<3$, an error of $e$ units of $1/P$ becomes at most $1+(1+3e)/((2k)(2k-1))$ units. It stays below two through $k=2$, then below five. The Taylor tail costs less than one unit. Including the angle error gives $8/P$ for cosine and $1.7684\cdot8/P$ for $H$.

The interpolation error between exact samples is at most

$$
 \frac{\|H''\|_\infty}{8Q^2}
 \le \frac{40(3/4)\,2\cdot17^2}{8Q^2}<2\cdot10^{-7}.
$$

Round the samples down to units of $1/M$ and subtract two more units. The minimum stored value is $9530$. For $0<L/D\le R\le U/D$ and $c=24,6$, bound $H(1/(cR))$ below by the smallest guarded sample from $\lfloor DQ/(cU)\rfloor$ through $\lceil DQ/(cL)\rceil$, inclusive. Two overlapping blocks of the largest power-of-two length that fits cover this range. If it contains at least $Q$ points a full period suffices.

## The graph bound

For digits $1\le a\le11$ include every interval pair $i,j$ admitting $x,1/(a+x)$. Equivalently

$$
 (aJ+i)j\le J^2\le(aJ+i+1)(j+1).
$$

Round each intersection outwards in units of $1/D$. Pair the ranges for $u,w$ independently. The source uses $i_u,j_w$, the destination $j_u,i_w$. The residue pair advances from $(p,q)$ to $(q,p+aq)$ modulo 12.

For $b=0$ use $1\le m\le18$ and $R=(a+u+w)/m^2$. For $1\le b\le18,\ 1\le m<ab$ use

$$
 R=\frac{a+u+w}{(m+bu)(ab-m+bw)}.
$$

The first ratio increases in both variables and the second decreases in both. Evaluate at the two opposite corners, rounding outwards. With $L=\lfloor D\min R\rfloor$, store the base $L^2$. For each coordinate of scaled width $d$, store $\lfloor 2L\,s\,d/D^2\rfloor$. For the increasing terms $s=\lfloor D^2/m^2\rfloor$. For the decreasing terms square the corresponding reciprocal rounded down in units of $1/D$ at the upper corner, so $s=\lfloor D/(m+bu_{\max})\rfloor^2$ for the first coordinate. These are the full-width supporting increments of *Six*, Section 3, in units of $1/D^2$.

Group the incoming primitive pairs and the unrestricted coefficient pairs $(b,m)$ separately under multiplication by units modulo 12. This gives 24 and 50 classes respectively. The program checks that every representative gives the same transition class and the same $g=\gcd(bp+mq,12)$. Within each slope direction sum the base and increments with the three factors $1,F=H(1/(24R)),G=H(1/(6R))$, using the lower bounds for $F,G$. Combine these sums with the exact weights below.

| $g$ | $1000W$ | $1000$ times the factor |
|---|---|---|
| 1 | 1367 | $998F+2G$ |
| 2 | 762 | $954+46F$ |
| 3 | 1070 | $945+55F$ |
| 4 | 915 | $1000$ |
| 6 | 520 | $1000$ |
| 12 | 518 | $1000$ |

For an upper endpoint $h$, accept a bound $z/D$ on $\log(a+h)$ only when the exponential series at $z/D$ through degree 24, with each term rounded down in units of $1/P$, reaches $a+h$. Subtract the log charges and add the full-width tangent discount $d/(D(a+h))$, rounded down in units of $1/D$, to the decreasing increments. Both use the full coefficient $6.842/2$. Take the smaller summed increment separately in each coordinate. The signed final division by $2\cdot10^6 MD$ rounds down, giving an edge cost in units of $1/D$.

The numerator plus denominator for a direct ratio is at most $13D^3+(216D)^2<2^{63}$. The unscaled width products use at most $26D^4$. Even allowing 1900 terms, the weighted sum before final division, including both increments and absolute log terms, is bounded by

$$
 1900\cdot1367\cdot1000\cdot1.5M\cdot221D^2
 +6842\cdot1000M\cdot8D^2 < 3\cdot10^{29}.
$$

Both large products use signed 128-bit arithmetic. The program checks the range before storing each signed 32-bit cost and reconstructs endpoints during each pass.

The final scan verifies $-6D\le f\le0$ and $f(s)-f(t)\le c(s,t)$ for every edge $s\to t$. Thus $h=-6-f/D$ takes values in $[-6,0]$ and satisfies the required upper bound on $h(t)-h(s)$.
