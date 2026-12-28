# Checking the five-quarters graph backwards

The program in [ChordsReverse.cpp](../../checks/ChordsReverse.cpp) verifies the lower bound 6.864 for the same sixteen products as [Chords.cpp](../../checks/Chords.cpp). It uses a different grid, direct ratios, a quarter-period cosine calculation, an exponential test for logarithms and backward potential propagation. Both programs identify the two residue states related by simultaneous negation. They verify the same graph inequality by separate computations. Neither program checks the analytic reductions outside the graph.

## Repeating the checks

Run the two graph programs sequentially using the commands in the [reproduction guide](https://github.com/DevSingh05/math/blob/0e101bcfd14c286937bf26499a66a2f2e2cd617d/progression-discrepancy/REPRODUCE.md). The larger graph has fewer than 17 million edges and uses about 300 MB of memory.

## The frequency table

Use the expansion $10^4 H(v)=\sum_{k=0}^{17}\beta_k\cos(2\pi k v)$ in the program. The identity reducing the sixteen products to this list of integers is checked in [Chords.lean](../../lean/Chords.lean). The sum of absolute coefficients is 17684.

Write $P=10^{12}$, $M=10^6$ and $Q=2^{17}$. Reflection reduces a cosine on the frequency grid of mesh $1/Q$ to a signed cosine on the first quarter period. For the reduced index $m$, take $t=\lfloor6283185307179\,m/Q\rfloor$ and $y=\lfloor t^2/P\rfloor$. The angle differs from $t/P$ by less than $2/P$. Starting at $z=P$ and working from $k=16$ down to $1$, use
$$
       z\leftarrow P-\left\lfloor\frac{zy}{P(2k)(2k-1)}\right\rfloor.
$$
Before rounding this gives the degree-32 cosine polynomial. Since $(t/P)^2<3$ and $0\le z\le P$ at each step, a previous error of $e$ units of $1/P$ gives at most $1+(1+3e)/((2k)(2k-1))$ units at the next step. This stays below two through $k=2$, then below five. The Taylor tail is below one unit, so the total error is below $8/P$.

For each sample of $H$, include a downward guard of two units of $1/M$. The preceding rounding contributes at most $(17684/10000)\,8/P$. Between consecutive samples the linear interpolation error is bounded by $40(3/4)\,2\cdot17^2/(8Q^2)<2\cdot10^{-7}$. The minimum guarded integer is 9530. For a whole interval use the two overlapping blocks of equal power-of-two length as in Section 5 of **Chords**. If the interval contains a full period, each such block is a full period.

## The graph

Use $J=321$ and $D=800000$. Cells $i,j$ admit $x,1/(a+x)$ precisely when $(aJ+i)j\le J^2\le(aJ+i+1)(j+1)$. The program rounds both intersection endpoints outwards. A proposed log bound $k/D$ is accepted only when the exponential series through degree 24 with every term rounded down to a multiple of $10^{-12}$ already reaches the argument.

For $b>0$ use the direct expression
$$
  R=\frac{a+u+w}{(m+bu)(ab-m+bw)}
$$
at the high and low corners with outward rounding. For the decreasing slopes square the reciprocal factors rounded down at the high corner. For $b=0$ the ratio is linear and the increasing slopes use $\lfloor D^2/m^2\rfloor$. Combine the two slope directions separately with the same supporting inequalities as in [Six](../../background/Six.pdf). Round the signed edge cost down, including when negative.

The numerator of the direct scaled ratio is bounded by $13D^3$ and the denominator by $(216D)^2$. Their sum fits signed 64 bits. The weighted cubics even after multiplying by the interval width are bounded by $1900\cdot1474\cdot1.5M\cdot26D^4<4.5\cdot10^{37}$, within signed 128 bits.

The backward pass verifies $-6D\le f\le0$ and $f(s)-f(t)\le c(s,t)$ for every edge of integer cost $c(s,t)$. Thus $h=-6-f/D$ has the required change along every transition.
