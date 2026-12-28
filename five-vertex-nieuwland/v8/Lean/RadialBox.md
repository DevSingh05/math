# A common rescaling for nine squared distances

For each labeling of five points take the three equator edges and the six edges from the poles to the equator. The distance between the poles is omitted. In the original coordinates write $d_i$ for a measured squared distance and $t_i$ for its target, either $18$ or $6+3\theta^2$. The local conclusion is the lower bound at the proposed contact scale and strictness except for a similar copy of the candidate.

## Exact interval test

A common positive scale $r$ on squared lengths gives errors at most $w$ when $|r d_i-t_i|\le w$ for all nine edges. With positive $d_i$ and $0\le w<\min_i t_i$, each inequality asks that $r$ lie in an interval. These intervals intersect exactly when

$$
\max_{i,j}\frac{|t_i d_j-t_j d_i|}{d_i+d_j}\le w.
$$

Now allow each $d_i$ to range independently in $[l_i,h_i]$. A possibly different scale may be chosen at each input. The test is exact on this Cartesian product. Require $l_i>0$ for every edge and

$$
(t_i-w)h_j\le (t_j+w)l_i\qquad(i\ne j).
$$

The restriction $i\ne j$ matters. The length of one edge cannot simultaneously take two different endpoint values. A failed comparison can result from an unrealizable combination of distances. The proofs are in `RadialBoxOptimum.lean`.

The earlier estimates on the normalized equatorial triangle still hold at input tolerance $0.00200077$. The mixed errors after normalization are bounded by $1.000113\cdot0.00200077<0.002001$. This is the tolerance already established for the normalized pole readings. See `RadialBoxMetric.lean`.

The executable test in `RadialBox.lean` substitutes $1.5805414679065$ for $\theta$ and allows $w=0.00200076999$. The missing $10^{-11}$ bounds the error in the mixed target. Each vertex may move by less than $0.87/n$ from a grid node. If the squared edge length at the node is in $[l,h]$, the expanded interval uses an allowance $b(1+h+b)$ on each side with $b=1.74/n$. This follows from $2d\le1+d^2$ for the edge length $d$. The proof imposes no upper bound on the common scale.

## Earlier stress inputs

The stress sets contain 1,990 fixed-scale, 2,062 capped-scale and 2,062 unrestricted-scale entries. They include repeats. For each entry `RadialBoxSamples.lean` encodes eight coordinates and an integer scale witness. The kernel checks a common squared-length multiplier in $(0,30]$ with maximum error at most $0.00200026$ against the rational targets. The cap of 30 is used in this separate perturbation argument. `RadialBoxBench.lean` controls every perturbation moving each vertex by at most $5.4\cdot10^{-9}$ in Euclidean norm. This proves the local conclusion throughout that region for every encoded entry.

`RadialBoxUnion.lean` gives a closed cube of half-width $3.1\cdot10^{-9}$ in the eight chart coordinates around each entry. It also covers the grid blocks of half-width 3,100 at denominator $10^{12}$ together with their rounding cells. For the two weakest retained inputs the larger cube half-widths are $0.000018482703$ and $0.000015019023$ respectively. The same interval test with the same labeling fails when either corresponding integer half-width increases by one. See `RadialBoxExamples.lean`.

Run `python3 -B RadialBoxData.py RESULTS PATH_TO_RadialBoxSamples.lean` with the results directory of the previous stress test and the existing Lean source. This verifies the source against the three compressed input files. Their 6,114 entries have 6,023 distinct ordered coordinate tuples. Source matching and counting distinct tuples are supplementary Python checks. Run `python3 -B RadialBoxSweep.py RESULTS` to repeat the independent integer sweep and rational cross-check. Both scripts use only the standard library.

The sampled sets were chosen to stress the previous local bounds. Overlaps are possible, and these counts do not measure the proportion of shape space covered. A global certificate remains open.
