# A larger neighborhood with one edge free

The kernel-checked theorem `Passage5.distance_nine` uses only nine comparisons. Write $\theta$ for the exact designated height and $s$ for the common algebraic contact scale. Label three points $0,1,2$ and the remaining points $3,4$. In the specified normalization, each of the three squared distances among the first three points may differ from 18 by at most $0.002$. Each of the six squared distances from either remaining point to one of the first three may differ from $6+3\theta^2$ by at most $0.002$. The distance from 3 to 4 is unrestricted. The conclusion is $\nu\ge s$, strictly unless the shape is similar to the designated bipyramid. No upper certificate enters the argument.

## Centering the readings

Normalize the first three vertices by the triangle argument in Polar5.lean. Let $z$ be the square of the scaling factor, $e=(1,1,1)$ and $d=(a,b,-a-b)$ the equatorial deformation. The transformed equatorial vertices are
$$T_{ij}=3\,[i=j]-1+3d_{i+j},$$
with subscripts modulo three. The triangle estimates give $|d_i|\le0.0000495$ and $|z-1|\le0.000113$. To see why the error does not accumulate from scaling, take a transformed pole $U$, its mean $m_U$, and $u=U-m_Ue$. Set
$$E_{U,i}=\|U-T_i\|^2-z(6+3\theta^2),\qquad A_U=\frac13\sum_i E_{U,i}.$$
We have $|E_{U,i}|\le0.002001$. Direct expansion gives
$$A_U=3m_U^2+\|u\|^2+6(1+3(a^2+ab+b^2))-z(6+3\theta^2),$$
$$u_i+\sum_jd_{i+j}u_j=3d_{2i}+(A_U-E_{U,i})/6.$$
Since $|3A_U-E_{U,i}|\le0.004002$, the three resulting inequalities bound $\max |u_i|$ by $0.000594$. The norm identity then puts $m_U$ within $0.0004$ of either $\theta$ or $-\theta$.

## The paired estimate

For opposite signs, order the transformed poles $U,V$ by increasing mean and write $u,v$ for their centered coordinates. Subtracting the two mean identities gives
$$9|m_U+m_V|\le |A_U-A_V|+0.00000108.$$
The crucial bound uses the two sets of readings jointly:
$$|A_U+A_V-E_{U,i}-E_{V,i}|+\frac23|A_U-A_V|\le0.005336.$$
It follows by taking the four choices of signs and collecting coefficients of the six errors before bounding them. This keeps all three midpoint coordinates within $0.0006$. The half-difference tilt coordinates are just $(v_i-u_i)/2$. The mean height error is already small, so the entire eight-coordinate vector has supremum norm at most $0.0006$. The prior weighted theorem therefore applies.

## The free edge

Two means of the same sign put both poles within $0.001$ per coordinate of a common ideal apex. The resulting labelled solid is less than $0.0018$ from the reference tetrahedron with its apex listed twice. That tetrahedron contains the closed ball of radius $0.6$ about one quarter of the apex vector. Its barycentric weights follow from the mean and the three centered coordinates of each point of the ball. The inclusion bounds with relative error $0.003$ thus transfer the tetrahedron minimum $2\sqrt3-\sqrt6$ and give a passage at scale $1.0074$.

Imports proceed through LargerBase.lean, LargerPole.lean, LargerMid.lean, LargerMetric.lean, Twin5.lean and NineMetric.lean. The ten-comparison version in LargerMetric.lean remains available separately.
