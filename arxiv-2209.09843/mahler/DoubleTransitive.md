# Doubly transitive root actions

**Proposed theorem.** Let $C$ be monic binary with constant coefficient one. Let $G$ be its splitting-field group. Suppose each noncyclotomic irreducible factor of degree $d\ge5$ has a doubly transitive root action. Suppose also that whenever two such actions have the same permutation character they are equivalent as $G$-sets. Then every monic nonnegative real factorization $C=AB$ is binary.

In particular one may take **arbitrary doubly transitive groups when the large noncyclotomic degrees are distinct**. No independence of the splitting fields is required. For equal degrees the only extra assumption concerns potential Gassmann pairs, meaning nonisomorphic $G$-sets with equal permutation characters. The [projective extension](Projective.md) deals with some such pairs.

## 1. Isolating the large actions

Use the standard reversal facts of [Mahler.md, §2](Mahler.md). A large noncyclotomic irreducible factor is nonreciprocal, since a doubly transitive group cannot preserve a pairing by inversion. Thus these factors are simple. Degree one or two gives only roots of unity. Reciprocal noncyclotomic quartics are excluded by [Alternating.md, §4](Alternating.md), and an irreducible reciprocal cubic is impossible. Thus there is at most one remaining noncyclotomic factor of degree below five in total, since cubic and quartic first reversal indices are both one.

Let $N\triangleleft G$ fix all roots of unity among the roots of $C$ and all roots of the small noncyclotomic factor if present. The quotient embeds in a product of a finite abelian group and $S_4$. All its complex irreducible representations have dimension at most three. Indeed the kernel of the projection onto the second group is central, so acts by scalars in an irreducible representation. Its character extends to the finite abelian group in the first coordinate, and twisting by the inverse extension makes the representation factor through a subgroup of $S_4$. A proper subgroup has order at most twelve. For $S_4$ itself the trivial, sign, standard and sign-twisted standard representations already account for twenty of the twenty-four dimensions in the sum of squared degrees.

For each large factor, the augmentation space of its root action is the orthogonal complement of the constants. This is an irreducible complex representation since double transitivity makes every commuting matrix constant on and off the diagonal. It has dimension $d-1\ge4$. Its $N$-fixed subspace is $G$-invariant by normality and cannot be the whole space by the quotient bound. Thus it is zero.

If $N$ fixes the allocation of the roots in $A$, each large factor is allocated intact: the centered allocation indicator is $N$-fixed. The commutator subgroup now fixes the roots of unity and can exchange at most two roots per side in the small factor, impossible by [FiveExchange.md, §1](../FiveExchange.md). Hence the coefficients lie in an abelian extension and are totally real, giving fairness as in Alternating §4.

## 2. First changes and the matrix identity

Suppose instead that $N$ moves the allocation. Orient so that the first coefficient changed by any of its elements at the low end occurs at $f$ earlier than the first from the high end. These two minima cannot be equal by the fullness argument of FiveExchange §1. Write $\alpha_{\nu,j}$ for the roots of a large factor $P_\nu$ and $b_\nu$ for the indicator vector of its roots in $A$. For $l\ge1$ define vectors
$$
 x_{\nu,l}^+=(\alpha_{\nu,j}^{l})_j,\qquad x_{\nu,l}^-=(\alpha_{\nu,j}^{-l})_j .
$$
The high or low coefficient at order $l$ in $\log(sA^*)$ or $\log(sA)$, for $s\in G$, is respectively
$$
 -\frac1l\sum_\nu\langle s b_\nu,x_{\nu,l}^{\pm}\rangle
$$
plus terms fixed under right multiplication of $s$ by $N$. The pairing here is bilinear. These formulas follow from the logarithms of the constant-one linear factors. Below $f$ at the low end and through $f$ at the high end these functions on $G$ are right $N$-invariant: the corresponding algebraic coefficients are fixed by $N$ and the value at $s$ is their image by $s$. At the low coefficient $f$ the function is not right $N$-invariant.

Partition the large factors by equal permutation character. On each class identify the augmentation modules with one real orthogonal model using intertwining isometries. Such real isometries exist since the actions are by real matrices and their complexifications are irreducible: a nonzero real or imaginary part of a complex intertwiner is invertible and can be rescaled by Schur's lemma. A tilde denotes subtracting the mean and transporting to this model.

By orthogonality of matrix coefficients of nonisomorphic complex irreducibles we obtain, separately on each class,
$$
 \sum_{\nu}\widetilde b_\nu\otimes\widetilde x_{\nu,l}^-=0\quad(l<f),\qquad
 \sum_{\nu}\widetilde b_\nu\otimes\widetilde x_{\nu,l}^+=0\quad(l\le f). \tag{1}
$$
Indeed averaging over $N$ on the right kills all matrix coefficients in these models because there are no $N$-invariant vectors. Subtract that average and use linear independence of the entries of the irreducible matrix representations on $G$, with only one copy per isomorphism class. At least one class must give a nonzero tensor
$$
                     \sum_\nu\widetilde b_\nu\otimes\widetilde x_{\nu,f}^-\ne0. \tag{2}
$$
Nothing so far requires that equal permutation characters come from equivalent actions.

## 3. Equivalent actions within a class

Assume all actions in a class witnessing (2) can be identified by relabeling. Use the common labeling for the model in §2. Choose two input labels $i,i'$ such that the difference of the corresponding rows of (2) is nonzero. Set $s_\nu=b_{\nu,i}-b_{\nu,i'}$ and omit zero signs. The series
$$
 U_j=\prod_\nu(1-X/\alpha_{\nu,j})^{s_\nu},\qquad
 V_j=\prod_\nu(1-\alpha_{\nu,j}X)^{s_\nu}
$$
are independent of $j$ through degrees $f-1$ and $f$, respectively, in the sense that the indicated lists of coefficients are constant over $j$. Indeed the signed power sums are constant there by (1). They are rational by averaging over $j$, hence the series coefficients are rational integers in these ranges. A first discrepancy below $f$ would give a nonzero multiple of $d$ in the product of $V_j/U_j$ over all $j$, contrary to the distinct first reversal indices and unit first discrepancies of the $P_\nu$. At $f$ the low coefficient is not constant by (2). Thus some column has a nonzero discrepancy.

The signed-root estimate [Mixed.md, §1](Mixed.md) requires $2\sum_\nu\log M(P_\nu)\ge d\log\varphi$, with $\varphi=(1+\sqrt5)/2$. This is impossible by exactly the estimates of [Mixed.md, §3](Mixed.md) for dilation one only. To specify the parameters, set $D=\lfloor(d-1)/2\rfloor$. There are at most $D$ such occurrences by distinct first reversal indices, and at most $D-f+1$ since all start at or after $f$. For $d\ge8$ the Jensen upper bound $\exp(1)(dD+2)/2<\varphi^d$ suffices, using $D\le(d-1)/2$ and comparison of successive ratios starting at eight. For $d=6$ take $n=12$ in the optimized estimate. At $d=7$ either $f\ge2$ with $n\le14$, or $f=1$ with $n\le21$ and $C_1^*=0$, so the sharpened estimate of Mixed applies. At $d=5$ the signed sum of one or two roots from the high linear coefficient cannot be integral, by the real-column argument of Mixed. The optimized finite inequalities are checked in [mixed.py](mixed.py) and the induction starting at eight in [linked.py](linked.py). This proves the theorem.
