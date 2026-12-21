# How early can the next weights occur?

**Proposed theorem.** In the quartic case of [three weights against four](../quintic/ThreeFour.md), neither die can introduce another positive weight strictly before twice the first fractional index. The orientation matters. Translate both dice to start at zero and choose the end from which the first fractional index $f$ is smaller. Normalize each die by its maximum, so the polynomials are
$$
 A=F+aP+uR,\quad B=J+bQ+cS+wW,\qquad a+b=1 .
$$
Each mask is the binary indicator of a class, with the weights on each die named in order of first appearance. Let $p,q$ be the least indices of $R,S$. Then
$$
                         \min(p,q)=2f .
$$

To see the upper bound, recall that $a$ has degree four. If $p,q>2f$, the contribution $ab$ at $2f$ would have to be completed by a rational linear combination of $1,a$, which is impossible. To see why the lower bound needs only one initial position, suppose $\min(p,q)<2f$. There is no two-light product at that index. If only one die introduced a new weight there it would be a rational linear combination of $1,a$, contrary to independence of the weights on that die, proved in [the reduction](../quintic/ThreeFour.md#2-quartic-dependencies). Thus $p=q<2f$.

Here is the proof for the remaining alternatives. It uses no bound on the number of ways of forming a total.

1. If $u$ is in the rational span of $1,a,a^2$, use [the quadratic argument](QuarticQuadratic.md). In particular this branch does not assume that at most one extra copy of $a$ or $b$ appears at $p$.
2. Otherwise [the first calculation](QuarticEarly.md) shows that $u+c$ is one of $1,a,b$ and rules out $1$. In its notation $\mu=2\ell(au)$, where $\ell$ extracts the $a^2$ coordinate in the basis $1,a,u,a^2$. Equation (3) gives $\mu\in\{2,3\}$ for $u+c=a$ and $\mu\in\{-1,0\}$ for $u+c=b$.
3. The odd cases are excluded by [the first split](QuarticSplit.md) and [the second split](QuarticOdd.md). For the even cases use [the other restrictions](QuarticSplit.md), [the even calculation](QuarticEven.md) and finally [the negative coefficient argument](QuarticMinus.md).

Run the exact checks from this directory with Python 3. The checks are local to their respective proofs and require only the standard library.

| Script | Check |
| --- | --- |
| [quartic_resonance.py](quartic_resonance.py) | Five integral candidates in the complementary case |
| [quartic_split.py](quartic_split.py) | Seven integral candidates for the odd case and two interval lists of sizes 9753 and 1186 |
| [quartic_even.py](quartic_even.py) | Interval lists of sizes 12 and 232 |
| [quartic_odd.py](quartic_odd.py) | 397 arithmetic candidates including any repetitions |

At equality the two indices may be different. For $p=q=2f$ see [the simultaneous argument](Simultaneous.md) and [the transfer argument](Transfer.md). These results are partial and are proposed for independent review.
