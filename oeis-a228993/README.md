# A228993 · A uniform 160-decimal enclosure for Kimberling's iterates

**Status: partial result.** The conjecture (every irrational starting value in (3,4) converges to the same limit) stays open. Proved: after eight steps all starting values agree to 160 decimal places and stay there; the transform is injective; its image has zero 2/3-dimensional Hausdorff measure. The 160-digit enclosure is an exact rational computation (`python3 enclose.py`, under a second); the Lean file proves that each single step of the transform is well defined for inputs at least 3, and compiles against the Left to Solve statement (module `OMAStatements.S_oeis_a228993`) with only the standard axioms. The other arguments are written proofs. Found with AI assistance (Codex, then checked by Claude). No independent priority confirmation yet.

Let $c_i(x)$ be the convergents of the ordinary simple continued fraction of $x$, starting at $c_0=\lfloor x\rfloor$. Define $f(x)=[c_0(x);c_1(x),c_2(x),\ldots]$. At a rational input we repeat the final convergent, as in the Left to Solve statement. Clark Kimberling conjectures that all irrational $3<x<4$ have the same limiting orbit as $\pi$. [Original OEIS entry](https://oeis.org/A228993) · [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a228993.lean)

**Theorem.** For every $3<x<4$ and every $m\ge8$, $f^m(x)$ belongs to the same interval $[d,d+10^{-160})$, where $d$ is

```text
3.2765033850144244631386972350019102183642553841680654091742220848017550499516290289545056384438358258569925504712632271769962039031294713209825327807900877272725
```

The transform is injective on $(3,4)$, and its image has zero $2/3$-dimensional Hausdorff measure. Thus distinct orbits remain distinct at every finite time. Their separation after step eight is less than $10^{-160}$. Whether it tends to zero and whether individual orbits converge remain open here.

## Bounding whole families of continued fractions

All the ordinary convergents of an input in $(3,4)$ belong to $[3,4]$. Every infinite output tail belongs to $[3,5]$. To justify existence, compare two finite truncations ending at different indices. Each map $L_c(t)=c+1/t$ preserves $[3,5]$ for $3\le c\le4$ and has Lipschitz constant at most $1/9$ there. Truncations with a long common prefix are therefore Cauchy. In particular the first output $3+1/t$ belongs to $[3+1/5,3+1/3]$, strictly inside the original domain.

Given an enclosing interval $I$ inside $(3,4)$, the [exact verifier](enclose.py) extracts the shared ordinary continued-fraction digits of its endpoints. Taking a common floor and inverting the fractional parts updates the interval for the next complete quotient, reversing endpoints. If the common floor is an endpoint, the upper endpoint of the next interval is infinity; this includes a possible termination. Write $G(t)=(At+B)/(Ct+D)$ for the transformation corresponding to the shared digits. The convergents already extracted are fixed for all inputs. If the remaining complete quotient ranges from $u$ to $v$, each of its convergents lies between $\lfloor u\rfloor$ and $\lfloor v\rfloor+1$. Mapping these bounds by the monotone $G$ encloses every remaining source convergent. For $v=\infty$ use $G(\infty)=A/C$, also covering a repeated final convergent.

Call the resulting bounds $l,h$. Starting with $[s,t]=[3,5]$, pull the tail back by replacing this interval with $[l+1/t,h+1/s]$. Any finite number of such steps gives a valid bound for an infinite tail, because the unexamined suffix still belongs to $[3,5]$. Now pull back through the fixed prefix in reverse order, using each known convergent as both coefficient bounds.

For the 160-decimal calculation the verifier uses a grid of spacing $10^{-172}$ and rounds both bounds outward. The endpoints used to find ordinary digits remain exact rationals. The program intersects the new interval with the old one. This is valid because the old interval covers **all** orbit times at least $m$, and hence also all times at least $m+1$. Starting at $m=1$, the shared prefix lengths in the seven update steps are $1,2,6,12,27,52,100$. At $m=8$ the two endpoints have the same integer part after multiplication by $10^{160}$. Run `python3 enclose.py` to reproduce the certificate. A repeat with `certify(220)` agrees on the first 160 decimals and certifies 220 decimals from step nine. The OEIS digit fields list 86 digits including the integer part; all agree with the certificate.

## Why two distinct inputs cannot merge

Fix a shared ordinary prefix, including the integer part 3, and append a possible next digit $a\ge1$. Let $c_a=G(a)$ and $D_a=|c_{a+1}-c_a|$. The determinant of $G$ has absolute value one, so $D_a=1/((Ca+D)(C(a+1)+D))$ decreases with $a$. The child cylinder has endpoints $c_a,c_{a+1}$. Its first new source convergent is $c_a$, and every later source convergent lies in that closed cylinder.

Put $t(c)=(c+\sqrt{c^2+4})/2$, the value of the constant continued fraction with coefficient $c$. In the output tail starting with $c_a$, compare every coefficient with $c_a$. The first coefficient is unchanged, each subsequent perturbation is at most $D_a$, and each preceding coefficient damps it by a factor at most $1/9$. Passing from finite comparisons to the infinite limit gives a radius at most $D_a\sum_{i\ge1}9^{-i}=D_a/8$ about $t(c_a)$.

For $b>a$, $|c_b-c_a|\ge D_a$ by monotonicity. Since $t'(c)>1/2$, the two centers are more than $D_a/2$ apart, while the radii sum to at most $D_a/4$. Their output tails are disjoint. If one input terminates at the shared prefix, its remaining tail is the single point $t(G(\infty))$; the same separation bound follows by taking $b\to\infty$. The common output prefix is injective as a composition of the $L_c$. Applying this at the first different ordinary digit proves the assertion, using canonical expansions at rational inputs.

## Size of the image

For a prefix $(3,a_1,\ldots,a_j)$ let $q_j$ be its denominator. The input cylinder has length $\ell=1/(q_j(q_j+q_{j-1}))$. Future coefficients stay in this cylinder. Comparing any two tails term by term as above gives a diameter at most $9\ell/8$ before the $j+1$ common output maps, hence at most $9^{-j}\ell/8$ after them. The denominator recurrence implies $q_j\ge\prod_{i=1}^j a_i$. Summing the $2/3$ powers of these diameters over all prefixes gives at most
$$
 8^{-2/3}\left(9^{-2/3}\sum_{a\ge1}a^{-4/3}\right)^j.
$$
The series is at most $1+\int_1^\infty u^{-4/3}du=4<9^{2/3}$. The diameters and this total both tend to zero. The cylinders cover the irrational inputs; the rational inputs add only countably many image points. This proves the Hausdorff-measure statement.

## Exact local rate at irrational inputs

Suppose $x\in(3,4)$ is irrational and its ordinary convergent denominators satisfy $\lim_{j\to\infty}j^{-1}\log q_j=\lambda<\infty$. Then
$$
 \lim_{y\to x,\ y\ne x}\frac{\log|f(y)-f(x)|}{\log|y-x|}
 =1+\frac{\log t(x)}{\lambda}.
$$
In particular $f'(x)=0$ at each such input. For Lebesgue-almost every $x$ one can substitute $\lambda=\pi^2/(12\log2)$ by the classical [Khintchine–Lévy theorem](https://mathworld.wolfram.com/LevyConstant.html). This describes the local action at a typical input. The common-limit conjecture does not specify the denominator growth of its putative limit.

To prove the formula, let $j$ be the last shared digit index of $x,y$, counting the integer part as index zero. Then $j\to\infty$ as $y\to x$. Both inputs lie in a common closed cylinder of length at most $q_j^{-2}$. The point $y$ lies outside the interior of the next cylinder of $x$. Both endpoints of that next cylinder have denominators at most $2q_{j+1}$. The convergents of $x$ at indices $j+4,j+5$ straddle $x$ strictly inside the cylinder: their reduced denominators exceed $2q_{j+1}$, so neither can be an endpoint. Distinct reduced rationals with denominators $s,t$ are separated by at least $1/(st)$. We obtain
$$
 (2q_{j+1}q_{j+5})^{-1}\le |x-y|\le q_j^{-2}.
$$
Thus $\log|x-y|=-2\lambda j+o(j)$. Here $\lambda>0$ by the Fibonacci lower bound on convergent denominators.

Remove the common output prefix. By the child-separation estimate, the two remaining output tails have distance at least a quarter of the distance between their first coefficients $c_a,c_b$. The latter distance is at least $D_a\ge(q_{j+1}+q_j)^{-2}$, where $a$ is the next digit of $x$; the same holds if $y$ terminates at the shared prefix. In the other direction both coefficient streams lie in the shared input cylinder, so the tail distance is at most $9q_j^{-2}/8$. Its logarithm is therefore also $-2\lambda j+o(j)$.

The common output prefix is a fractional linear map with determinant of absolute value one. Its derivative at $u\in[3,5]$ has absolute value $(Q_j u+Q_{j-1})^{-2}$, where $Q_{-1}=0,Q_0=1$ and $Q_i=c_i(x)Q_{i-1}+Q_{i-2}$ for $i\ge1$. Since $c_i(x)\to x$, we have $j^{-1}\log Q_j\to\log t(x)$. Indeed for every small $\epsilon>0$ the recurrence on a sufficiently late tail is bounded above and below by the constant-coefficient recurrences with coefficients $x+\epsilon$ and $x-\epsilon$ and the same positive initial data. Their growth factors are $t(x+\epsilon)$ and $t(x-\epsilon)$. The logarithm of the derivative is consequently $-2j\log t(x)+o(j)$ uniformly on $[3,5]$. Applying the mean value theorem to the two tails and dividing their output log-distance by the input log-distance proves the formula.

## One-sided expansions at rationals

Let $r=p/q$ be a reduced rational in $(3,4)$. Choose either side of $r$ and the finite ordinary expansion of $r$ that is shared as a prefix by all sufficiently close inputs on that side. There are two such expansions, differing by the familiar final-digit replacement $a\mapsto a-1,1$. Write $c_0,\ldots,c_j=r$ for the convergents of the chosen expansion and $G=L_{c_0}\circ\cdots\circ L_{c_j}$. Then, as $x$ approaches $r$ from the chosen side,
$$
 f(x)=G(t(r))+G'(t(r))t'(r)(x-r)+O_r((x-r)^2).
$$
This gives both one-sided limits and their first-order terms. On the side whose prefix is the canonical expansion, the constant term is $f(r)$ under the repeated-last convention.

Indeed, write the next complete quotient as $y$ and its integer part as $a$. With $q'$ the preceding convergent denominator, the determinant identity gives $|x-r|=1/(q(qy+q'))$. The next denominator $Q=qa+q'$ therefore satisfies $Q>1/(q|x-r|)-q$. The first new convergent and all subsequent ones belong to a cylinder containing $x$ of length at most $Q^{-2}=O_r((x-r)^2)$. Comparing their continued-fraction tail to the constant tail $t(x)$ changes it by at most $(9/8)Q^{-2}$. Applying the fixed prefix $G$ and Taylor expanding gives the formula. The two one-sided limits are different by the child-separation argument, applied to the two finite expansions with their last values repeated.

The same expansion works near $r=3/2$ from the left, with a uniform contraction bound for tails since the new coefficients are at least $4/3$. Here $G(u)=1+u/(1+3u/2)$, $t(3/2)=2$ and $t'(3/2)=4/5$. In particular
$$
 f(x)=\tfrac32+\tfrac1{20}(x-\tfrac32)+O((x-\tfrac32)^2).
$$
Thus the local error ratio on this side is $1/20$. The leading-term calculation refines the geometric convergence described by Filmus for this other interval. It requires the specified rational-input convention when a rational occurs along an orbit.

## Provenance and verification scope

The existing OEIS computation iterates from $\pi$. The OEIS Wiki describes its general table as empirical, and Filmus analyzed convergence to $3/2$ in a different starting interval. I found no prior uniform eight-iterate enclosure or proof of the separation estimate for $(3,4)$ in the sources inspected. Independent review and priority confirmation remain pending. [OEIS Wiki](https://oeis.org/wiki/Convergents_constant) · [Filmus's argument](https://math.stackexchange.com/questions/46578/is-the-iterated-continued-fraction-from-convergents-for-pi-2-exactly-3-2)

The [Lean file](InnerLimit.lean) addresses the inner limit defining a single application of $f$. The finite-precision theorem uses the exact Python certificate; the injectivity and image-size arguments are written proofs. A proof of convergence of the outer iteration would need control at arbitrarily fine scales.
