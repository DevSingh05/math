# When can the unrestricted part in Question 12 be composite?

**Status: written proof with exact finite checks** (`check_composite.py`, `check_local.py`: 3,648 prime-power comparisons). An additional AI check compared the first table against a separate brute-force computation of the residue criterion for degrees 1 to 10, every position, and m up to 259 (degrees 1 to 4) or 139 (degrees 5 to 10): 10,430 cases, no mismatch. The same kind of check of the Question 11 table (one free size, degrees 1 to 9, every position, m below 200 or 130) gave 9,105 cases, no mismatch. Found with AI assistance, then given a separate AI check. No independent priority confirmation yet.

This note extends [the partition comparison](STATUS.md) from prime to arbitrary unrestricted part sizes. The interval of consecutive sizes matters here. The source asks only for an odd prime satisfying an extra nondivisibility condition. [Binner, Gupta and Upreti, Question 12](https://arxiv.org/pdf/2205.06033)

Let $B=\{s+1,\ldots,s+L\}$, let $V\subseteq B$ have $d+1\ge2$ elements, and pick any $m\in V$. The left side counts partitions having smallest part $s$ and all remaining part sizes in $\{s\}\cup(B\setminus V)$. The right side allows every size in $B$, requiring each size in $V\setminus\{m\}$ to have multiplicity a perfect $d$th power, including zero.

**Classification.** If $B\setminus V$ is nonempty, the left count is eventually at most the right count for every choice of $m$. Otherwise write $a=m-s-1$ for the number of sizes below $m$, so $0\le a\le d$. The comparison fails exactly in the following cases. In each failing case it fails along an infinite arithmetic progression.

| Degree | Position | Obstruction |
|---|---|---|
| 2 | $a=0,2$ | $8\mid m$, or $q^2\mid m$ for some prime $q\equiv5,7\pmod8$ |
| 2 | $a=1$ | $4\mid m$ |
| 4 | $a=2$ | $8\mid m$ |
| 4 | $a=0,1,3,4$ | $16\mid m$ |
| 8 | $1\le a\le6$ | $32\mid m$ |

In particular, for every $d\ge3$ except 4 and 8, **every choice works**, even when $m$ is composite and no further unrestricted size is present.

## Reduction to residue classes

If there are $r\ge1$ common free sizes, then the right side has $r+1$ free sizes. Between any two of these lie representatives of all nonzero classes modulo their overall gcd $g$, since the endpoints are multiples of $g$. These representatives must be restricted sizes. One copy realizes the desired residue, or zero copies for residue zero. The progression asymptotic in the [main note](STATUS.md) gives a positive leading coefficient at order $N^{r+1}$ on every progression. The left count is $O(N^r)$.

Hence suppose $V=B$. The left count is the indicator of $s\mid N$. With the unrestricted size $m$ as filler, consider the form
$$
 Q(x)=\sum_{c\in C} c x_c^d,\qquad C=\{-a,\ldots,-1,1,\ldots,d-a\}.
$$
Modulo $m$ these are exactly the restricted sizes. The desired comparison holds eventually if and only if $Q$ represents every multiple of $\gcd(m,a+1)$ modulo $m$. Indeed $s=m-a-1$, and each attainable residue has a fixed representative with nonnegative roots below $m$. For all sufficiently large targets in that class, copies of $m$ supply the balance. Any missing required residue is hit infinitely often by multiples of $s$. By the Chinese remainder theorem, modulo each $q^k\Vert m$ we need precisely the multiples of $\gcd(q^k,a+1)$.

## Lifting rule

Call a representation primitive at $q$ if some $c x_c$ is a unit modulo $q$. Put $e=v_q(d)$. A primitive representation lifts to every extension of its target residue once the precision is at least
$$
 h=1+e\quad(q\text{ odd or }e=0),\qquad h=2+e\quad(q=2,\ e>0).
$$
Indeed, at precision $k\ge h$, change the chosen root by $q^{k-e}t$. The linear change in $Q$ is $q^k$ times a unit times $t$. Every binomial term of order $i\ge2$ has valuation at least $e-v_q(i)+i(k-e)\ge k+1$, using $i\binom di=d\binom{d-1}{i-1}$. For $q=2,e=0$ use the simpler bound $ik\ge k+1$. This gives the next digit arbitrarily and preserves the unit.

## Primes not dividing the degree, for d at least three

If $q$ divides a coefficient, then one side of $C$ contains $\pm1,\ldots,\pm q$ with a common sign. This gives every nonzero class by a single unit term. For zero use the entries of absolute values 1 and $q-1$ when $q$ is odd. For $q=2$ the list has at least two odd coefficients, so two ones suffice.

Now suppose all coefficients are units. Put $S=\{x^d:x\in\mathbb F_q\}$ and $b=|S|-1=(q-1)/\gcd(d,q-1)$. The sum of the $d$ dilates of $S$ is the full field by Cauchy–Davenport. Every nonzero target is primitive. For zero, if both signs occur use the coefficients $1,-1$. At an endpoint we can negate all the coefficients and work with $1,\ldots,d$, where $q>d$.

If $(d-1)b\ge q-1$, the first $d-1$ summands already cover the field. Set the last root to one and represent $-d$. Otherwise $\gcd(d,q-1)=d$, since every proper divisor of $d$ is at most $d/2$. If $b=1$, then $d=q-1$ and the coefficients 1 and $q-1$ give zero. If $b\ge2$, we have
$$
 |S+2S|\ge 2b+2.
$$
Indeed equality in the weaker Cauchy–Davenport bound $2b+1\le q-2$ would make $S,2S$ arithmetic progressions with a common difference by Vosper's theorem. A progression of length between 2 and $q-2$ has step unique up to sign, so doubling it would force $2=\pm1\pmod q$, impossible here. [Vosper's theorem and step uniqueness](https://jtnb.centre-mersenne.org/article/JTNB_2019__31_3_613_0.pdf)

Consequently the sum of the first $d-1$ sets has size at least $(d-1)b+2=q-b+1$. It meets $-dS$ in at least two points. A nonzero intersection gives a primitive zero. This proves the result at all unramified primes.

## Primes dividing the degree

For odd $q\mid d$ write $M=q^{e+1}$, and for even $d$ at 2 write $M=2^{e+2}$. First cover residues by subset sums with roots zero or one. Write $T=\sum_{c\in C}|c|\ge d^2/4+d/2$.

If both signs occur, require the coefficient $+1$ to be used. The remaining absolute values start at 1 and include all integers up to their maximum with possible repetitions. Their subset sums fill the interval from 0 to $T-1$. Replacing negative entries by positive ones translates the set of subset sums, so the original forced sums give $T$ consecutive integers. At an endpoint, reserve the coefficient of absolute value 3, or 5 when $q=3$, provided it occurs. The remaining absolute values have complete subset sums: each entry in increasing order is at most one plus the previous sum. The forced sums therefore cover at least $d(d+1)/2-4$ consecutive integers. All representations so obtained are primitive.

For $q=2$, $d\ge6$ and $d\ne8$, these lengths are at least $M$: for $d\ge16$ use $M\le4d$, and for $6,10,12,14$ the respective moduli are $8,8,16,8$. For odd $q$ with $d>q$, the same argument applies except possibly $d=9,q=3$. To see this, if $e=1$ then $M=q^2\le d^2/4$. If $e\ge2$ and $d\ge4q$, then $M\le qd\le d^2/4$. The only remaining multiple with $e\ge2$ is $d=9,q=3$. The [finite checker](check_composite.py) verifies this case modulo 27 and $d=q=3$ modulo 9, including primitive representations of zero.

### The case d = q an odd prime at least five

At an endpoint, signs are available because $d$ is odd. The signed subset sums of $1,\ldots,q$ fill $[-q(q+1)/2,q(q+1)/2]$, which covers all residues modulo $q^2$. The only values in this construction that could use exclusively nonunit terms are $0,\pm q$. Use $1+2-3$ for zero and $\pm(1+(q-1))$ for $\pm q$.

At an interior position the coefficients include $1,-1$ and are all units. Let $A$ consist of the $q$th powers modulo $q^2$. The binomial theorem shows that $A$ has exactly one representative above each residue modulo $q$. It is closed under negation and multiplication, and its nonzero elements form a group. We claim
$$
 |A+A|\ge 1+3(q-1).
$$
Choose the least $j\ge2$ with $j^q\not\equiv j\pmod{q^2}$. Such a $j$ exists by $(q+1)/2$, since the two positive integers $(q-1)/2,(q+1)/2$ are negatives modulo $q$ but their sum is nonzero modulo $q^2$. Write $j^q=j+\delta$ modulo $q^2$, with $q\mid\delta$ but $\delta\ne0$. Three elements of $A+A$ above 1 are
$$
 1,\qquad j^q-(j-1)^q=1+\delta,\qquad
 (1+(j-1)^q)/j^q=1-\delta/j.
$$
They are distinct because $j\not\equiv-1\pmod q$. Multiplying by the nonzero members of $A$ gives three in every nonzero fiber, proving the claim.

Each remaining coefficient gives a dilate of $A$ of size $q$ with every pairwise difference a unit. Adding it increases the running size by at least $q-1$ until saturation. For completeness, if $X,Y$ are nonempty in a finite cyclic group and all distinct differences of $Y$ are units, then $|X+Y|\ge\min(|G|,|X|+|Y|-1)$. Induct on $|Y|$, the singleton case being immediate. If $X$ is proper, some translate $e+Y$ meets $X$ without being contained in it, since otherwise $X$ would be invariant under a generating nonzero difference. Replace $X$ by $X\cup(e+Y)$ and $Y$ by $Y\cap(X-e)$. The sum of cardinalities is unchanged, the second set is smaller, and the new sumset is contained in the old one. This proves the bound.

The two initial sets sum to $A+A$, and there are $q-2$ more. Since $1+3(q-1)+(q-2)(q-1)=q^2$, we have full coverage. Nonzero residues require a unit term, and $1,-1$ supply a primitive zero. This finishes the odd-prime case for $d\ge3$.

## Small powers of two and the quadratic case

For $d=4,8$ the lifting moduli at 2 are 16 and 32. At those precisions and below, a $d$th power is just 0 or 1. The [checker](check_composite.py) enumerates every position and every precision up to lifting, tracking the sums achievable with a unit term. For $d=4$ it finds the first missing required residue at modulus 8 for $a=2$ and 16 elsewhere. For $d=8$ it finds a missing required residue at modulus 32 precisely for $1\le a\le6$. The other positions have primitive solutions for every required class there, so they lift at all higher precisions. Missing required classes persist under lifting because the subgroup of multiples of $s$ projects onto the corresponding subgroup at lower precision.

For $d=2$ the middle form is a difference of squares. Its residues at odd moduli are unrestricted, while it misses 2 modulo 4. That class is required when $4\mid m$, since $s=m-2$. At the endpoints the form is $\pm(x^2+2y^2)$. This covers all classes modulo 4, and misses some classes modulo 8, where $s$ is odd if $8\mid m$. For odd $q$ with $-2$ a square, a linear change of variables factors the form into two independent factors, also modulo every $q^k$ by lifting the square root. Otherwise all classes are still represented modulo $q$ by Cauchy–Davenport, but divisibility of $x^2+2y^2$ by $q$ forces $q\mid x,y$. Hence a target of valuation 1 is impossible. By quadratic reciprocity these inert primes are $5,7\pmod8$, and each is coprime to $a+1\in\{1,3\}$, so that target is required whenever $q^2\mid m$. Finally $d=1$ has a unit coefficient $\pm1$ and always works.

This classification is a written proof with exact finite checks. The companion Lean theorem covers the original prime case. Searches for the paper and related diagonal power residue problems did not locate this composite classification. Independent review and priority confirmation are pending.

## Consequence for Question 11 with one free size

In Question 11, if the sole unrestricted size is $m=s+a+1$, there are now $d+1$ restricted sizes of degree $d=t-1$. Thus $L=d+2$ and $0\le a\le d+1$. The complete list of failures in this setting is

| Degree | Position | Obstruction |
|---|---|---|
| 2 | $a=0$ | $16\mid m$ |
| 2 | $a=3$ | $64\mid m$ |
| 4 | $1\le a\le4$ | $16\mid m$ |
| 8 | $3\le a\le6$ | $32\mid m$ |

For $d=1$ a unit offset suffices. Degree 2 is [Theorem 3 of the main note](STATUS.md). For $d\ge3$ discard the outermost term on either nonempty side, leaving an offset form with $d$ variables. The preceding proof gives **all** residues modulo odd prime powers, and all residues modulo powers of 2 except possibly at degrees 4 and 8. This uses the full local coverage proved above, since the position and hence the required subgroup can change after deletion.

In degrees 4 and 8 the same subset calculation, with one extra coefficient, gives the two rows in the table. The [checker](check_composite.py) verifies all positions. At half of the lifting modulus all residues occur. At the lifting modulus it tests all required residues and tracks those with a unit term. Every successful case lifts directly except the two endpoints in degree 4.

At these endpoints it suffices, after a possible change of sign, to prove that
$$
 x_1^4+2x_2^4+3x_3^4+4x_4^4+5x_5^4
$$
represents every class modulo every power of 2. The subset sums cover all classes modulo 16. Only 0 and 2 lack a primitive solution there. For targets divisible by 16, solve for the target divided by 16 at precision four lower and double all variables. This is induction on the modulus exponent, with precision zero automatic. For a target congruent to 2 modulo 16, use $2x_2^4+16b$, where $b=0$ or $1$ is chosen to match the target modulo 32 at $x_2=1$, and $x_1=2b$ realizes the extra term. After subtracting $16b$ and dividing by 2 the target is 1 modulo 16, hence a fourth power to the required precision by the lifting rule. This proves the endpoint assertion.

Combining this list with Theorem 2 in the main note settles every instance of Question 11 with a nonempty set of unrestricted sizes. For the no-free-size boundary, the main note treats the ternary case. The higher-degree no-free-size case is a separate representation problem.

## Reproduction

Run `python3 -B check_composite.py` for the finite parts of the proof. The supplementary [comparison program](check_local.py) compares the first table with direct modular enumeration in 3,648 cases, over degrees 1 through 16, every position, and powers up to 128 of the primes through 31. Run `python3 -B check_local.py` from this directory.
