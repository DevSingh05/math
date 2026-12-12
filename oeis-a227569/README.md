# A227569 · Six complementary Engel representations near 2

**Status: partial result.** Krizek's question (can two complementary Engel series add to exactly 2?) stays open. Proved: near 2 (within $10^{-523}$), all but a $31\cdot10^{-15}$ fraction of totals have exactly six representations, and six prefixes survive the finite test at every depth through $10^{20}$, so no finite exclusion certificate of that kind exists there; over the real line the multiplicity integrates to $1/2$. The certificate is exact integer arithmetic (`python3 verify.py`, under a second); the interval algebra is checked in Lean 4 (`Intervals.lean`, standard axioms only); the measure arguments are written proofs. It builds on minimumnz's R1 reduction on Left to Solve. One depth in the table was corrected to match the verifier's output (both exceed $10^{20}$). Found with AI assistance (Codex, then checked by Claude). No independent priority confirmation yet.

For a strictly increasing infinite sequence $A$ of positive integers put
$$
 F(A)=\sum_{i\ge1}\frac1{a_1\cdots a_i}.
$$
Jaroslav Krizek asks whether $F(A)+F(B)=2$ is impossible when $A,B$ partition the positive integers. Swapping the sides or moving 1 between them preserves the sum. Normalize by placing both 1 and 2 in $A$. Write $M(y)$ for the number of normalized representations of $y$ with both sides infinite. [OEIS A227569](https://oeis.org/A227569) · [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a227569.lean)

**Theorem 1.** In the interval $J=[2-10^{-523},2+10^{-523}]$ the fraction of Lebesgue measure occupied by totals with exactly six normalized representations is at least $1-31\cdot10^{-15}$. For each such total there are four representations putting 2 and 3 together and two separating them. In the ordered convention with 1 free, this gives 24 representations.

**Theorem 2.** For every $y\in J$, at every integer depth $1000\le N\le10^{20}$, exactly six normalized prefixes pass the closed tail-interval test below. All six pass strictly at $y=2$. In particular neither finite exclusion certificate in the earlier R1 reduction can exist at any depth through $10^{20}$.

**Theorem 3.** Over the whole real line,
$$
 \int_{\mathbb R} M(y)\,dy=\tfrac12.
$$
The set where $M(y)$ is infinite has Hausdorff dimension zero. For Lebesgue-almost every $y$, every representation has one side containing $(1+o(1))\log N$ of the integers through $N$, and the other side contains the rest.

The particular point 2 could belong to the exceptional set in Theorem 1. The original yes-or-no question remains open here.

## Intervals and their children

At depth $n$ assign the integers $1,\ldots,n$ to the two sides. Write $S$ for the sum so far, $P,Q$ for the two products, and $u=1/P,v=1/Q$. The closed test uses
$$
 I=[S,S+(u+v)/n].
$$
Indeed, each additional factor is at least $n+1$, so each remaining series is bounded by its geometric majorant. This is the interval used in [minimumnz's earlier Lean reduction R1](https://github.com/lefttosolve2/open-math-agents/pull/153448), which established the compactness criterion and reported six normalized survivors at depth 50,000.

For this paragraph label the sides so $u\ge v$. Put $m=n+1$. Relative to $S$, the children are
$$
 [v/m, v/m+(u+v/m)/m],\qquad
 [u/m, u/m+(v+u/m)/m].
$$
They overlap and lie within their parent. Direct subtraction gives the total length lost at the two outer ends and the length covered twice,
$$
 g=\frac{u}{nm^2}+\frac{v}{n},\qquad o=\frac{v(m+1)}{m^2}.                 \tag{1}
$$
The [Lean file](Intervals.lean) checks these identities, the endpoint ordering, a digit estimate used below, and the normalized weight identity.

Consider all descendants of a depth-$N$ interval with initial weights $u_0,v_0$. At depth $n\ge N$ the sum of $u+v$ over its descendants is $(u_0+v_0)(n+1)/(N+1)$, because the two children multiply this weight in total by $(n+2)/(n+1)$. The sum of $\sqrt{uv}$ is
$$
 2^{n-N}\sqrt{u_0v_0 N!/n!}.
$$
For $N\ge16$ this second sum falls by a factor at most $1/2$ at every step. Thus (1), $v\le\sqrt{uv}$ and $o\le2v/n$ give
$$
 \sum_{\text{all descendants including the root}}(g+o)
 \ \le\ \frac{u_0+v_0}{N(N+1)}+\frac{6\sqrt{u_0v_0}}N.                   \tag{2}
$$
In the first term we used $\sum_{n\ge N}1/(n(n+1))=1/N$.

Outside the union of all these gaps and overlaps a point of the root interval has exactly one path down the tree. The widths tend uniformly to zero since $u,v\le1$. The path therefore has the prescribed sum. Paths eventually using just one side give only countably many totals, which can be discarded in a measure assertion. Hence (2) bounds the length inside the root interval where the number of genuine continuations differs from one.

## A finite certificate for the six branches

The [verifier](verify.py) uses arbitrary-precision integers. Run `python3 verify.py`. Its coarse stage starts after assigning 1 on the first side, assigns 2 there as well, and branches at every later integer through 1000. It tracks $R=PQ(2-S)$. Assigning $m$ to the first side replaces $R$ by $mR-Q$ and $P$ by $mP$, with the symmetric rule for the second side. It keeps exactly those intervals meeting $J$. Nesting makes this pruning exact. Six prefixes survive, four with 3 on the first side.

Here is how the verifier skips the long stretches between forced assignments. In each surviving prefix let $p$ be the smaller product and $q$ the larger. Call the side starting with product $p$ sparse and keep that label fixed. The entire future contribution of the other side is between 0 and $1/(1000q)$. For all $y\in J$ simultaneously, enclose the remaining sparse contribution in
$$
 [R/(pq)-10^{-523}-1/(1000q),\ R/(pq)+10^{-523}].
$$
Throughout this paragraph $R,p,q$ in the initial interval denote the values at depth 1000. Later $p$ is updated with each forced sparse digit. The code rounds outwards to a grid of spacing $10^{-1100}$.

If the next sparse digit is $j$, its remaining sum $r$ satisfies
$$
 1/j\le pr\le 1/j+1/j^2<1/(j-1).                                      \tag{3}
$$
The upper bound includes the entire sparse tail allowed at depth $j$. The same inequalities apply to finite test survivors: split the terminal interval allowance arbitrarily between the two sides within their separate bounds. Such a split exists since the two allowances add. For either side the value including its terminal allowance obeys every earlier bound, by nesting the individual intervals. If no sparse digit occurs before or at a terminal depth $M$, then $pr\le 1/M$.

The code finds an integer $j$ for which the whole current enclosure lies strictly between $1/(pj)$ and $1/(p(j-1))$. This forces $j$ for all survivors reaching depth $j$ or beyond. For a survivor stopping at $M<j$, no sparse digit can occur in the remaining steps through $M$, by the lower bound in (3). Update $p$ to $pj$ and subtract $1/(pj)$ using the old product in this last expression. No dense terms need to be evaluated individually.

Finally, writing $[l,h]$ for the resulting enclosure, choose a cutoff $N$ beyond the last assigned digit with
$$
 l>0,\qquad pN(h+E)<1,
$$
where $E$ is the rounded-up initial dense allowance. This forces all intervening digits onto the dense side. Conversely, the partial sum formed in this way at $N$ leaves an actual residual between $l$ and $h+E$, since we can restore the unused portion of the initial allowance. Thus the entire interval $J$ lies strictly inside this depth-$N$ interval. Every ancestor also contains $J$ strictly. This proves both survival and uniqueness within the prefix through the certified depth, independently of whether a given target has a genuine infinite continuation.

| First three sparse digits, ignoring 1 | Forced through $N$ | Relative exceptional length bound in units of $10^{-15}$ |
|---|---:|---:|
| 4, 6, 15 | 2406326889674931242407 | 4 |
| 2, 3, 5 | 440958193917759997274 | 10 |
| 4, 5, 49 | 466510205802554203668716 | 4 |
| 2, 3, 7 | 26935919938285549217380 | 4 |
| 3, 29, 36 | 679348859648744770546429 | 4 |
| 2, 8, 67 | 396422484882673790055 | 5 |

The minimum exceeds $10^{20}$, proving Theorem 2. In (2) take $u_0=1/p$ and use $v_0\le1/q$ with $q$ still the original dense product. Since $p<q$, division by $|J|=2\cdot10^{-523}$ gives an upper bound
$$
 10^{523}\left(\frac1{pN^2}+\frac{3}{N\sqrt{pq}}\right).
$$
The verifier rounds the square root down and the two bounds up. Summing the table gives Theorem 1. No other normalized path can enter $J$ because it would have to pass the depth-1000 test.

## Counting multiplicity over the real line

At depth $n\ge2$ let $C_n(y)$ count the normalized intervals containing $y$. From the root $u=1/2,v=1$ at depth 2, the weight identity gives $\int C_n=(n+1)/(2n)$. Each refinement changes the indicator of a parent by $-1$ on gaps and $+1$ on overlaps, up to endpoints. By (2) summed over the finitely many depth-16 parents, $\sum_n\int|C_{n+1}-C_n|<\infty$. Thus the counts converge almost everywhere and in $L^1$. Almost every point lies in only finitely many gap or overlap events. Beyond their last occurrence each surviving prefix continues uniquely, so the limiting count equals $M$ except on a null set. This also proves the integral identity for any initial prefix, with value $(u_0+v_0)/(N+1)$.

If a total has infinitely many representations, there must be branching at unbounded depths. Each such point belongs to infinitely many overlap intervals. At level $n$ each overlap has length at most $2/(n\sqrt{n!})$ by (1) and $PQ=n!$, and there are at most $2^n$ of them. The series of their lengths raised to any fixed positive power converges. The Hausdorff covering criterion proves the dimension assertion.

There is also a direct probabilistic interpretation. Give each prefix weight $(u+v)/(n+1)$. The sum of child weights equals the parent weight, so after normalization these define a probability on assignments. This law is a mixture: choose one of the two sides at depth 2 with probabilities proportional to its reciprocal product, and independently assign each $j\ge3$ to that side with probability $1/(j+1)$, to the other with probability $j/(j+1)$. Indeed multiplying the latter probabilities telescopes, and each assignment to the chosen side introduces an extra factor $1/j$. This gives precisely the stated cylinder weights divided by the root weight.

Under either component the number of assignments to the chosen side through $N$ is asymptotic to $\log N$ almost surely. Its expectation is $\log N+O(1)$ and its variance is at most its expectation. Apply Chebyshev and Borel–Cantelli along $N_r=\lfloor\exp(r^2)\rfloor$, then use monotonicity between these indices. A null family of paths maps to a Lebesgue-null set of totals: cover the family by cylinders of arbitrarily small total probability and use $|I|=(u+v)/n$ on each cylinder, at most twice its unnormalized weight. This proves the last assertion of Theorem 3 for every representation of almost every total.

## Scope and provenance

The earlier R1 work supplied the closed-interval criterion and the integer residual recurrence. The jump certificate, local multiplicity estimate, global multiplicity formula and distribution of the sparse side are the results developed here. Searches of the original entry, Left to Solve submissions and literature on complementary Engel expansions found no prior proof of these statements. Independent priority confirmation and review remain pending. The Lean checks cover the local algebra. The finite certificate and measure arguments use Python and written proofs respectively.
