# The perimeter, diameter and inradius diagram for planar convex bodies

Dev Pratap Singh · Twenty-second edition · 30 December 2026

[Paper](Perimeter.pdf) · [LaTeX](Perimeter.tex) · [Edition history](https://devsingh05.github.io/math/results/perimeter-diagram/#history)

## Two perimeter problems

Theorem 1.1 determines the full interval of perimeters of planar convex bodies at fixed diameter and inradius. A circular slice and an isosceles triangle first tie at an inradius strictly between $0.263555$ and $0.263556$ when the diameter is one.

For the second problem, fix diameter one and circumradius $R$. The centers of disks of radius $t$ contained in a body form its inner parallel body. How large can its perimeter be? Write $N(R,t)$ for the answer.

## The complete order at all depths

**Theorem 75.1** gives the missing order above $t_4$. Theorems 29.1, 34.1 and 63.1 and the earlier comparisons cover the smaller depths. At diameter one the four changes occur near 0.42315585, 0.45297280, 0.49070776 and 0.49647198. Exact definitions and verified brackets are in the paper.

For every $t_4<t<1/2$ write $U_0=t+(1-2t)/\sqrt3$. In increasing circumradius the full list in the positive strict range is

| Circumradius | Maximizing normalized inner body |
| --- | --- |
| $U_0<R\le\rho$ | Clipped equilateral model |
| $\rho\le R\le R_6$ | Best feasible full intersection |
| $R_6\le R<R_{65}$ | Aligned six-arc body |
| $R_{65}\le R<R_{54}$ | Stationary asymmetric five-arc body |
| $R_{54}\le R<R_0$ | Four-arc merger |
| $R_0\le R\le R_c$ | Best feasible full intersection |
| $R_c\le R<E$ | Symmetric five-arc body |
| $E\le R<1-t$ | Full symmetric intersection |

At $\rho$ the two descriptions agree. At $R_6$ the full and aligned bodies tie. At $R_c$ the full and symmetric five-arc bodies tie. These are the only ties between different normalized bodies and contact triples up to isometry in this range. At $R_{65}$ and $R_{54}$ a unit arc disappears. The first loss of optimality of the full model is now located exactly at $R_6$.

For $R\le U_0$ use the constant-width case. From $R=1-t$ onwards the maximum is zero. Theorem 16.1 describes all the original outer bodies for each winning triple.

The proof starts with every tilt on a diameter chord. Sections 73–75 change the depth while keeping the inner body and its normals fixed. The largest allowed angle decreases, and so does the value at that angle. At the fourth critical depth a separate linear estimate finishes the comparison.

## The first-loss bracket in the preceding edition

In the twenty-first edition the complete order reached $t_4=0.49647198130275654\ldots$ at every radius. **Sections 64–67** give comparisons for every remaining depth $t_4<t<1/2$.

Let $e^2=(1/2-t)/(1-t)$ and $b(e)=r_c-0.07e+0.39e^2$, using the crossing in Theorem 1.1. Write $R_L=1-t-(1-2t)b(e)$. The radius $R_6$ is the equality of the aligned six-arc body with the best feasible full intersection. The latter uses all three prescribed disks and needs no cut. Here $R_0$ is the one-unit radius and $\rho$ is the first radius of the full branch.

| Radius | Global comparison |
| --- | --- |
| $\rho\le R\le R_L$ | The best feasible full model wins uniquely up to isometry of the normalized body and triple. |
| $R_L<R\le R_6$ | The full model wins, with a tie at the right endpoint by Theorem 75.1. |
| $R_6<R<R_0$ | Every full intersection is strictly suboptimal. |

**Corollary 67.2** places the infimum of the radii with strict loss in the closed bracket $[R_L,R_6]$. The width decreases to zero as the depth increases. Its supremum lies between 0.00003667109417118680 and 0.00003667109417118681 times the diameter. **Theorem 67.1** gives the sharp lower estimate

$$
 N(R,t)-(1-2t)P_f(R,t)>C(t)\frac{(R-R_6)(R_0-R)}{R_0-R_6}
$$

for $R_6<R<R_0$. Here $P_f$ is normalized and $C(t)$ cannot be increased at that depth.

**Theorems 65.1 and 66.1** continue the aligned six-arc body to the disappearance of a unit arc at $R_{65}$. It is strictly locally optimal for $R_6\le R<R_{65}$ and uniquely optimal among bodies at its chosen triple. The radius width $R_{65}-R_6$ has a unique maximum of about 0.00018470727070936536 at depth 0.49861013456616385741. By Theorem 75.1 this is the actual maximum width of the globally winning six-arc interval.

## The sharp endpoint of the four-arc order

**Theorem 63.1** determines every winning normalized inner shape at every feasible radius through depth $t_4$. The consecutive endpoint $T_*$ of the earlier order is exactly $t_3$. In particular

$$
0.490707758897721815419979<T_*<0.490707758897721815419980,
$$

$$
0.496471981302756540772351<t_4<0.496471981302756540772352.
$$

The sharper result concerns the global classification. The two opening depths were located earlier. Through $t_3$ the best full intersection gives way directly to a four-arc merger once the earlier depth $t_\ddagger$ has been passed. At every $t_3<t\le t_4$ a stationary asymmetric five-arc cut intervenes. The number of distinct ties remains two. An aligned six-arc interval opens just above $t_4$.

**Theorem 61.1** rules out shorter chords after the first tie and before the one-unit radius for $0.482\le t\le t_3$. **Corollary 62.4** treats the missing smaller radii through $t_4$. It proves uniqueness of the best feasible full intersection there and bounds the loss for large angular gaps. It transports a perimeter bound at the tie by controlling the change of support of each prescribed disk. The sharp transition follows by joining these results to the preceding classifications.

## The unrestricted five-to-four transition

**Theorems 60.1 and 63.1** determine the optimal shapes among all admissible bodies for every depth from $t_3$ to $t_4$, approximately 0.490708 to 0.496472, from the first feasible full intersection through the remaining positive-area radii. The result connects the two local diagrams without any assumption about the contact triangle or the types of arcs.

| Radius | Maximizing normalized inner shape |
| --- | --- |
| $\rho\le R<R_b$ | Best full intersection |
| $R=R_b$ | Full intersection and the selected cut |
| $R_b<R<R_{54}$ | Asymmetric five-arc body |
| $R_{54}\le R<R_0$, with $R>R_b$ | Four-arc merger |
| $R_0\le R<R_c$ | Full intersection with one unit outer chord |
| $R=R_c$ | Full intersection and symmetric cut |
| $R_c<R<E$ | Symmetric five-arc body |
| $E\le R<1-t$ | Full symmetric intersection with two unit outer chords |

The five-arc interval starting at $R_b$ has zero width at $t_3$. There the cut tying the full model is the four-arc merger. At every larger depth through $t_4$ the tie is with the stationary five-arc body. At $R_{54}$ one unit arc vanishes. The width $R_{54}-R_b$ increases strictly to approximately 0.000361585501290049316 at $t_4$.

**Corollary 60.2** gives a jump greater than one in the first radius derivative of the actual maximum at the first tie. When $t>t_3$ the derivative is continuous at $R_{54}$, and the left second derivative exceeds the right by more than $1/(4(1-2t))$.

The earlier neighborhood to the left of the first tie now extends down to the first feasible full intersection.

## All cuts on a diameter chord

**Theorem 54.1** determines the winner among all bodies for which two circumcontacts are a diameter apart. In the notation of the paper this means $u=a$. For $t_3\le t\le t_4$ and $R_b\le R<R_0$ the only maximizing normalized inner body and contact triple up to isometry are as follows.

| Radius | Optimal shape under the diameter-chord condition |
| --- | --- |
| $R_b\le R<R_{54}$ | Stationary five-arc cut |
| $R_{54}\le R<R_0$ | Four-arc merger |

Let $q_0$ be the selected tilt and $P_*$ the constrained optimum. At any other tilt $q'$ the normalized perimeter $P_h$ satisfies

$$
P_*-P_h>0.003(q'-q_0)^2.
$$

Angles are in radians. The coefficient is a lower bound. The two depth endpoints are approximately 0.49070776 and 0.49647198. The stationary equality radius is $R_b$, the change of cut occurs at $R_{54}$, and $R_0$ is the one-unit radius.

**Corollary 56.2** restricts any remaining competition to triples with $p<u<a$ and $q>q_*(u)$. Here $p$ is the largest half-gap for the best feasible full model, and $q_*(u)$ is the tilt at which one unit arc disappears. At $R_b$ the best full model ties the selected cut. Sections 57–60 exclude these remaining triples.

## The complete order through depth 0.482

**Theorem 50.1** extends the ordered classification at every feasible radius from depth 0.47 to 0.482. The earlier bound of 0.453 was raised to 0.47 in Theorem 47.1. In the new range the best full intersection gives way to an asymmetric four-arc body. One unit arc disappears at the optimal tilt. The entire radial order appears in the table below.

Let $T_*$ be the endpoint through which the order with two ties holds consecutively above $t_\ddagger$. The nineteenth edition gave the following bounds, now sharpened to equality at the right end.

$$
0.482\le T_*\le t_3=0.490707758897721815419979\ldots .
$$

**Theorem 45.1** locates the unique transverse crossing $R_m$ between the four-arc merger and the best full intersection for $t_\ddagger<t\le t_4$. It gives a sharp quadratic lower bound for the gain on $R_m<R<R_0$ with coefficient $C(t)$.

## When five arcs beat four

For $t_3\le t\le t_4$ fix a diametral outer chord and let $R_b\le R<R_0$. **Theorem 48.1** compares the two cuts about the right vertices up to the merger with the asymmetric chain that opens a fifth arc. Among these two families the winner is unique up to isometry.

| Radius | Best cut among the two families |
| --- | --- |
| $R_b\le R<R_{54}$ | Asymmetric five-arc body at the stationary tilt |
| $R_{54}\le R<R_0$ | Four-arc merger |

The width $R_{54}-R_b$ increases strictly from zero to approximately 0.000361585501290049316. The selected cut is a strict local maximum in the contact angles against all admissible bodies. Theorem 54.1 extends the comparison to every arc assignment on that chord.

## All cuts up to the merger tilt

**Theorem 51.1** covers arbitrary inner bodies with a diametral outer chord and tilt from zero to the merger tilt $q_m$. In the five-arc interval $R_b\le R<R_{54}$, the stationary five-arc body beats all of them. In normalized units its advantage over every such body is greater than

$$
\frac{3}{800}\left(\frac{R_{54}-R}{1-2t}\right)^2 .
$$

From $R_{54}$ to $R_0$ the four-arc merger wins in this sector. A body improving on the selected cut would need either a smaller largest half-gap or a greater tilt.

## A sharp gain over full intersections

Take any depth between the two transition depths below, including the endpoints. Theorem 43.1 joins the two crossings by an analytic radius $R_b(t)$. At each interior depth the best full intersection and the stationary asymmetric five-arc body tie there. Both are locally optimal in the contact angles. The unrestricted tie is proved in Theorem 60.1.

**Theorem 44.2** compares the unrestricted maximum with the best feasible full intersection. Write $P_f$ for the perimeter of that intersection in units of $1-2t$. For every $R_b(t)<R<R_0(t)$,

$$
N(R,t)-(1-2t)P_f(R,t)>
C(t)\frac{(R-R_b(t))(R_0(t)-R)}{R_0(t)-R_b(t)}.
$$

No full intersection can win anywhere in this open interval. Its width decreases with depth and is always greater than $0.00109466890523973640004$. Theorem 60.1 gives the maximizing shape throughout the interval.

The coefficient is best possible at every depth, as seen by approaching $R_0$ from below. The sharp coefficient valid simultaneously for all these depths satisfies

$$
1.398436030835581046<C(t_3)<1.398436030835581047.
$$

Proposition 44.1 computes the rate $C(t)$ on the larger interval $t_\ddagger<t<1/2$. It is strictly increasing and strictly convex in depth, with endpoint limits zero and two.

## An aligned six-arc interval

**Lemma 40.1** isolates a change near the following depth and radius.

$$
0.496471981302756540772351<t_4<0.496471981302756540772352,
$$

$$
0.501727096442198723785905<R_4<0.501727096442198723785906.
$$

**Theorem 42.1** determines the winners among all admissible bodies in a neighborhood of this pair. Read the rows in increasing order of the circumradius.

| Depth | Maximizing inner bodies near the change |
| --- | --- |
| Through $t_4$ | Full three-arc intersection, then the asymmetric five-arc body |
| Just above $t_4$ | Full three-arc intersection, aligned six-arc body, then the asymmetric five-arc body |

The transition from the full intersection is a tie. The change from six arcs to five occurs when a unit arc shrinks to a point. In the six-arc interval the center of the new cut and a vertex of the body lie on the same line through the circumcenter.

Let $z=t-t_4$ tend to zero from above. The six-arc interval has width $\lambda_4 z+O(z^2)$ in the original radius. The tie occurs earlier by $\nu_4 z^2+O(z^3)$ than the crossing obtained by comparing just the full and five-arc models. The constants satisfy

$$
0.14966118462039<\lambda_4<0.14966118462040,\qquad
0.09412386641747<\nu_4<0.09412386641749.
$$

Section 41 uses 443 support bounds and two local comparisons. The stationary equations use separate tilts for the prescribed third disk and the lower endpoint of the cut. The intervals of depth and radius in this theorem are local. Theorem 60.1 joins the two asymmetric five-arc ranges.

## An asymmetric five-arc interval

**Theorems 37.1 and 39.1** locate a transition at a pair of parameters satisfying

$$
0.490707758897721815419979<t_3<0.490707758897721815419980,
$$

$$
0.504614434418987550619428<R_3<0.504614434418987550619429 .
$$

The order below applies in a neighborhood of this pair and compares **all** admissible bodies there. It is read in order of increasing circumradius.

| Depth | Winning shapes near the crossing |
| --- | --- |
| Through $t_3$ | Full three-arc intersection, then the four-arc merger |
| Just above $t_3$ | Full three-arc intersection, asymmetric five-arc body, then the four-arc merger |

The change from the full intersection is a tie. At the change from five arcs to four, an arc has shrunk to a point. The diameter is normalized to one. Writing $z=t-t_3$ for positive excess depth, the new five-arc interval has length $\lambda_3 z+O(z^2)$ in circumradius, where

$$
0.10235380368639<\lambda_3<0.10235380368641.
$$

The true tie precedes the crossing of the full and four-arc formulas by $\nu_3 z^2+O(z^3)$, with $0.25157385128057<\nu_3<0.25157385128058$. This five-arc body is asymmetric. The symmetric one in Theorem 32.1 occurs in a different interval.

**Lemma 38.1** uses 175 upper bounds to reduce the global comparison to two small rectangles of contact angles. Each bound comes from nonnegative weights on support constraints. The verifier checks the resulting inequality with the residual error included. The data and verifier are in this directory.

Theorem 63.1 proves that the four-arc order persists exactly through the third opening.

## The four-arc interval

**Theorem 35.1** determines which shape overtakes the full intersection just below $R_0(t)$ at every $t_\ddagger<t<1/2$. The symmetric cut in the eleventh edition can itself be improved. At the optimum, the third normal moves until one of the two new unit arcs vanishes. Three prescribed arcs and a single unit arc remain. The size of the interval in this theorem depends on depth.

**Theorems 36.1, 47.1, 50.1 and 63.1** give the following order. For $t_\ddagger<t\le t_3$, the strict range has two ties. The radii and arc models are defined in Sections 23, 24, 30–36, 45–47 and 49–50. Here $R_f=R_m$.

| Radius in increasing order | Maximizing inner shape |
| --- | --- |
| $U<R\le\rho$ | Clipped equilateral body |
| $\rho\le R\le R_f$ | Full isosceles intersection with two diametral chords |
| $R_f\le R\le R_0$ | Asymmetric four-arc model |
| $R_0\le R\le R_c$ | Full intersection with one unit outer side |
| $R_c\le R\le E$ | Symmetric five-arc model |
| $E\le R<1-t$ | Full symmetric intersection with two unit outer sides |

Both adjacent rows apply where they meet. Omit zero-length arcs at the endpoints. Only $R_f$ and $R_c$ have distinct winning triples. The width of the new interval satisfies

$$
R_0(t)-R_f(t)=\kappa(t-t_\ddagger)+O((t-t_\ddagger)^2),\qquad
0.130220065040127067<\kappa<0.130220065040127068.
$$

Above the third opening use the five-to-four order at the start of this note through the fourth opening. The finite selection rule applies at all depths.

## A second sharp depth

**Theorem 34.1** determines the exact upper endpoint of the order with one tie in the strict range. The tenth edition proved that the order holds through depth $0.424$. The sharp endpoint satisfies

$$
0.452972805653380122398878<t_\ddagger<0.452972805653380122398879.
$$

At $t_\ddagger$ the order still holds. At every greater depth below $1/2$, two unit disks can cut the corner shared by the longest chords and strictly improve on every feasible full intersection just below the radius $R_0(t)$ of Proposition 24.1. The proof uses different weights on two support estimates at the shared corner.

**Theorem 32.1** classifies the entire interval from $R_0(t)$ to $E(t)$ at every $0.424\le t<1/2$. Above the first critical depth the crossing radius $R_c(t)$ from Section 30 extends analytically to all depths below $1/2$. The best full intersection wins through $R_c$, where it ties with the symmetric five-arc body. The latter wins up to $E$, where its unit arcs disappear. There are no other ties on this interval.

## Where three arcs give way to five

**Theorem 30.1** gives the full order above the sharp threshold $t_\dagger$ through depth $53/125=0.424$. At each such depth there is one tie between distinct contact triangles in the strict range. Let $E(t)$ be the terminal radius from Proposition 24.1. The tie occurs at a unique radius $R_c(t)$ between $E(t)-0.001$ and $E(t)$.

- The scalene full intersection and the symmetric five-arc body both win at $R_c$.
- Only the symmetric five-arc body wins between $R_c$ and $E$.
- At $E$ it becomes the full symmetric intersection.

The other phases keep their previous order. The result covers every feasible radius. To exclude other ways of trimming a corner, the proof slides a unit chord on one prescribed circle and varies the other two contacts independently.

**Corollary 30.2** measures the new interval. Put $z=t-t_\dagger$. As $z$ tends to zero from above,

$$
E(t)-R_c(t)=\lambda z+\mu z^2+\nu z^3+O(z^4).
$$

| Coefficient | Strict lower bound | Strict upper bound |
| --- | ---: | ---: |
| $\lambda$ | 0.137428096337745 | 0.137428096337746 |
| $\mu$ | −1.553164046717 | −1.553164046716 |
| $\nu$ | −4.557813992 | −4.557813991 |

## The first sharp depth

**Theorem 29.1** determines the largest depth through which the order of Theorem 25.1 holds at every feasible radius. The eighth edition proved that $17/50$ suffices. The exact answer satisfies

$$
0.423155856205871720887730<t_\dagger<0.423155856205871720887731.
$$

The order holds at the endpoint. Lemma 28.1 identifies it as the unique root in $(0,1/2)$ of

$$
16t^{10}+32t^9-336t^8+432t^7+552t^6-1708t^5+1502t^4-540t^3+29t^2+28t-5.
$$

After the clipped equilateral shape, the three prescribed disks suffice for the entire remaining order through this depth. The proof switches between testing one chord and two. On the final strip the comparison becomes an equality at one corner. Differentiating a bound on the excess settles the approach to that corner.

**Theorem 28.2** proves sharpness. For every fixed $t_\dagger<t<1/2$, a symmetric five-arc body wins on a left neighborhood of the terminal radius $E(t)$. On that interval every feasible full intersection loses strictly. The neighborhood depends on the depth. This five-arc model of Section 12 is distinct from the one between four and six arcs in Section 21.

## Equilateral contacts and common maximizers

Write $d=1-2t$ and $U=t+d/\sqrt3$. For $0<t<1/2$ the equilateral cutoff is

$$
\rho=\sqrt{(1-t)^2-d^2/4}-\frac{d}{2\sqrt3}.
$$

**Theorem 23.1** gives the exact maximum for $U<R\le\rho$. Its cut angle runs all the way to $\pi/6$, extending the explicit all-depth interval $c\le1/5$ of the seventh edition. In the open interval there are nine boundary arcs. At the right endpoint only three remain. Corollary 24.2 rules out a return to equilateral contacts before the Jung radius.

**Theorem 25.1** gives the complete order for every $0<t\le17/50$. Up to $U$ the inner body has constant width. Next comes the clipped equilateral model. From $\rho$ onward the three prescribed disks alone suffice. The first two rows of Proposition 24.1 have two and then one diametral corner chords in their interiors. The last row has two unit outer chords, with three at the Jung radius. The proof bounds the perimeter lost by trimming the longest corner chord. The depth $17/50$ is a sufficient bound.

**Theorem 26.1** answers a separate question at every positive depth with $1/2<R\le1/\sqrt3$ and $t<1-R$. A common maximizer of inner area and perimeter exists exactly in the following cases.

- At $R=\rho$ through depth $t_c$.
- At $R=R_0(t)$ through depth $t_L$.
- Throughout $R\ge R_{\rm end}(t)$.

Proposition 24.1 defines the two larger radii. The [inner area paper](https://devsingh05.github.io/math/results/sharp-inner-area/) gives $0.19828820<t_c<0.19828821$ and $0.26018692<t_L<0.26018693$. At each listed parameter every perimeter maximizer also maximizes area.

## A finite selection rule for every depth

Corollary 17.2 gives all values and equality cases. At $t\ge 1-R$ every admissible body gives zero. Before extinction the diameter bound $\pi(1-2t)$ is attained precisely in the range

$$
R\le t+(1-2t)/\sqrt3 .
$$

In the remaining range every maximizer touches its circumcircle in exactly three points. The seventh edition determines the inner body from a winning triple.

- **Theorem 16.1** proves uniqueness for each winning triple. Divide inner lengths by $1-2t$. The body is the intersection of three prescribed disks of radius $B=(1-t)/(1-2t)$ and three unit disks centered at the opposite support points. Its boundary has at most nine circular arcs. The bound is sharp.
- **Theorem 17.1** gives tests for candidate configurations and a finite rule for selecting all winners. Each connected component of the candidate set at fixed inputs gives one perimeter value. The comparison decides ties for algebraic inputs. For any fixed rational depth the winning relation in the strict range is semialgebraic.
- **Theorem 18.1** gives an explicit interval next to constant width for every positive depth. At $R=27/50$ and $t=1/4$ it gives a nine-arc optimizer and the rigorous enclosure

$$
1.57024074057462 < N(27/50,1/4) < 1.57024074057463.
$$

The selection rule is a mathematical algorithm. Its general cell decomposition may be expensive. The code here checks individual parts of the argument. It does not implement a general-purpose solver or enumerate a short list of phase boundaries at arbitrary depth.

**Correction.** The abstracts of editions three through six and the summaries in editions three and four miscounted the arcs of the clipped equilateral model. Its six disks contribute nine boundary arcs on the open clipped interval. The perimeter formula in Theorem 10.1 is unchanged. The asymmetric model of Section 11 has six arcs.

## The complete order near depth one half

Set $e=\sqrt{1/2-t}$, $R=1/2+e^2(1-2r)$ and $k=r/e$. Theorem 22.1 gives an explicit classification for every $0<r<1/2$ simultaneously once $e$ is sufficiently small and positive. It removes the gaps left by the earlier formulas. There are two ties between nonisometric contact triples in the strict range.

The four-arc and six-arc families are separated by a five-arc family. In order of increasing $k$, the thresholds are

$$
\kappa_-(e)=8-232e+O(e^2),\qquad
\kappa_+(e)=8-136e+O(e^2).
$$

Each change is a merger of arcs. Neither gives two distinct winning triples. The interval between them has width $96e+O(e^2)$ in $k$. For fixed $2<k<8$, Theorem 19.1 also gives a fourth-degree expansion of $N/(2e^2)$ with error $O_k(e^5)$. The sixth edition gave an error of order $e^3$ on the same approximation.

The asymptotic proof has an existential threshold. Theorem 75.1 now proves this order throughout the interval above the fourth opening.

## Checks

Use Python 3.10 or later with assertions enabled. Four, Bridge and Terminal require SymPy and were tested with version 1.14.0. Opening, Tilt, SixthArc, Turn, Curve, RateCheck, Gain, Cap, Sector, Rise470, Swing, CutChoice, Sweep, LiftFinal, Transfer, Relay, TiltTail, Beyond, Penalty, Meridian, Below, Stationary, StationaryTail, Late, Before, Masses, SmallAngle, CapTransfer, FarLoss, FullBarrier, InnerBarrier, OuterBarrier, AlignedSix, Excess, FirstLoss, CapLast, LastTilts, LastSmall, AlignedRange, Tangent, DepthSlide and FourthCost use python-flint 0.9.0. Keep all three JSON data files with the scripts. Run each command separately.

    python3 Short.py
    python3 Lower.py
    python3 Sign.py
    python3 Angles.py
    python3 Example.py
    python3 Near.py
    python3 Gaps.py
    python3 Chords.py
    python3 Four.py
    python3 Bridge.py
    python3 Two.py
    python3 Terminal.py
    python3 Strip.py
    python3 More.py
    python3 Geometry.py
    python3 Crossing.py
    python3 Width.py
    python3 Edge.py
    python3 Shift.py
    python3 Scalar.py
    python3 Joint.py
    python3 Last.py
    python3 Onset.py
    python3 Verify.py
    python3 Patch.py
    python3 Tips.py
    python3 Exchange.py
    python3 Opening.py
    python3 Bounds.py
    python3 Full.py
    python3 Tilt.py
    python3 SixthArc.py
    python3 Outer.py
    python3 Window.py
    python3 Turn.py
    python3 Curve.py
    python3 RateCheck.py
    python3 Gain.py
    python3 Cap.py
    python3 Sector.py
    python3 Rise470.py
    python3 Swing.py
    python3 CutChoice.py
    python3 Sweep.py
    python3 LiftFinal.py
    python3 Transfer.py
    python3 Relay.py
    python3 TiltTail.py
    python3 Beyond.py
    python3 Penalty.py
    python3 Meridian.py
    python3 Below.py
    python3 Stationary.py
    python3 StationaryTail.py
    python3 Late.py
    python3 Before.py
    python3 Masses.py
    python3 SmallAngle.py
    python3 CapTransfer.py
    python3 FarLoss.py
    python3 FullBarrier.py
    python3 InnerBarrier.py
    python3 OuterBarrier.py
    python3 AlignedSix.py
    python3 Excess.py
    python3 FirstLoss.py
    python3 CapLast.py
    python3 LastTilts.py
    python3 LastSmall.py
    python3 AlignedRange.py
    python3 Tangent.py
    python3 DepthSlide.py
    python3 FourthCost.py

[Short](Short.py) and [Lower](Lower.py) use integer interval tests. [Sign](Sign.py) checks the correction polynomial. [Angles](Angles.py) compares angle sums for rational rays and rational $B$ by counting turns exactly. [Example](Example.py) verifies the enclosure above by rational bounds. [Four](Four.py) and [Bridge](Bridge.py) check series coefficients in Sections 19 and 21.

[Near](Near.py) expands the angular separation polynomial. [Gaps](Gaps.py) checks 64 bounds on the angular cost and 6,399 terminal boxes for short gaps. [Chords](Chords.py) verifies the seven depth intervals by rational bounds on square roots.

[Two](Two.py) checks the one-chord and two-chord comparisons, with 313 terminal rectangles. [Terminal](Terminal.py) checks the polynomial and isolates its unique root in the depth interval. [Strip](Strip.py) imports the interval operations from Two and checks the derivative on 512 rectangles. Keep these files together.

For Section 30, [More](More.py) extends the chord comparison, [Geometry](Geometry.py) checks the sliding chord and curvature bounds, [Crossing](Crossing.py) proves the strict crossing estimates and [Width](Width.py) encloses the three coefficients. Keep these files with Two.py.

[Edge](Edge.py) and [Shift](Shift.py) check the two displacement comparisons. [Scalar](Scalar.py) checks the signs at the ends of the crossing interval. [Joint](Joint.py), [Last](Last.py) and [Onset](Onset.py) check the shared corner and second threshold. These files use Two.py and the Python standard library.

[Verify](Verify.py) checks tilt and support inequalities, [Patch](Patch.py) extends the angular comparison, [Tips](Tips.py) verifies incidences and [Exchange](Exchange.py) checks the differentiated equations and growth rate. Keep them with the earlier scripts.

[Opening](Opening.py) isolates the simultaneous zero and checks the coefficients. [Bounds](Bounds.py) uses [Weights.json](Weights.json) to verify 2,382 strict comparisons and 172 angular exclusions. It requires no optimization software. [Full](Full.py) and [Tilt](Tilt.py) check the remaining two rectangles.

[SixthArc](SixthArc.py) isolates the second opening and checks the derivatives. [Outer](Outer.py) uses [Plan.json](Plan.json), Bounds.py and Two.py to verify 3,634 strict comparisons and 234 exclusions. [Window](Window.py) and [Turn](Turn.py) check the last two rectangles. No optimization software is needed for these checks.

[Curve](Curve.py) checks the stationary continuation in 4,096 cells. [RateCheck](RateCheck.py) checks the two curvature signs. [Gain](Gain.py) uses Curve.py and verifies the lower bound, including the third derivative test on 37,685 rectangles.

[Cap](Cap.py) and [Sector](Sector.py) verify the four-arc crossing and a range of tilts. [Rise470](Rise470.py) checks the rotated probes in 8,363 boxes. [Swing](Swing.py) verifies the remaining angular comparisons in 56,949 boxes. [CutChoice](CutChoice.py) checks the two families and the width of the five-arc interval. Keep the scripts in the same folder.

[Sweep](Sweep.py) and [LiftFinal](LiftFinal.py) verify the long-chord bounds on the two successive depth intervals. [Transfer](Transfer.py) checks the variable rotation estimate. [Relay](Relay.py) treats arbitrary cuts up to the merger tilt. Run these with the earlier scripts in the same directory.

[TiltTail](TiltTail.py) checks the comparison above the selected tilt. [Beyond](Beyond.py) checks the intervening tilts and [Penalty](Penalty.py) verifies the quadratic loss. [Meridian](Meridian.py) and [Below](Below.py) check two regions with shorter chords. Keep these files with the earlier scripts.

[Stationary](Stationary.py) verifies the stationary branch at interior half-gaps. [StationaryTail](StationaryTail.py) and [Late](Late.py) exclude the remaining tilts in the two cases. Run these in the same directory as the earlier scripts.

[Before](Before.py) checks the four-arc choice. [Masses](Masses.py) and [SmallAngle](SmallAngle.py) bound the cost at fixed angles. [CapTransfer](CapTransfer.py) and [FarLoss](FarLoss.py) finish the estimates at the largest gaps.

[FullBarrier](FullBarrier.py), [InnerBarrier](InnerBarrier.py) and [OuterBarrier](OuterBarrier.py) check the full side. [AlignedSix](AlignedSix.py) verifies the two curves and the maximum width. [Excess](Excess.py) and [FirstLoss](FirstLoss.py) cover the sharp gain and the first-loss enclosure.

[CapLast](CapLast.py), [LastTilts](LastTilts.py) and [LastSmall](LastSmall.py) continue the last merger and check both tilt ranges. [AlignedRange](AlignedRange.py) treats the aligned branch. [Tangent](Tangent.py) verifies [the comparison data](GapGrid.json) for distant triples. [DepthSlide](DepthSlide.py) and [FourthCost](FourthCost.py) check the decrease during the change of depth and the final comparisons at the fourth transition.

From [the tested Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a), use Lean 4.37.0 with local paths.

    lake env lean -DwarningAsError=true /path/to/Variance.lean
    lake env lean -DwarningAsError=true /path/to/Selection.lean
    lake env lean -DwarningAsError=true /path/to/Arcs.lean
    lake env lean -DwarningAsError=true /path/to/Correction.lean
    lake env lean -DwarningAsError=true /path/to/Thin.lean
    lake env lean -DwarningAsError=true /path/to/Pin.lean
    lake env lean -DwarningAsError=true /path/to/Band.lean
    lake env lean -DwarningAsError=true /path/to/Thresholds.lean
    lake env lean -DwarningAsError=true /path/to/Bonus.lean
    lake env lean -DwarningAsError=true /path/to/Switch.lean
    lake env lean -DwarningAsError=true /path/to/Tie.lean
    lake env lean -DwarningAsError=true /path/to/Sliding.lean
    lake env lean -DwarningAsError=true /path/to/Merger.lean
    lake env lean -DwarningAsError=true /path/to/Support.lean
    lake env lean -DwarningAsError=true /path/to/Concavity.lean
    lake env lean -DwarningAsError=true /path/to/Parabola.lean
    lake env lean -DwarningAsError=true /path/to/Moving.lean
    lake env lean -DwarningAsError=true /path/to/Aperture.lean
    lake env lean -DwarningAsError=true /path/to/Stability.lean
    lake env lean -DwarningAsError=true /path/to/Order.lean
    lake env lean -DwarningAsError=true /path/to/Transport.lean
    lake env lean -DwarningAsError=true /path/to/Slide.lean

The earlier files check [variance](Variance.lean), [selection estimates](Selection.lean), [arc comparisons](Arcs.lean), [correction signs](Correction.lean), [thin-body algebra](Thin.lean) and [distance estimates](Pin.lean). [Band](Band.lean) checks margins, the chord sum and strict loss from the stated hypotheses. [Thresholds](Thresholds.lean) checks the transition polynomial, the quadratic maximum and coefficient identities. [Bonus](Bonus.lean) checks the strengthened chord sum and the strict comparison from the scaled test estimates. [Switch](Switch.lean) checks the two loss implications and the cleared identity in the terminal comparison. [Tie](Tie.lean) checks algebra for the moving contacts and the series update. [Sliding](Sliding.lean) checks the stationary identities and chord comparison margins. [Merger](Merger.lean) checks the algebra of a paired mass adjustment and two crossing estimates. [Support](Support.lean) checks a finite inequality with residuals and the quadratic gain identity. [Concavity](Concavity.lean) checks a quadratic form bound, an elimination identity and a multiplier sign. [Parabola](Parabola.lean) checks algebra in the lower bound and cubic composition. [Moving](Moving.lean) checks algebra in the signed and rotated comparisons and the gain over the merger. [Aperture](Aperture.lean) checks algebra in the long-chord comparison, moving correction and low-tilt estimate. [Stability](Stability.lean) checks algebra in the quantitative tilt estimate and the interior comparison. [Order](Order.lean) checks algebraic steps for the endpoint comparison, a convex combination at the merger and a derivative jump. [Transport](Transport.lean) checks the secant comparison, the change in a disk support and the algebraic deduction of the loss. [Slide](Slide.lean) verifies the change of disk inequality and a first-order cost comparison. The geometric reduction, multiplier arguments, finite selection procedure, analytic expansions and complete theorems remain outside Lean.

Separate AI reviews examined the mathematics and priority. No journal peer review is recorded.

## Earlier sources

[First](https://github.com/DevSingh05/math/tree/b5c5e3573fabcd653da00737233089b3c06f4df0/perimeter-diagram) · [Second](https://github.com/DevSingh05/math/tree/ecf08cef2d1ee2a45c7b9d71aad816eb8a9e3671/perimeter-diagram/v2) · [Third](https://github.com/DevSingh05/math/tree/bb03f39463b0e1638a2f8c6aba50bfa2dc0bcd18/perimeter-diagram/v3) · [Fourth](https://github.com/DevSingh05/math/tree/b795c16c694f457f7f6038450fc0f4e5abb08069/perimeter-diagram/v4) · [Fifth](https://github.com/DevSingh05/math/tree/d18f2cc8643c2b7d3d4db97bb56e6a6d6cc18f54/perimeter-diagram/v5) · [Sixth](https://github.com/DevSingh05/math/tree/33ccf1bdbcd298691c1411514d43ec496345bbd8/perimeter-diagram/v6) · [Seventh](https://github.com/DevSingh05/math/tree/90a954b804c1b0a24f8c89bc05b518bd9988fd31/perimeter-diagram/v7) · [Eighth](https://github.com/DevSingh05/math/tree/2612b50f5d09519d5159e5605b35b70a4a986999/perimeter-diagram/v8) · [Ninth](https://github.com/DevSingh05/math/tree/69b086a3612f77a532c9dec4d505acd1c90ab239/perimeter-diagram/v9) · [Tenth](https://github.com/DevSingh05/math/tree/2c2397b240089fe9fd8548fbe0bd0d2f67f93a6a/perimeter-diagram/v10) · [Eleventh](https://github.com/DevSingh05/math/tree/318f19f37ba5be5a943263deeef4d92085d7da9f/perimeter-diagram/v11) · [Twelfth](https://github.com/DevSingh05/math/tree/0594caf368d310b43548d38082b5cba57918371b/perimeter-diagram/v12) · [Thirteenth](https://github.com/DevSingh05/math/tree/2cca83ec335f4c9d926bcfbff2eb48b637152bab/perimeter-diagram/v13) · [Fourteenth](https://github.com/DevSingh05/math/tree/ca2dc85c498bbc23125ca40486fbbef291410cd4/perimeter-diagram/v14) · [Fifteenth](https://github.com/DevSingh05/math/tree/f0dcbfed2ed141928bd9b323409f26a99189145c/perimeter-diagram/v15) · [Sixteenth](https://github.com/DevSingh05/math/tree/71c7f70a21ca70a332d249d955efda8d57c4d554/perimeter-diagram/v16) · [Seventeenth](https://github.com/DevSingh05/math/tree/6fdc107fbe08fe20a2979637fe6d3deca5545a60/perimeter-diagram/v17) · [Eighteenth](https://github.com/DevSingh05/math/tree/6e965a537aa847a9e7e6d1ae72803ff10f43914e/perimeter-diagram/v18) · [Nineteenth](https://github.com/DevSingh05/math/tree/d466786865e099c50e94326ac14ae546d379847c/perimeter-diagram/v19) · [Twentieth](https://github.com/DevSingh05/math/tree/75b3999a7a57a6cd703e1420719fdadea0186d85/perimeter-diagram/v20) · [Twenty-first](https://github.com/DevSingh05/math/tree/eb64e164a18cb4e1411867bb6928ca40ded3a504/perimeter-diagram/v21)

[File checksums](SHA256SUMS) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
