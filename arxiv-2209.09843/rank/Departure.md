# The first departure from a progression

Assume [Integral.md](Integral.md), so $u=c+ka$ with $c,k$ integers. Since $u$ is a distinct weight in $(0,1)$, $k\ne0,1$. We write
$$
 A=F+aP+uR,\quad B=J+bQ+\beta S+\eta W,
 \quad D=S+\gamma W,\qquad b=1-a,\ \beta=B_{2f}.
$$
Here $D$ records the quadratic coordinate of $B$ in the basis $1,a,a^2$, and $\gamma$ is that of $\eta$. Both dice have coefficients in $\mathbb Z[a]$ by formal division from $A$, so $\gamma$ is an integer.

**Proposed necessary condition.** Either $\gamma=2$, or $u=b$ and $\gamma\in\{-2,-1,3\}$. In every case $\eta$ starts strictly after $2f$.

## 1. A first change

Take all five ratios
$$
 P/F,\quad R/F,\quad Q/J,\quad S/J,\quad W/J
$$
and let $n$ be their first nonzero coefficient at a position off the progression of multiples of $f$. More precisely take the least such index over all five series. We must have $f<n<11f$. Indeed as long as the ratios involve only multiples of $f$, every occupied residue class starts with a unit on its own die. Any pair of nonmultiples adding to a multiple of $f$ then shifts down to a pair of units. The eleven-row argument in [Smooth.md, §§2–3](../quintic/Smooth.md) applies through the earlier multiples and gives a contradiction if no change occurs below $11f$.

Let $m=\lfloor n/f\rfloor$. Thus for each $1\le j\le m$, total $jf$ is filled using only multiples, with no unit pair. There is at most one unit on the two dice together at positions in the residue class of $n$ strictly below $n$. In fact if there were two, say at $r<s$ with $s-r=jf$, the earlier one would transfer the positive contributions at $jf$ to the total $s$. To see this, call the earlier unit's die $A$ for the moment. There exists $0\le i<j$ with $A_{if}B_{(j-i)f}>0$ since $A_{jf}<1$. The indicator ratios put a copy of $A_{if}$ at $r+if<s$. Indeed their coefficients at the multiples through $mf$ are just the corresponding indicator digits since the units vanish at all those positive multiples. This gives a second pair at $s$ even if the later unit is on the opposite die. Two units at the same positive position are already impossible.

If there is an earlier unit on $A$ at $r=n-jf$, then
$$
 A_n+B_n=A_{jf}.
$$
To see this, the earlier labels in this residue on $A$ are the indicated copies, and the other die has none. Thus at total $n$ the earlier pairs carry at least the contribution $1-A_{jf}>0$ from the shifted row, which forbids a unit at $n$ and gives $A_n+B_n\le A_{jf}$.

Divide $C$ by $FJ$ as an integral power series. Its normalized coefficient at $n$ is exactly the sum of the changes in the two normalized light parts, since all their earlier off-progression coefficients vanish. In the case of an earlier $A$ unit this is $A_n+B_n-A_{jf}$, since there is no unit at $n$. The difference belongs to $(-1,0]$, so it is zero. The same argument holds with the roles reversed. When there is no earlier unit, a unit at $n$ would give no change at all. Otherwise $A_n+B_n$ is an integer by the same division, necessarily one since a change occurs and the total is at most one.

## 2. Doubling the change

Let $\delta$ be the change at $n$ in $P/F+kR/F$. If this is zero, the first die makes no change, since the slopes $0,1,k$ for absence, $a,u$ are distinct. The row comparison then forces no change on the second die either. Thus $\delta$ is a nonzero integer.

Put
$$
 Z=\frac{P+kR}{F+cR},\qquad H_0=\text{constant coordinate of }B\text{ in the basis }1,a,a^2 .
$$
By rationalizing $1/(1+aZ)$,
$$
 \frac{D}{J}=\frac{H_0}{J}\frac{Z^2}{1+T Z+L Z^2}
$$
where $T,L$ are the coefficients of the minimal polynomial as in [Integral.md](Integral.md). Now $Z$ starts at $f$ with coefficient one and its first term off the progression is $\delta$ at $n$; any change in the denominator of $(P/F+kR/F)/(1+cR/F)$ acts only later. Also $H_0/J$ is a rational linear combination of one and the three second-die indicator ratios. Hence the first off-progression coefficient of $D/J$ is $2\delta$ at $n+f$.

In $D=J(D/J)$ the remaining contribution there is zero if there is no earlier unit on $B$, and $D_{(j+1)f}$ if the earlier unit is on $B$ at $n-jf$. Indeed the positive grid coefficients of $D/J$ through $(m+1)f$ equal those of $D$, since this ratio starts at $2f$ and $J$ vanishes at the first $m$ multiples. Thus two elements of $\{0,1,\gamma\}$ differ by $2\delta$, excluding $\gamma=0,1$.

Now $\beta,\eta$ both lie outside the span of $1,a$. Since their quadratic coordinates differ, they cannot be interchanged by adding a weight from $A$. Thus a change with no earlier unit must be the pair $a,b$ with $\delta=1$. A change splitting a weight on $A$ can only be $a=u+b$ or the transfer $u=b$ to the other side. These give $k=2$ or $k=-1$ respectively, and again $\delta=1$. In all these cases there is no earlier unit on $B$, so $\gamma=2$.

If the earlier unit belongs to $B$, the only change is the transfer of $b$ to $u=b$ on $A$. Here $\delta=-1$ and we require two elements of $\{0,1,\gamma\}$ differing by two. This gives $\gamma\in\{-2,-1,2,3\}$. Finally, $D$ starts at $2f$ with coefficient one and $\gamma\ne0,1$, so the position $q$ of the first $\eta$ is strictly greater than $2f$.
