# Contact transitions and a tie between two optimal triangles

Dev Pratap Singh · Supplement to the [third edition](Inner-Area.pdf) · 28 December 2026

The notation and results of Sections 9 and 11–13 are used below. Every radius is for a planar body of diameter one. Write $\tau(R)$ for the greatest Cheeger depth, the reciprocal of the minimum Cheeger constant.

## The isosceles-to-scalene switch

Corollary 13.2 proves a unique switch $R_s$ between 0.5676 and 0.5677. [Switch.py](Switch.py) sharpens this to

$$0.56767042347278<R_s<0.56767042347280.$$

Use the notation of Corollary 13.2, put $s=1-t$ and let $W$ be the area of the full symmetric disk intersection minus $\pi t^2$. Its half-gaps are $a,(\pi-a)/2,(\pi-a)/2$. Thus $W$ is obtained by summing the three primitives in Section 7. At the switch $G(0)=0$ makes this intersection feasible with diameter $2q$, so $W(R_s,s_*)=0$ for $s_*=1-\tau(R_s)$.

The script uses two rational pairs. At the lower test radius $R_l$ above take $s_l=0.76695423150224$, and at the upper radius $R_u$ take $s_u=0.76695423150241$. The signs of $(G(0),W)$ are $(+,-)$ and $(-,+)$, respectively. The computation uses the same rational enclosure rules as [bracket.py](bracket.py).

Throughout the crossing rectangle in Corollary 13.2, $G(0)$ increases with $s$. Indeed the two radicals give $X_s>1.26$ and $Y_s>1.30$, so the derivative exceeds $2(0.44)(1.26)+2(0.445)(1.30)-8(0.28)>0$. The function $F$ has the sign of $G(0)$ and satisfies $F_R<-2$, $F_s<0.31$ as in the proof.

If $R_s\le R_l$, these signs imply $s_l>s_*$ and $s_l-s_*>6(R_l-R_s)$. The three symmetric centers move at speed less than six, so the lower test intersection contains the switch intersection, whereas the target area decreases strictly. This contradicts $W<0$. If $R_s\ge R_u$ the same argument gives $s_*-s_u>6(R_s-R_u)$. The switch intersection then contains the upper test intersection while its target is strictly smaller, contradicting $W>0$ there.

## The bound of two is sharp

For some $0.5682<R<0.5683$, two nonisometric contact triangles minimize the Cheeger constant. One is scalene with one unit side, and the other has two unit sides. Each is realized even among bodies of constant width one.

To prove this, set $I=[0.5682,0.5683]$. The optimal depth is continuous on $I$. Indeed every optimizing triple has a unit chord there, so the proof of the six-Lipschitz estimate in Corollary 13.2 applies unchanged, with $p>0.268$ throughout. Section 13 gives $0.23262<\tau<0.236$ on this interval. The test at the larger radius 0.5684 gives the strict lower estimate by monotonicity.

In this strip we have

$$G(0)<0,\qquad G_h(H)<-0.002,$$

where the derivative varies the angle alone, holding $R,t$ fixed. [TransitionsExact.py](TransitionsExact.py) checks the first inequality using the zero-angle test of [Zones.py](Zones.py) with six terminal rectangles. For the second it evaluates the derivative of the compact formula for $G$ in Section 12 by interval differentiation. The radius interval is divided into ten equal closed subintervals of length $10^{-5}$. The depth interval $[0.23109,0.23609]$ is divided into fifty equal closed subintervals of length $10^{-4}$. The derivative of $\sin(h/2)$ is set to $\cos(H/2)/2$ at the endpoint. All 500 upper bounds are less than $-0.002$.

The radii admitting a two-unit optimum form a closed subset of $I$. To see this, center the circumcircles at zero and take limits of the realizing bodies and their marked triples by compactness. The limiting body retains diameter and circumradius, and the marked contacts persist since the angular gaps stay bounded away from zero. Its Cheeger constant is optimal by continuity as in Theorem 9.1.

The radii admitting a one-unit optimum likewise form a closed set. Indeed, by Theorem 12.1 every such triangle is represented by $0<h<H$ with $G(h)=0$ and $G_h(h)>0$. Along a convergent sequence a limiting angle cannot be zero, since $G(0)<0$. It cannot equal $H$ either, by the negative derivative just proved. Thus the limiting optimizer still has precisely one unit chord.

These two closed sets cover $I$ by Corollary 11.3, and by Theorem 13.1 the two endpoints belong to different sets, each exclusively. Connectedness implies a common interior radius. The realization part of Theorem 9.1 supplies the constant-width examples. The argument proves existence of a tie and leaves uniqueness of its radius open.

## Reproduction

Run the following commands in this folder with Python 3.10 or newer and assertions enabled.

    python3 -B Switch.py
    python3 -B TransitionsExact.py

Only the standard library and the companion files bracket.py and Zones.py are required.
