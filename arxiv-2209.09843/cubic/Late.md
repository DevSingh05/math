# Excluding the remaining plastic-number tables

Continue with the notation of [Early.md](Early.md). The first new positions satisfy $p=2f<q$ after interchanging the dice. By [Shares.md](Shares.md) we have
$$
 \{a,b\}=\{t^2,t^3\},\quad t^3+t^2=1,\quad 0<t<1,\quad w=ab=t^5.
$$
At $2f$ there is one $u$, one $w$ and possibly single lighter terms. The second side's share is zero, since it could only be copies of $b$, of positive trace, but both nonzero shares would have nonpositive traces since $\lambda=2$. Therefore
$$
 i_{2f}=E\in\{0,1\},\quad j_{2f}=0,\qquad
 u=1-w-Ea=t-Ea .
$$
Here $E<2$ since $2t^3>t$. The indicator notation is
$$
 D=FJ,\quad i=PJ,\quad j=FQ,\quad r=RJ,\quad y=FS,\quad
 k=PQ,\quad \ell=RQ,\quad g=PS,\quad z=RS .
$$
Thus a nonunit row is a tuple of nonnegative integers $(i,j,r,y,k,\ell,g,z)$ with
$$
 ia+jb+ru+yv+kw+\ell ub+g av+zuv=1. \tag{1}
$$

We use the following shift identity from [TP, §4](https://hexagonmath.org/pdf/2612.03877v1), with any positive shifts $h,d$:
$$
 UV=x^d UJ+x^h F V-x^{h+d}D+(U-x^h F)(V-x^d J). \tag{2}
$$

## Generating a finite superset of tables

Write $\theta$ for the nonzero coefficient of $a^2$ in $v$. Below $3f$ the quadratic coordinate of (1) says $r+\theta y=k$. Compare the coefficients of $P,Q,R,S$ with $x^fF,x^fJ,x^{2f}F,0$ in their first blocks of length $f$ (starting at $f,f,2f,2f$, respectively). If there is a first discrepancy at relative index $d$, the changes in $P,Q$ are equal to some $\delta\in\{0,1\}$ since $i=j$ below $2f$ and $F_d=J_d=1$ would give two unit pairs. If $\delta=1$ then $D_d=0$, since $i_{f+d}=j_{f+d}=D_d+1$. At $2f+d$ one has
$$
 k=D_d+2\delta,\quad r=D_d+R_{2f+d}-F_d,\quad y=S_{2f+d}.
$$
If $y=0$, the equation $r=k$ forces no changes at all. This proves that the first discrepancy occurs at $d=q-2f$ if $q<3f$, and there is none if $q\ge3f$. We detail the three possibilities, adapted from TP cases III–V.

* **III, $2f<q<3f$.** At $q$ we have $y=1$, $k=D_d+2\delta$ and
$$
  (\delta,D_d,r)\in\{(1,0,0),(1,0,1),(0,1,0),(0,0,1),(0,1,2)\}.
$$
Indeed $r\ne k$ since $\theta\ne0$. Thus $v=1-ru-kw-ia-jb$ for some nonnegative $i,j$. The row at $3f$ has $\ell=1$, $g=z=0$. At $q+f$ it has $g=1$, $z=0$, $\ell=r_q+\delta$, since $RQ=x^f RJ+R(Q-x^f J)$ and the error contributes $\delta$ at $3f+d$.
* **IV and V, $q\ge3f$.** We have $E=0$ since $P_{2f}=0$ and $D_f=0$, and $Q_{2f}=0$ by $j_{2f}=0$. At $3f$ the shifted copies give $k=0$, $\ell=1$, $g=z=0$. Here $r=0$ since $u=t=1-w$ and $u+ub=1+b^3>1$. The row at $4f$ has $k_{4f}=i_{3f}+j_{3f}$, $\ell_{4f}=0$, $g_{4f}=y_{3f}$ and $z_{4f}=0$. To check, apply (2) to $P,Q$ and to $R,Q$, noting that $P-x^fF,Q-x^fJ$ start after $2f$, $R-x^{2f}F$ starts at or after $3f$, and $D_{2f}=0$. The term $PS$ gives $y_{3f}$ directly.
* **IV, $q=3f$.** Obtain $v=1-ub-i_{3f}a-j_{3f}b$, since $y_{3f}=1$.
* **V, $q>3f$.** Require $i_{3f}a+j_{3f}b=1-ub$. At $q$, the first $v$ occurs once and no $av$ or $uv$ is possible, so $v$ is one minus a nonnegative integer combination of $a,b,u,w,ub$.

The [verifier](late.py) enumerates every indicated combination with positive remainder for $v$, requires $1,a,v$ to be linearly independent, and tests the indicated rows at $3f$ and $q+f$ in III, or $3f,4f$ in IV–V. This gives 18 distinct tuples $(a,b,u,v,E,\text{case})$, ten of type III, none of type IV and eight of type V. Requiring that each one of the eight cells in (1) occur somewhere, since all classes are nonempty, leaves ten in III and three in V.

No multiplicity cutoff is made. In the basis $1,t,t^2$ all these numbers have integer coordinates. The sign of a nonzero entry is obtained by rational interval bisection starting with $3/4<t<4/5$. An arbitrary nonnegative integer coefficient of a positive term is enumerated until its contribution exceeds the remaining budget. To accelerate testing (1) the verifier solves for three independent remaining coordinates by Cramer's rule. Every returned row is checked by substitution.

## Eliminating the tables

A first difference in $P,Q$ alone from their shifted copies at $f+e$, $0<e<f$, would require both new digits to be extra, $D_e=0$ and $k_{2f+e}=2$ as before. The row at $2f+e$ has $\ell=g=z=0$. The row at $3f+e$ has $\ell=r_{2f+e}+1$ by $RQ=x^f RJ+R(Q-x^fJ)$, and $z=0$ since the first $uv$ is later than $4f$. Checking the 13 tables, no table supplies both rows. Therefore $P,Q$ agree with $x^fF,x^fJ$ below $2f$. This implies $E=0$. Also $k_{3f}=0$ by (2), since $P_{2f}=Q_{2f}=D_f=0$.

The only remaining triples of weights have
$$
 a=t^3,\quad b=t^2,\quad u=t,\quad v\in\{t,t^4,t^6\},
$$
in either case III or V. At $3f$ the only row with $k=0,\ell=1,g=z=0$ is $j=\ell=1$ and all other counts zero.

In case V, below $q$ the only nonunit rows are the following pairs (all other counts zero):
$$
 (i,j)=(1,1),\qquad(j,\ell)=(1,1),\qquad(r,k)=(1,1).
$$
In particular $i=j$ below $3f$ and $k\le1$ below $q$. The agreement of $P,Q$ with the shifted copies extends below $3f$. In fact, at a first discrepancy $2f+e$, $0<e<f$, both changes would again agree and have to be positive, giving $k_{3f+e}\ge2$. 

More precisely, the possible rows with $k\ge2$ in these three tables all require either $g>0$ or $z>0$, as checked by direct enumeration. Both products start strictly after $4f$ in case V, so $k_{3f+e}\ge2$ is impossible even if $3f+e\ge q$. This proves the extended agreement. At $3f$ we now have $Q_{3f}=1$, since $j_{3f}=1$ and $D_{2f}=0$.

If $q>4f$, then $k_{4f}=1$ and $r_{4f}=1$ by the rows above. At $5f$ this gives $\ell_{5f}=2$ via $R(Q-x^f J)$, as the error starts at $3f$ with coefficient $Q_{3f}-J_{2f}=1$. But $g_{5f}=z_{5f}=0$, and no table allows $\ell=2$ in this situation.

It remains to consider $q<4f$ or $q=4f$. In every table an occurrence of $y=1,g=z=0$ at $q$ requires $k_q=1$, $r_q=0$. In case III we have $k_q=D_{q-2f}=1$ and $\ell_q=0$. Also $i_{q-f}=D_{q-2f}=1$, so $D_{q-f}=0$. In case V with $3f<q<4f$, the extended agreement again gives $k_q=D_{q-2f}=i_{q-f}=1$, thus $D_{q-f}=0$. Also $\ell_q=D_{q-3f}=0$ since $D_{q-3f}=1$ would give $i_{q-2f}=1$ alongside $D_{q-2f}$. At $q=4f$ we already have $\ell_q=0$ and $D_{q-f}=D_{3f}=0$.

In either case (2) now requires
$$
 k_{q+f}=i_q+j_q,\qquad g_{q+f}=1,\qquad z_{q+f}=0.
$$
Indeed the error product for $P,Q$ starts above $4f$ in III and at or after $6f$ in V. The row at $q$ has $y=k=1$ and $\ell=g=z=0$. The following two columns are disjoint in each table.

| $v$ | $i_q+j_q$ | possible $k$ for $g=1,z=0$ |
|---|---:|---|
| $t$ | 0 | 1 |
| $t^4$ | 1 | 0 |
| $t^6$ | 1 | 2, 3 |

This contradiction eliminates every case.
