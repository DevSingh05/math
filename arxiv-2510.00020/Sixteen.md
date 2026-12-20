# Exponent 16 by ramification and a quartic pencil

**Theorem.** For every rational $a\notin\{0,1,-1\}$, the polynomial $K=x^{16}+(1-x)^{16}+a^{16}$ is irreducible over $\mathbb Q$.

The key step for this case of [Question 1.2](https://arxiv.org/pdf/2510.00020) is that some root has local degree at least twelve. This lets us apply only the degree-two and degree-four geometry from the [exponent 12 proof](Twelve.md). The [exact checker](sixteen.py) uses Python 3 and SymPy.

## A root of large local degree

Use the valuation with $v(2)=1$. If $v(a)\ne0$, the constant term has valuation $c=\min(0,16v(a))$, the leading term has valuation one and every intermediate coefficient is even. The Newton polygon has a single edge of slope $(1-c)/16$ in lowest terms, so the polynomial is irreducible over $\mathbb Q_2$.

Now let $v(a)=0$. Put $m=a^4$ and $t=x(1-x)-1$. Then $K=f(t)$, where
$$
 f(t)=8t^2\left((t^3/2)^2-6t^5-7t^4+14t^3+30t^2+20t+5\right)+m^4-1.
$$
The constant term has valuation at least six since every odd residue has sixteenth power one modulo 64. The final Newton edge goes from $(2,3)$ to $(8,1)$, giving six roots with $v(t)=1/3$.

Fix one and take either $x$ above it. In $\mathbb Q_2(x)$ put $y=t^3/2$. Dividing by $8t^2$ gives $v(y^2+5)\ge4/3$. Indeed the constant contribution has valuation at least $6-3-2/3$, and each of the five terms of degrees one through five inside the parentheses has valuation at least $4/3$. Thus $y$ reduces to one and
$$
 (y-1)^2=(y^2+5)-2(y-1)-6
$$
has valuation exactly one. The ramification index is divisible by both three and two. Meanwhile $x$ satisfies $x^2-x+1+t=0$ and its reduction generates $\mathbb F_4$ over $\mathbb F_2$. The residue degree is even. Hence the local degree, and therefore the degree of the rational irreducible factor containing $x$, is at least twelve.

If $K$ factors, this large factor is unique and fixed by reflection $x\mapsto1-x$. Its complement is therefore reflection invariant of degree two or four, since $K$ has no real roots. The roots are simple by Theorem 1.3(a) of the source paper.

## Eliminating the small complement

Use the map $[X:Y:Z]=[x^4:(1-x)^4:m]$ to $C:X^4+Y^4+Z^4=0$. Equal images of distinct roots would require $x=(1-\eta)/(\xi-\eta)$ for distinct nonidentity fourth roots of unity. In these six cases $x^{16}+(1-x)^{16}$ is either 257 or $1/128$, impossible. Thus the map preserves degrees and the complement gives an invariant rational divisor of the same degree on $C$.

A degree-two complement would give a quadratic point. By [Ishitsuka, Ito and Ohshita, Theorem 1.4](https://arxiv.org/pdf/2107.05902), $X/Z,Y/Z$ are signed primitive cube roots of unity in $\mathbb Q(\omega)$, one of each conjugate type. The negatives are not squares since $i\notin\mathbb Q(\omega)$. The fourth roots of $\omega$ in that field are $\pm\omega$, and likewise for its conjugate. Their sum $1/a$ is rational only for equal signs, giving $a=\pm1$.

For degree four, the invariant rational divisor classes are $H$ and $D_0+D_3$ as in [Twelve.md](Twelve.md), by Theorem 1.1(1) of the same reference. The four roots come in two pairs corresponding to distinct $t,t'$. Put $r=X+Y=2t^2-1$ and $XY=(1+t)^4$ in this normalization.

* In the line class $H$, the two points in each reflected pair have distinct $X,Y$ by injectivity. Their line is $X+Y=(r/m)Z$. Thus $t'=-t$ and $t\ne0$. But
$$
 f(t)-f(-t)=32t^3(10-3t^2)(t^2+1).
$$
At $t^2=10/3$ or $-1$, the value of $f(t)$ is respectively $m^4+78719/81$ or $m^4+257$, impossible.

* In the pencil $|D_0+D_3|$, the two values of
$$
 N/Q=\frac{r^2+m^2-2(1+t)^4}{r^2-m^2}
$$
must coincide. This is the ratio of sections $S/(L_0L_3)$ from the exponent 12 proof. Define
$$
 \begin{aligned}
 L&=m^2-1,\\
 M&=(81m^2-1)(m^2-14m+1)(m^2+14m+1),\\
 P&=m^8+1364m^4-1,\\
 W&=m^{16}-15704770004m^{12}-199764994m^8-15004m^4+1.
 \end{aligned}
$$
Exact elimination gives $\operatorname{Res}_t(f,Q)=16(LM)^2$ and
$$
 \begin{aligned}
 \operatorname{disc}_h\operatorname{Res}_t(f,N-hQ)
   ={}&2^{191}m^{48}L^{15}M^{14}(m^2+1)(m^4+257)^2\\
      &\cdot(8m^4+577)^2(2048m^4+577)^2PW .
 \end{aligned}
$$
All monic integer factors with constant term $\pm1$ can have only $\pm1$ as rational roots. The additional candidates $m=\pm1/9$ are impossible for a rational fourth power by the valuation at three. All other displayed factors are nonzero by positivity or $m\ne0$. Hence the eight ratios are defined and distinct.

Both possible complements have been excluded. The proof is written mathematics with exact polynomial checks and awaits independent review.
