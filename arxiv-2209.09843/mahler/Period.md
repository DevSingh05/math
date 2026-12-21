# Forcing whole fibers without an occurrence bound

This note replaces the period argument of [Dilations.md](Dilations.md). Keep the notation of its first two sections, but **allow any number of occurrences of the same large degree**. We prove that for each occurrence of degree $d\ge5$, each fiber of $k$ lifts of a base root is wholly selected by $A$ or wholly omitted. The proof does not require large-degree occurrences to have distinct dilations. We allow any number of smaller bases as well. Their lifted roots lie in solvable extensions and so are fixed by the perfect subgroup in this step.

Let $G$ be the Galois group of the splitting field with the requisite roots of unity, $P$ its stationary derived subgroup, and $P_0$ the kernel in $P$ of the action on the base roots. As in Dilations §2, $P$ acts on the large bases through independent diagonal blocks of alternating groups, with the actions in each block aligned on columns $1,\ldots,d$. The full group $G$ also acts by aligned permutations within a block. It is important here that $P$ fixes the roots of unity and all the small-base lifts. On an occurrence $\nu$, choose $\beta_{\nu,j}^{k_\nu}=\alpha_{\nu,j}$ above each base root and define the characters
$$
 \tau_{\nu,j}:P_0\longrightarrow\mu_{k_\nu},\qquad
 t\beta_{\nu,j}=\tau_{\nu,j}(t)\beta_{\nu,j}.
$$
Conjugation by $P$ permutes the characters according to the column actions.

## 1. An elementary bound for the base measures

We use $\chi=\operatorname{arsinh}(1/4)$ as in [Mahler.md](Mahler.md). For $T=1+X^u+X^v$, $\gcd(u,v)=1$ and $v\ge6$,
$$
 \log M(T)<3\chi/2. \tag{1}
$$
Indeed, over the unit circle $Y=|T|^2$ has moments for $0\le j\le5$ equal to
$$
 \mathbb E Y^j=\sum_{a+b+c=j}\binom{j}{a,b,c}^2
 \quad\text{giving}\quad 1,3,15,93,639,4653.
$$
Terms from distinct triples are orthogonal since $u(a-a')+v(b-b')=0$ with $|a-a'|\le5<v$ forces equality. Let $Q$ have degree at most five and match both the values and first derivatives of $\log x$ at $1,4,8$. The Hermite interpolation error has the sign of the sixth derivative of the logarithm, so $\log x\le Q(x)$ for $x>0$. Then
$$
 2\log M(T)\le \mathbb E Q(Y)
 =\frac{86999}{74088}\log 2-\frac{1231}{14112}
 <\frac{95}{128}\le3\chi.
$$
Use $\log2<7/10$ and $\operatorname{arsinh} t\ge t-t^3/6$ for $t\ge0$. [period.py](period.py) checks the rational operations. For all large bases, including $v=5$, we also have $\log M(F)<2\chi$ by the weaker estimate in Dilations §1. The possible cyclotomic divisor has measure one.

## 2. Descending coherent radicals

In one aligned block consider $\gamma_j=\alpha_{\nu,j}$, or $\gamma_j=\alpha_{\nu,j}/\alpha_{\nu',j}$ for two distinct occurrences with the **same dilation**. In the latter case the ratios are pairwise distinct. Indeed one equality would give all equal by double transitivity. Their common value would be rational by alignment under $G$ and a root of unity by multiplying over columns, hence $\pm1$. But replacing the roots of a rational factor by their negatives preserves its first reversal index. Thus the two degree-$d$ base factors would have equal first reversal indices. After the common dilation they would still have equal first reversal indices, impossible since they divide the binary $C$. For this last fact, reversing the product of any two disjoint rational divisors also preserves binarity, so such divisors cannot have identical first reversal indices. This argument also rules out repeated identical occurrences at the same dilation. Base factors at different dilations need not be distinct.

Suppose for a prime $p$ we can choose $\xi_j$ in our field with $\xi_j^p=\gamma_j$ so that $P$ permutes these roots with no phases. Normality of $P$ then gives, for each $g\in G$,
$$
 g\xi_j=\rho_g\xi_{g j},\qquad \rho_g\in\mu_p
$$
with $\rho_g$ independent of $j$. Indeed compare $gh\xi_j$ with $(ghg^{-1})g\xi_j$ for $h\in P$. At least one elementary symmetric coefficient $c_i$ of the $\xi_j$ with $p\nmid i$ is nonzero. Otherwise the monic root polynomial, whose constant term is a unit, is a polynomial in $X^p$, contradicting distinctness of the $\gamma_j$. Choose $a i\equiv1\pmod p$ and put $z=c_i^a$. Then $g z=\rho_g z$, $z^p\in\mathbb Q$, and $\xi_j/z$ lies in $K=\mathbb Q(\alpha_{\nu,j})$ since it is fixed by the point stabilizer in $G$.

For every prime $q$ there is an unramified place of $K$ above $q$. Indeed the base polynomial $F_\nu$ has at most one double root and all others simple modulo $q$. A simple root lifts by Hensel in an unramified extension of $\mathbb Q_q$ containing its residue. The element $\gamma_j$ is a unit in $K$ since the actions are aligned. At this unramified place the equation $(\xi_j/z)^p=\gamma_j/z^p$ gives $p\mid v_q(z^p)$. It follows that $z$ is rational times a root of unity $\zeta$ with $\zeta^p=\pm1$. Hence $\eta_j=\xi_j/\zeta$ are conjugate algebraic units in the respective degree-$d$ fields, with $\eta_j^p=\pm\gamma_j$ for a common sign.

The monic polynomial of the $\eta_j$ is rational integral and nonreciprocal. In fact an inverse pair among them would give one among the $\gamma_j$, and double transitivity would then make all distinct-index products one, contrary to distinctness for $d\ge3$. A self-inverse root is likewise impossible. The signed-root bound in Mahler §1 applied to its first reversal change thus gives
$$
 \chi\le\sum_j\log^+|\eta_j|
 \le
 \begin{cases}
  \log M(F_\nu)/p & \text{for a single base},\\
  (\log M(F_\nu)+\log M(F_{\nu'}))/p & \text{for a ratio}.
 \end{cases}
$$
Here the inverse roots of the second base give the same measure as the roots since their product is a unit. The first case is impossible. For a ratio with $d\ge7$ and $p\ge3$ the second case is also impossible by (1). The remaining case of a ratio with $p=2$, $d\ge7$ will be handled in §4.

## 3. Full character orders on individual occurrences

For $i\ne j$ the character $\tau_{\nu,i}/\tau_{\nu,j}$ has exact order $k=k_\nu$. Otherwise there is a prime $p\mid k$ for which $\tau_{\nu,i}^{k/p}=\tau_{\nu,j}^{k/p}$. By double transitivity this equality holds for all pairs. Thus $P_0$ acts on the fibers of $p$-th roots of this occurrence by a translation constant across the columns.

In fact every element of $P$ fixing this block's base indices acts on these $p$-th roots by a constant translation. Commute it with an element of $P$ lifting a three-cycle on this block alone. The commutator lies in $P_0$ and its translations on these $p$-th roots are the differences of the original translations under the three-cycle. They vanish at a fixed index and hence everywhere. Vary the three-cycle.

We recall how to choose $p$-th roots on which $P$ acts without phases. When $p\ne3$, the pointwise stabilizer of two indices acts on a chosen ratio of their $p$-th roots by a character to $\mu_p$. The character factors through $A_{d-2}$ by the constant translation just proved. Since this group is generated by three-cycles the character is trivial. Transport the ratio to obtain equivariant ratios $r_{ij}$ for all ordered pairs. By triple transitivity $r_{ij}r_{jl}/r_{il}$ is a common element of $\mu_p$ for all distinct triples. Divide all ratios by this value to obtain the identities $r_{ij}r_{jl}=r_{il}$ and consequently $r_{ij}r_{ji}=1$. Choosing one root and using these ratios gives a common multiplier under each element of $P$, trivial by perfection.

For $p=3$, use the [inertia transposition away from three](../Triple.md). On this one occurrence, its lift fixes all cube roots of unity, fixes fibers at the fixed indices pointwise, and exchanges the two other fibers by matching residues. The same holds for conjugates giving every transposition. Label along a spanning tree so that pure permutations on the chosen roots are realized by elements of $G$ fixing the cube roots of unity. Compare an element of $P$ to one such element with the same base action here. Their quotient fixes all base indices of this block by alignment. Commute the quotient with a lift in $P$ of a three-cycle supported on this block alone. The commutator belongs to $P_0$ by normality and the indicated base actions. Its translation on the cube roots is a difference supported on three positions, hence constant and therefore zero. It follows that the quotient acts by a constant translation, so every element of $P$ acts by a permutation and a constant translation. These constants are trivial by perfection as before.

This contradicts §2 for a single base. Thus the ratio character has order $k$, and each individual $\tau_{\nu,j}$ also has order $k$ by transitivity.

## 4. No aligned square ratio

Suppose $d\ge7$ and $\alpha_{\nu,j}/\alpha_{\nu',j}=\pm\eta_j^2$ with $\eta_j$ as in §2. Work in the common base splitting field of the two occurrences. This field is unramified at two since the primitive trinomials are separable there. Fix a Frobenius lift $\phi$ at a place over two and define for every local unit $u$
$$
 \delta(u)=\frac{\phi(u)/u^2-1}{2}\pmod2.
$$
This is additive under multiplication of units and $\delta(-1)=1$. Thus the two signatures $\delta(\alpha_{\nu,j})$ and $\delta(\alpha_{\nu',j})$ agree for every column, or differ by one for every column.

For a trinomial root $\alpha$, divide the trinomial by the term whose exponent has the exceptional parity. This gives $1+\alpha^r+\alpha^s=0$ with odd signed $r,s$. Put $w=\alpha^r\bmod 2$ and $Z=w(1+w)$. Applying $\phi$ to the equation and reducing modulo four gives
$$
 \delta(\alpha)=1+w+w^2=1+Z.
$$
Indeed $\phi(\alpha^r)\equiv\alpha^{2r}(1+2\delta(\alpha))$ modulo four and similarly for $s$. The sum $1+\alpha^{2r}+\alpha^{2s}$ equals $2(1+\alpha^r+\alpha^{2r})$.

Define $D_j(Z)=w^j+(1+w)^j$ in characteristic two. This is a polynomial in $Z$ by $D_0=0,D_1=1,D_j=D_{j-1}+Z D_{j-2}$. For $j>0$ it has constant term one, degree at most $(j-1)/2$, and is identically one exactly when $j$ is a power of two, by the binary expansion of $j$ in $(1+w)^j$. Also $D_{2j}=D_j^2$.

Let $R(Z)$ denote the monic polynomial whose roots are the $Z$ values for the degree-$d$ base, counting multiplicities. Replacing a base by its reversal does not change the signature, since $\delta(\alpha^{-1})=\delta(\alpha)$. Put $e=0$ or $1$ according as the cyclotomic factor $1+X+X^2$ is absent or removed, so $v=d+2e$. The formulas are
$$
 (1+Z)^ {2e} R(Z)=
 \begin{cases}
 Z^u+Z^v+D_{u+v}(Z), &v\text{ odd, orient }u\text{ odd},\\
 1+Z^v+Z^u D_{v-2u}(Z), &v\text{ even, orient }u<v/2.
 \end{cases} \tag{2}
$$
In the first case $w=\alpha^u$ solves $w^v+(1+w)^u=0$. In the second $w=\alpha^{-u}$ solves $1+w^{v-u}(1+w)^u=0$. In either case distinct roots of the full trinomial give distinct $w$ since the two relevant signed exponents are coprime. Thus these degree-$v$ polynomials have all the indicated $w$ as roots. Multiplying each by its transform under $w\mapsto 1+w$ gives the displayed polynomial in $Z$, since $(w-w_i)(1+w-w_i)=Z-w_i(1+w_i)$. The two discarded cube roots, if present, both give $Z=1$.

### The same signatures

Suppose $R=R'$ for the two bases. At odd $v$, the odd terms of the numerator in (2) are precisely $Z^u+Z^v$. If the values of $e$ agree this determines $u$. If they differ, multiplying the odd terms for the unshifted degree by $1+Z^2$ shows the only possibility is $u=u'=d-2$ in the two orientations. The even terms then require $D_d=(1+Z)D_{d-1}$ after taking square roots. By the recurrence this gives $D_{d-1}=D_{d-2}$, impossible since $D_{d-3}\ne0$.

For even $v$, $u$ is odd. The even terms of the numerator are exactly $1+Z^v$, and the least odd exponent is $u$. The even part distinguishes the two choices of $e$ since $(1+Z^2)(1+Z^d)\ne1+Z^{d+2}$. Thus $e,u$ again agree. In either parity the original trinomials coincide up to reversal, impossible at the same dilation.

### Signatures differing by one

Here $d$ is even, since the product over the columns of the equations $\alpha_{\nu,j}/\alpha_{\nu',j}=-\eta_j^2$ is one and the $\eta_j$ have product $\pm1$. Put $m=v/2$ and write
$$
 R(Z)=A(Z)^2+Z B(Z)^2,\quad
 A(Z)=\frac{1+Z^m}{(1+Z)^e},\quad
 B(Z)=\frac{Z^{(u-1)/2}D_{m-u}(Z)}{(1+Z)^e}.
$$
Both $A,B$ are polynomials by separation of even and odd terms. We have $B\ne0$ and $\deg B\le(m-2)/2-e$. The relation $R(Z)=R'(Z+1)$ would give
$$
 B(Z)=A(Z)+A'(Z+1),
$$
where primes denote the second base. Use the fact that $Z^h+(1+Z)^h+1$ vanishes identically for a power of two and otherwise has degree $h-2^{v_2(h)}\ge 2h/3$ by the binary expansion.

* If $e=e'=0$, the right side is $Z^m+(1+Z)^m$. Its degree is too large unless $m$ is a power of two. Then $B=1$ would require $u=1$ and $m-1$ also a power of two, impossible for $m\ge4$.
* If $e=e'=1$, the right side is $(1+Z^{m+1}+(1+Z)^{m+1})/(Z(1+Z))$, either zero or of degree at least $2(m+1)/3-2>(m-2)/2-1$.
* Otherwise orient the two bases so $e=0,e'=1$, with $m=d/2$. The right side is $1+(1+Z^{m+1}+(1+Z)^{m+1})/Z$. Its degree is too large unless $m+1$ is a power of two. Then $B=1$ forces $u=1$ and $m-1$ a power of two as well, impossible for $m\ge4$.

This proves the square-ratio exclusion.

## 5. Distinct characters at the first nonuniform frequency

Suppose at least one large fiber is selected in a nonempty proper subset. For each fiber write $S$ for its set of selected indices among the $k$ lifts $\beta\zeta_k^i$. Let $f$ be the least positive integer for which some fiber has
$$
 k\nmid f,\qquad c_f=\sum_{i\in S}\zeta_k^{if}\ne0.
$$
Such a frequency exists by Fourier inversion. Every contributing fiber has $f\mid k$, since otherwise replacing $f$ by $\gcd(f,k)$ in that fiber would give a smaller nonzero sum by cyclotomic conjugation.

The characters $\tau_{\nu,j}^f$ of contributing fibers are nontrivial and have order $k/f$ by §3. An equality of two of them requires equal $k$ and the same block and column. Indeed different blocks can be permuted independently, and within a block the stabilizer of one column is transitive on the other columns. Either kind of mismatch would force a ratio of characters within one occurrence to have order dividing $f$, contrary to §3.

For $d\ge7$ even two occurrences at this same block, column and dilation cannot give equal characters. If they did, take a prime $p\mid k/f$. The ratio of the two $(k/p)$-th powers of their chosen lifts is fixed by $P_0$ and is a $p$-th root of the aligned base ratio. We can choose such roots equivariantly under $P$. On one chosen root the point stabilizer acts by a character into $\mu_p$, factoring through the block stabilizer $A_{d-1}$ times the other blocks because $P_0$ acts trivially. These groups are perfect, so the character is trivial. Transport from one index now gives the choice required in §2, contradicted there for odd $p$ and in §4 for $p=2$.

At $d=5,6$ there are at most two occurrences at the same dilation within a block. Indeed the base degree allows at most two distinct first reversal indices and these are scaled by the common dilation. A nontrivial linear combination of the two $\beta_{\nu,j}^{\pm f}$ with nonzero cyclotomic coefficients cannot vanish. Otherwise raising their ratio to $k/f$ shows the base ratio lies in a cyclotomic field. It would then be fixed by $P$, so constant across columns, excluded in §2.

Finally let $t$ run over $P_0$. At degrees below $f$, the formal logarithms of $tA$ and $tA^*$ do not vary, by the choice of frequency. At $f$, up to the constant terms as functions on $P_0$, the two logarithm coefficients are
$$
 -\frac1f\sum_{\nu,j}\overline{c_{\nu,j,f}}\,\beta_{\nu,j}^{-f}\tau_{\nu,j}(t)^{-f},
 \qquad
 -\frac1f\sum_{\nu,j}c_{\nu,j,f}\,\beta_{\nu,j}^{f}\tau_{\nu,j}(t)^{f},
$$
where the sums use the contributing fibers. Distinct characters are linearly independent, and the only possible coincidences, in small blocks, cannot cancel by the previous paragraph. Both coefficients therefore vary. Consequently both $A_f$ and $A_f^*$ are fractional, and so are $B_f,B_f^*$ by first change in the fixed product. This contradicts fullness at the endpoints. Thus every large fiber is wholly selected or omitted.
