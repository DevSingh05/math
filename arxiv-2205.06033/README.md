# Perfect power frequencies in partitions · Questions 4, 11 and 12 of Binner, Gupta and Upreti

**Status: Question 12 answered (yes), and for composite sizes too, see [Composite.md](Composite.md); Question 4 answered sharply; Question 11 partly classified.** Question 12 is proved in full, in a stronger form (growth $N^{|U|+1}$ against $N^{|U|}$, and the oddness and non-divisibility hypotheses can be dropped); its injection is checked in Lean 4 (`Question12.lean`, with `PowerResidues.lean`; only the standard axioms). Question 4: the authors' length condition $L\ge2t+2$ is improved to $L\ge2t+1$, and an explicit family shows $2t$ fails, so the answer to the question as posed (all $L$) is no. Question 11 was already refuted on Left to Solve by marcusbuffett's agent (PR 65737); here it is classified for $t=3$ and whenever a free part size remains. Asymptotic and Hilbert-symbol arguments are written proofs; `verify.py` and `check_injection.py` run the finite checks. Found with AI assistance (Codex, then checked by Claude). No independent priority confirmation yet; no citing papers were found (OpenAlex, 2026-12-11).

Damanvir Singh Binner, Neha Gupta and Manoj Upreti ask two questions about restricted partitions in Section 6 of *Berkovich–Uncu type Partition Inequalities Concerning Impermissible Sets and Perfect Power Frequencies*. The Left to Solve entry formalizes Question 11. Its universal assertion already has a counterexample. We answer the paper's companion Question 12, classify Question 11 whenever at least one unrestricted part size remains or $t=3$, and determine the sharp universal length cutoff in Question 4. [Source, pp. 19–20](https://arxiv.org/pdf/2205.06033) · [Left to Solve entry](https://lefttosolve.com/p/arxiv-2205.06033) · [Earlier counterexample to Question 11](https://github.com/lefttosolve2/open-math-agents/pull/65737)

Let $s,L$ be positive integers, $B=\{s+1,\ldots,s+L\}$, $V\subseteq B$, $t=|V|\ge2$, and $U=B\setminus V$. Write $I(N)$ for the number of partitions of $N$ into parts from $\{s\}\cup U$ in which $s$ occurs. For $p\in V$, let $D_p(N)$ count partitions into parts from $B$ in which each part size in $V\setminus\{p\}$ has multiplicity a perfect $(t-1)$st power, including zero. The part sizes in $U\cup\{p\}$ have unrestricted multiplicity. This is the paper's $D_{L,s,V\setminus\{p\}}$.

**Theorem 1 (Question 12).** If $p\in V$ is prime, then $I(N)<D_p(N)$ for every sufficiently large $N$. In fact $D_p(N)\gg N^{|U|+1}$ and $I(N)\ll N^{|U|}$, with parameters fixed. This includes the paper's hypotheses that $p$ is odd and divides no other element of $V$. Both additional restrictions can be dropped.

## Proof with an explicit threshold

Put $d=t-1$, $r=|U|$ and $W=s+L$. First, every residue modulo $p$ is a sum
$$
 \sum_{v\in V\setminus\{p\}}v x_v^d \pmod p.                            \tag{1}
$$
Under the paper's hypotheses, all $d$ coefficients are units. Each summand has at least $1+(p-1)/d$ possible values since a nonzero polynomial of degree $d$ has at most $d$ roots and zero occurs separately. Repeated Cauchy–Davenport gives at least $\min(p,1+d(p-1)/d)=p$ residues. This generalizes the quadratic-residue argument suggested on page 20. The [Lean proof](PowerResidues.lean) checks this diagonal-form assertion for arbitrary prime $p$ and arbitrary positive $d$.

If another element of $V$ is divisible by $p$, the interval $B$ contains $p,p+1,\ldots,2p$. Each nonzero residue can be realized by a single part size $p+i$, $1\le i<p$, taken once, regardless of whether it is restricted or free. Thus in this case replace (1) by the same expression with an additional sum $\sum_{u\in U} u b_u$ where $b_u\in\{0,1\}$. In the all-units case put every $b_u=0$. This works also at $p=2$.

Choose one representative of $N\bmod p$ as above, with $0\le x_v<p$. The following choices preserve this residue. Let
$$
 K=\left\lfloor\left(\frac{N}{4dWp^d}\right)^{1/d}\right\rfloor,
 \qquad C=4\max(1,r)Wp.
$$
Independently choose each restricted multiplicity as $(x_v+p i_v)^d$ for $0\le i_v<K$, and each unrestricted multiplicity other than that of $p$ as $b_u+p j_u$ for $0\le j_u\le\lfloor N/C\rfloor$. The restricted parts cost at most $dW(pK)^d\le N/4$, and the unrestricted ones at most $rW+N/4$. For $N\ge 2rW$ the remaining weight is nonnegative and divisible by $p$. Fill it with copies of $p$. Different choices give different multiplicity vectors.

For $N\ge 2^d 4dWp^d$ the quantity being floored in $K$ is at least two, so $K^d\ge N/(2^d4dWp^d)$. On the other hand the multiplicities in $U$ determine the remaining multiplicity of $s$ on the left. Thus
$$
 D_p(N)\ge\frac{N^{r+1}}{2^d4dWp^d C^r},\qquad I(N)\le(N+1)^r.
$$
In particular any integer $N>\max(2rW,2^{d+r}4dWp^d C^r)$ suffices. The argument includes $r=0$. This proves Theorem 1.

## Direct injection for the paper's Question 12

There is also a constructive proof of the requested weak inequality under the stated prime and nondivisibility assumptions. This proof is [checked in Lean](Question12.lean) in multiplicity coordinates.

List the $r$ common free sizes as $u_i$ and the $d$ restricted sizes as $A_j$. Fix the target $N$ and one solution $0\le z_j<p$ of (1). On the left write the multiplicities of the free sizes as $x_i=2p q_i+r_i$ with $0\le r_i<2p$. Encode the whole remainder vector by any bijection with the integers $0\le c<C_0=(2p)^r$. On the right take

* $p q_i$ copies of each common free size $u_i$,
* $(z_j+pc)^d$ copies of each restricted size $A_j$,
* enough copies of $p$ to fill the remaining weight.

The first group has weight at most $N/2$, the second at most $(pC_0)^d\sum_j A_j$, and their combined weight is $N$ modulo $p$. Thus the construction works for
$$
 N\ge 2(pC_0)^d\sum_j A_j.
$$
Recover every $q_i$ by division by $p$. Taking the $d$th root of any one restricted multiplicity and dividing by $p$ with remainder recovers $c$ as quotient. The decoded $r_i$ determine the $x_i$, and the number of copies of $s$ is then forced. This proves injectivity, including $r=0$.

The Lean theorem uses a subtype of pairs of common multiplicity vectors and positive $s$-multiplicity for the source. The target records common multiplicities, the $d$ nonnegative roots and the filler multiplicity. These coordinates determine and are determined by the respective partitions since the sizes in each list are distinct, and $d>0$. The theorem proves an eventual embedding for arbitrary lists with nonzero restricted coefficients modulo $p$, so the consecutive-interval specialization needs no extra assumption. The stronger growth comparison, relaxed prime hypotheses and other theorems use the written arguments.

**Singleton convention.** The intended question concerns at least two forbidden sizes. Its display does not repeat that qualification. If $V=\{p\}$ is admitted and the empty restriction means all multiplicities are free on the right, the literal assertion fails. For $s=2,L=2,V=\{3\}$ and $N=12m$, the left counts the $3m$ solutions of $2a+4b=12m$ with $a\ge1$, and the right counts the $m+1$ solutions of $3a+4b=12m$ with $a,b\ge0$. These violate the inequality for every $m\ge1$.

**Composite boundary.** The assumption of primality does matter in general. Take $s=24,L=3,V=\{25,26,27\}$ and free the size 25. For $N=24(25m+20)$ the left has the all-24 partition. The right requires $x^2+2y^2\equiv5\pmod{25}$. Reduction modulo 5 forces both variables to be multiples of 5, a contradiction.

## Question 11 with at least one free size

Now let $E(N)$ count partitions into $B$ with all $t$ multiplicities in $V$ perfect $d$th powers, still $d=t-1$. Suppose $r=|U|\ge1$. Define
$$
 g=\gcd(U),\qquad b=\gcd(s,g),\qquad
 R=\left\{\sum_{v\in V} v x_v^d\bmod g: 0\le x_v<g\right\}.
$$

**Theorem 2.** The inequality $I(N)\le E(N)$ holds eventually if and only if $R$ contains every multiple of $b$ modulo $g$. In particular it always holds when $r\ge2$.

Indeed, a missing multiple of $b$ is represented modulo $g$ by infinitely many positive multiples of $s$. These have an all-$s$ partition and no right-hand representation. Conversely a nonempty left side implies $b\mid N$. Choose roots giving the required residue in $R$, then independently lift each by multiples of $g$ up to a sufficiently small constant times $N^{1/d}$. This gives $\gg N^{t/d}$ choices with total cost at most $N/2$. The remaining weight $T$ is a multiple of $g$ in $[N/2,N]$.

There are $\gg N^{r-1}$ completions into the free sizes, uniformly over such $T$. To see this, divide the sizes and $T$ by $g$. Reserve one normalized free size $a$ as filler. The other normalized sizes generate the full group modulo $a$, since the overall gcd is one. Choose a representative for $T/g$ with each of the other multiplicities in $[0,a-1]$, and then independently add multiples of $a$ up to a sufficiently small constant times $N$ to each. The residual is filled by $a$. For $r=1$ the normalized filler is 1 and there is one completion. Consequently
$$
 E(N)\gg N^{r-1+t/d}=N^{r+1/d}\gg I(N)\,N^{1/d}
$$
on the relevant residue classes. When $r\ge2$, the interval between two distinct free sizes contains representatives of all nonzero residues modulo $g$. Each is a restricted size because free sizes are multiples of $g$. Taking one copy of a suitable part realizes every nonzero residue, while zero needs no parts. This proves the criterion.

## Leading constants on every progression

The same method gives an asymptotic for both right-hand counts. Let $A$ be the set of $a\ge1$ free sizes and $B'$ the set of $b'\ge1$ restricted sizes with exponents $d\ge1$. Write $g=\gcd(A)$ and $\rho(N)$ for the number of vectors in $(\mathbb Z/g\mathbb Z)^{b'}$ solving $\sum_{v\in B'}v x_v^d\equiv N\pmod g$. For the corresponding partition count $T(N)$, we have
$$
 T(N)=
 \frac{g^{1-b'}\rho(N)\,\Gamma(1+1/d)^{b'}}
      {\Gamma(a+b'/d)\prod_{u\in A}u\prod_{v\in B'}v^{1/d}}
 N^{a-1+b'/d}
 +o(N^{a-1+b'/d}).
$$
In particular the leading factor may depend periodically on $N$. In Question 12 take $A=U\cup\{p\}$ and $B'=V\setminus\{p\}$. In Question 11 take $A=U$ and $B'=V$.

For $a\ge2$, the generating function for the free sizes is $\prod_{u\in A}(1-z^u)^{-1}$. The poles of order $a$ are exactly the $g$th roots of unity. At each such root $\zeta$, the leading term is $(1-z/\zeta)^{-a}/\prod_{u\in A}u$. Partial fractions give $g m^{a-1}/((a-1)!\prod u)+O((m+1)^{a-2})$ free completions for $g\mid m$, and zero otherwise. For $a=1$ there is exactly one completion on the allowed progression. Summing the error for $a\ge2$ costs $O(N^{a-2+b'/d})$.

For each of the $\rho(N)$ residue vectors, scale the restricted roots by $N^{-1/d}$. The resulting lattice has mesh $gN^{-1/d}$ in each coordinate. Thus the leading sum, divided by $N^{a-1+b'/d}$, tends on each residue class to the free leading constant times $\rho(N)/g^{b'}$ times
$$
 \int_{x_v\ge0,\ \sum v x_v^d\le1} (1-\textstyle\sum v x_v^d)^{a-1}\,dx .
$$
For $a=1$ the integrand on the domain is one. Its boundary has measure zero, and the finitely many translates make the Riemann-sum convergence uniform. Substituting $y_v=v x_v^d$ and applying the Dirichlet simplex integral gives $\Gamma(a)\Gamma(1+1/d)^{b'}/(\Gamma(a+b'/d)\prod v^{1/d})$, proving the formula.

## The sharp length cutoff in Question 4

In Question 4 the restricted multiplicities on the right are perfect **$t$th** powers. Denote this right-hand count by $D(N)$. The desired comparison is now $I(N)\ge D(N)$. Theorem 6 of the source proves this uniformly for $L\ge2t+2$.

**Theorem 4.** For fixed $s$ and $t\ge2$, some bound depending only on $s,t$ suffices for every $L\ge2t+1$ and every $V$ of size $t$. The universal length cutoff $2t+1$ is best possible for every such $t$.

It suffices to handle $L=2t+1$, since Theorem 6 gives a bound independent of $L$ in the remaining range. There are $r=t+1$ free sizes in $U$. If their gcd $g$ exceeds one, their $t$ successive gaps are each at least $g$ and their total span is at most $2t$. This forces $g=2$ and $U=\{s+1,s+3,\ldots,s+2t+1\}$ with $s$ odd. All restricted sizes are then odd. The map $x\mapsto x^t$ preserves parity, so exactly $2^{t-1}$ residue vectors give either target parity. In both cases $g=1,2$ we therefore have $g^{1-t}\rho(N)=1$ and $\gcd(s,g)=1$.

Reserving one copy of $s$, the left count is the number of free representations of $N-s$ using $\{s\}\cup U$. Its leading coefficient is $1/(r!s\prod_{u\in U} u)$ at degree $r$. Comparing with the previous formula, now with exponent $t$, gives
$$
 \frac{D(N)}{I(N)}\longrightarrow
 \frac{s\,\Gamma(1+1/t)^t}{(\prod_{v\in V}v)^{1/t}}<1 .
$$
Here $\Gamma(1+1/t)\le1$ by log-convexity between 1 and 2, and every $v$ exceeds $s$. Take the maximum of the finitely many thresholds for this length and the bound in Theorem 6.

For sharpness take $L=2t$, any positive even $s$, and $V=\{s+1,s+3,\ldots,s+2t-1\}$. Every allowed part on the left is even. For $N=(s+1)+m(s+2)$, $m\ge0$, the right can take one copy of $s+1$ and $m$ copies of the free size $s+2$, giving an infinite progression of failures.

Even when the left side is eventually positive, the comparison can fail below the cutoff. Take $s=10,L=3,U=\{11\},V=\{12,13\}$. On multiples of 11 the residue equation is $x^2+2y^2=0\pmod{11}$. Its solution set is the union of the lines $x=\pm3y$, with 21 points. The limiting ratio on this progression is $(21/11)(\pi/4)10/\sqrt{156}>1$, using just $\pi>3$ and $\sqrt{156}<13$. Thus this example fails by a strict asymptotic excess of right-hand partitions.

## A closed classification for the ternary case

**Theorem 3.** For $t=3$ the eventual inequality of Question 11 fails for every $L=3$, fails in exactly the two families below for $L=4$, and holds for every $L\ge5$. The last case follows from Theorem 2.

For $L=3$, the full forbidden set leaves only copies of $s$ on the left, while the right requires a representation by $Q=ax^2+by^2+cz^2$ with $(a,b,c)=(s+1,s+2,s+3)$. Here is a local obstruction that works for every $s$. By the product formula for the Hilbert symbol, some finite prime $\ell$ satisfies $(-ab,-ac)_\ell=-1$, since the real symbol is $-1$. Equivalently $X^2+abY^2+acZ^2=0$ has no nonzero solution over $\mathbb Q_\ell$. [Hilbert reciprocity, Theorem 1.10](https://wwwf.imperial.ac.uk/~anskor/arith_geom_files/TCCnotes.pdf)

In particular $Q$ cannot represent $-abc$ over this field. Otherwise
$$
 (ax)^2+ab y^2=-ac(z^2+ab).
$$
The denominator $z^2+ab$ is nonzero by the same anisotropy. A quotient of two values of $X^2+abY^2$ with nonzero denominator is a value of this form, by division in $\mathbb Q_\ell(\sqrt{-ab})$ and multiplicativity of the norm. This would represent $-ac$ and contradict anisotropy. The square class of $-abc$ is therefore missed. For a completely explicit progression once $\ell$ is chosen, let $e=1$ for odd $\ell$ and $e=3$ for $\ell=2$. Every positive
$$
 N=s^2abc(\ell^e m-1),\qquad m\ge1,
$$
lies in that square class, since $1-\ell^e m$ is a local square by Hensel's lemma. All these $N$ are multiples of $s$. This settles the boundary case if equality $V=B$ is allowed, as in the Left to Solve formulation.

When $t=3$ and $r=1$, write $U=\{s+j\}$ with $1\le j\le4$ and put $u=s+j$. The only failing families are
$$
 j=1,\quad16\mid u,\qquad\text{or}\qquad j=4,\quad64\mid u.
$$
This gives infinitely many failures and includes the prior example $s=15,j=1$.

For $j=2,3$ the restricted form modulo $u$ is, up to sign and order, $x^2-y^2+2z^2$. Every integer outside $2\bmod4$ is a difference of two squares. In the remaining class take $z=1$ first. For $j=1,4$ the form is respectively $Q=x^2+2y^2+3z^2$ and $-Q$. At each odd prime $\ell$ every residue modulo $\ell$ is represented nonsingularly. For nonzero targets the first two summands suffice by the sum of the sizes of their residue sets. For zero and $\ell\ne3$ set $z=1$ and represent $-3$ with the first two summands. For zero modulo 3 take $(1,1,0)$. Lifting a coordinate with nonzero derivative reaches every required prime power, and the Chinese remainder theorem combines the local solutions.

At 2, $Q$ covers every class modulo 8 but misses 10 modulo 16. For $j=1$, $\gcd(s,u)=1$, proving the first criterion. For $j=4$, $\gcd(s,u)=\gcd(4,u)$. Every multiple of 4 occurs modulo 32, by scaling a solution modulo 8 by two. This suffices at all powers from 4 to 32, and the modulus 2 is immediate. At modulus 64 the form $Q$ misses 40, so $-Q$ misses 24, a multiple of 4. These finite assertions are checked in the [standard-library verifier](verify.py), which also compares the classification with all 800 residue tests for $1\le s\le200$.

## Verification and priority

Run `python3 verify.py` for the residue examples and `python3 check_injection.py` for separate checks of the construction. With both Lean files in a Mathlib project, compile the dependency first. Lean 4.33.1 checked `PowerResidues.diagonal` and `PowerFrequency.question12` using only `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake env lean -o PowerResidues.olean PowerResidues.lean
lake env sh -c 'LEAN_PATH=".:$LEAN_PATH" lean Question12.lean'
```

The available Left to Solve formal statement is for Question 11 and was previously refuted. Theorem 2 requires at least one free part size. The case with no free sizes for $t\ge4$ falls outside the classification.

Searches by the paper title, authors, question numbers, perfect power frequencies and residue methods found no earlier answer to Question 12, the general criterion, or the sharp cutoff for Question 4 in the material inspected. Independent review and priority confirmation are pending. [Source paper](https://arxiv.org/abs/2205.06033) · [Mathlib's Cauchy–Davenport theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Additive/CauchyDavenport.html)
