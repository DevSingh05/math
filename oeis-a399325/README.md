# A399325 · A fourth-root lower bound for the odd predecessors of 1

**Status: partial result.** A proved lower bound $N(X)\gg X^{1/4}$; the conjectured exponent $c=0.3735\ldots$ and the existence of the limit stay open. The counting argument is a written computer-assisted proof, whose finite certificate is checked exactly by `node verify.mjs`; the orbit lemmas are checked in Lean 4 (`InverseStep.lean`, which imports the Left to Solve statement file `statements/oeis-a399325.lean` as module `OMAStatements.S_oeis_a399325`; it compiles with axioms `propext`, `Quot.sound` only). The method, weighted inverse-tree inequalities, is the one Krasikov and Applegate–Lagarias used for $3x+1$; what is new here is its application to this $7x+1$ tree, with an explicit certificate. Found with AI assistance (Codex, then checked by Claude). No independent priority confirmation yet.

Let $N(X)$ count the odd positive integers $v\le X$ whose iterates reach 1 under the map that halves even inputs and sends odd inputs to $7v+1$. Karan Sharma conjectures $N(X)=X^{c+o(1)}$ with $c=0.373501\ldots$, the root in $(0,1)$ of $2^c-1=7^{c-1}$. The OEIS entry itself gives the branching-process motivation and numerical evidence. [Original entry](https://oeis.org/A399325) · [OEIS source text](https://github.com/oeis/oeisdata/blob/main/seq/A399/A399325.seq) · [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a399325.lean)

**Theorem.** For every real $X\ge 9\cdot2^{42}/7$,
$$
 N(X)\ \ge\ \frac{5175}{65536}
       \left(\frac{7X}{9\cdot 2^{42}}\right)^{1/4}.
$$
In particular $\liminf_{X\to\infty}\log N(X)/\log X\ge1/4$. This partial result leaves open existence of the limit and equality with $c$.

## A deterministic inverse tree

For an odd parent $y$, include the odd child $v=(2^a y-1)/7$ whenever it is an integer, $1\le a\le42$, and the child's residue modulo 7 belongs to $\{1,2,4\}$. The last restriction keeps nodes that can themselves have odd predecessors. The identity $7v+1=2^a y$ with $y$ odd means that $y$ is the next odd iterate of $v$. Thus a child has a unique parent and a unique edge exponent in the forward direction. We start at 9, whose next odd iterate is 1. The next odd iterate of 1 is 1 itself. Consequently no path back from a strict descendant can visit 9 twice, and two different paths from 9 cannot represent the same integer. Every node is counted when the size cutoff reaches it. The [Lean file](InverseStep.lean) checks the inverse edge, inheritance of the property of reaching 1, and the seed against the original definition.

## The certificate

Put $M=7^5$ and $s=1/4$. Assign a positive integer weight $w(t)$ to each residue $t$ modulo $M$ with $t\bmod7\in\{1,2,4\}$, and zero to all other residues. The [exact verifier](verify.mjs) constructs weights satisfying, for **every** integer lift $y$ of every positive-weight residue,
$$
 \sum_{a:\,7\mid 2^a y-1,\ 1\le a\le42}
     (7/2^a)^s\,w\!\left((2^a y-1)/7\bmod M\right)
 \ \ge\ w(y\bmod M).                                                   \tag{1}
$$
Only $y\bmod 7M$ enters the test. Reducing $2^a y$ modulo $7M$ before subtracting 1 and dividing by 7 gives the correct child residue. Omitting the zero-weight children gives precisely the tree above.

For reproducibility take $B=4096$ and use the integer coefficients $b_a=\lfloor B(7/2^a)^{1/4}\rfloor$. They are computed by comparisons of fourth powers. For each $t$, form $T(w)(t)$ as the minimum over its seven lifts of the sum of $b_a$ times child weights. Initially all active weights are 65536. Repeat twenty times the assignment $w(t)\leftarrow\lfloor65536 T(w)(t)/\max_u T(w)(u)\rfloor$. This is only a way of specifying a short certificate. Its validity follows directly from the final checks
$$
 \min w=1759,\qquad w(9)=5175,\qquad \max w=65536,\qquad
 \min_{t\text{ active}}(T(w)(t)-4096w(t))=240171.
$$
Here the first minimum is over active types. There are 7,203 such types and 50,421 lifts. Each sum fits exactly in the integer range of binary64 by the bound $42\cdot8192\cdot65536<2^{53}$. Normalization and fourth-power comparisons use BigInt. The positive slack and $b_a/B\le(7/2^a)^s$ prove (1). Run `node verify.mjs`.

## Turning the weights into a count

Give the root mass one. Distribute each node's mass among its children in proportion to $(7/2^a)^s w(v\bmod M)$. By (1) the denominator is at least the parent's weight. Multiplying down a path, the weight ratios telescope. Since $v<2^a y/7$, the mass at the final node $v$ is at most
$$
 \frac{w(v\bmod M)}{w(9)}(9/v)^s.
$$
Set $Y=7X/2^{42}\ge9$ and stop each path at its first node larger than $Y$. The stopped tree is finite: before exit every vertex is a distinct positive integer at most $Y$, and every vertex has at most 42 children. Inequality (1) guarantees a child at each unexited vertex, so the exit masses sum to one. Every exit lies in $(Y,X]$, since its parent is at most $Y$. Its mass is at most $(65536/5175)(9/Y)^s$. The reciprocal gives the asserted lower bound on the number of distinct exits.

## A limit of every fixed-modulus certificate

For any fixed $M=7^d$, $d\ge1$, and any positive weights on the active types, sum (1) over all active lifts modulo $7M$. Each type occurs seven times on the left. For each fixed $a$ and each active child type $v$, the single congruence $2^a y=7v+1\pmod{7M}$ has exactly one solution $y\pmod{7M}$, and its reduction modulo 7 is active. Thus even allowing **all** exponents $a\ge1$, a necessary condition at any $s>0$ is
$$
 7\sum_t w(t)\le \frac{7^s}{2^s-1}\sum_t w(t).
$$
At the conjectured exponent $c$ this is equality. Every one of the finitely many row inequalities would consequently have to be an equality. But take the unique lift $y$ with $5y=-1\pmod{7M}$. It is 4 modulo 7, and its $a=1$ child has the same type as $y$, since $2y-1=7y\pmod{7M}$. That single term contributes $(7/2)^c w(y\bmod M)>w(y\bmod M)$. This contradiction proves that no certificate with positive weights on all active types at any fixed residue precision can attain $c$, even with an infinite exponent cutoff. It gives a deterministic obstruction to closing the gap by simply increasing the cutoff while keeping the same finite-state criterion.

Inverse-tree inequalities and branching-process models have a substantial history for related Collatz maps. The contribution here is the explicit finite certificate and unconditional counting bound for this deterministic $7x+1$ tree. The literature and repository searches did not locate an earlier proof of this specific estimate. Independent priority confirmation is pending. The counting argument is a written computer-assisted proof. The Lean checks cover the orbit lemmas. [Kontorovich and Lagarias on stochastic models](https://arxiv.org/abs/0910.1944) · [Applegate and Lagarias on inverse-tree density bounds](https://dept.math.lsa.umich.edu/~lagarias/doc/applegateII.pdf)
