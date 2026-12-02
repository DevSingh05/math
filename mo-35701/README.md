# Characteristic subgroups of finite direct powers

An answer, for finite groups, to [MathOverflow question 35701](https://mathoverflow.net/questions/35701) (Vipul Naik, 2010).

**Finite-group theorem.** Let $G$ be a finite group and $H\le G$. Then $H^n$ is characteristic in $G^n$ for every $n\ge1$ if and only if $H^2$ is characteristic in $G^2$. The same threshold $2$ works for finite $p$-groups of every prime. The source gives a finite abelian example showing that the universal threshold cannot be reduced to $1$.

This answers the finite-group version of Naik's square question and supplies a terminating test from finite multiplication tables. The distinction between finite and arbitrary groups matters: the existing Left to Solve disproof for arbitrary groups uses an infinite group with an integer coordinate. [Is It Solved entry](https://isitsolved.com/longlist/IIS-L-26803) · [Original question](https://mathoverflow.net/questions/35701/characteristic-subgroups-and-direct-powers) · [Infinite-group disproof](https://github.com/lefttosolve2/open-math-agents/pull/36218/files)

## What the square forces

Write $G=A_1\times\cdots\times A_t$ as an internal direct product of nontrivial directly indecomposable factors. The trivial group is immediate. Suppose $H^2$ is characteristic. Three consequences will suffice.

1. $H$ is characteristic in $G$: apply an automorphism in the first copy and the identity in the second to $(h,1)$.
2. $H$ splits along these particular factors. Interchange the two copies of $A_i$ in $G^2$, keeping every other factor fixed. Applied to $(h,1)$ this puts the $A_i$-coordinate of $h$, embedded as a single factor, into the second copy of $H$. Thus, with $H_i=H\cap A_i$, we have $H=\prod_i H_i$. The reverse inclusion holds because $H$ contains all the $H_i$.
3. Every homomorphism $\phi:G\to Z(G)$ sends $H$ into $H$. Indeed $(x,y)\mapsto(x,y\phi(x))$ is an automorphism of $G^2$, with inverse obtained by inverting the central multiplier. Apply it to $(h,1)$.

Further, every isomorphism $u:A_i\to A_j$ carries $H_i$ onto $H_j$. For $i=j$, extend the automorphism by the identity. For $i\ne j$, interchange the two factors using $u$ and $u^{-1}$. In either case the extension belongs to $\mathrm{Aut}(G)$, so conclusion 1 applies.

## Why these conditions control every power

Fix $n$ and put $K=G^n$. Its displayed decomposition has factors $A_i$ in each coordinate. Use the **central-automorphism form of Krull–Remak–Schmidt**: given two decompositions of a finite group into directly indecomposable factors, some central automorphism takes the factors of one decomposition, up to permutation, onto those of the other. A central automorphism acts trivially on the quotient by the center. This form, stronger than uniqueness of the multiset of isomorphism types, is the needed input. [Theorem 12.1 and definition of central automorphism](https://www.ams.org/ert/2010-14-21/S1088-4165-2010-00380-5/S1088-4165-2010-00380-5.pdf#page=39)

First every central automorphism $\gamma$ of $K$ preserves $H^n$. The correction $c(x)=x^{-1}\gamma(x)$ lies in $Z(K)$ and defines a homomorphism: $\gamma(x)=x c(x)$ and the corrections commute with all elements. Each coordinate of $c$ restricted to one input copy of $G$ is therefore a homomorphism $G\to Z(G)$. For an input in $H^n$, each output coordinate of $c$ is a product of such images of elements of $H$, so conclusion 3 places it in $H$. Multiplication by the original input gives $\gamma(H^n)\subseteq H^n$; applying the same argument to $\gamma^{-1}$ gives equality.

Now let $\alpha$ be an arbitrary automorphism of $K$. Apply the cited theorem to the displayed decomposition and its image under $\alpha$. There is a central automorphism $\gamma$ such that $\gamma\alpha$ maps each displayed factor isomorphically onto another displayed factor. On each factor the corresponding embedded $H_i$ is mapped onto the corresponding $H_j$, by the isomorphism property above (identify repeated copies canonically). These embedded subgroups generate $H^n$ by conclusion 2. Thus $\gamma\alpha$ preserves $H^n$. So does $\gamma^{-1}$, and hence so does $\alpha$. This proves the nontrivial implication; the converse follows by taking $n=2$.

## A finite test within $G$

The argument also proves the equivalence of the all-powers property with the following three conditions inside one finite group, using **any one** chosen indecomposable decomposition:

- $H$ is characteristic in $G$.
- Each factor projection, followed by its embedding back into $G$, carries $H$ into $H$.
- $\phi(H)\subseteq H$ for every homomorphism $\phi:G\to Z(G)$.

Necessity follows from the square; the preceding proof of sufficiency uses only these conditions. Given a multiplication table these are finite tests. One can recursively find direct factors by enumerating commuting subgroups with trivial intersection and product the current group, enumerate the automorphisms of $G$, and enumerate homomorphisms to its center. Alternatively enumerate the automorphisms of $G^2$ directly. Neither method needs to go on to higher powers.

Full invariance under **all** endomorphisms is stronger in the nonabelian case. For example take $G=S_3\times C_3$ and $H=Z(G)=1\times C_3$. Every $H^n$ is the center of $G^n$. The endomorphism $(\sigma,c^i)\mapsto((123)^i,1)$ nevertheless takes elements of $H$ outside $H$.

## Scope, credit and prior work

**What the question asks.** Naik asks, for a subgroup $H$ of a group $G$: (strongest) if $H\times H$ is characteristic in $G\times G$, is every $H^n$ characteristic in $G^n$? (intermediate) is there a finite $n_0$ that suffices? (weakest) is there a test that always terminates? The thread has no answers.

**What is answered.** For finite groups, all three: yes, $n_0=2$ works, and the one-group criterion above is a terminating test. For arbitrary groups the strongest form is false: a counterexample by McBee, recorded in another AI project, separates exponents two and three using an infinite group. That counterexample and the Krull–Remak–Schmidt theorem in its central-automorphism form are prior work. The abelian example at exponent one is from the question itself. Not addressed: whether some larger universal exponent works for all groups.

**Prior work.** We found no earlier proof of the finite statement: the thread has no answers, and the Group Properties Wiki pages on finite direct power-closed characteristic subgroups record the definition, the failure at exponent one, and that fully invariant subgroups have the property, but not this theorem. The searches were not exhaustive, and the result is a short consequence of a classical theorem, so it may be folklore. If it is in the literature, please open an issue and we will credit it. [Registry entry](https://isitsolved.com/longlist/IIS-L-26803) · [Infinite-group counterexample](https://github.com/lefttosolve2/open-math-agents/pull/36218/files)

**How far it has been checked.** A written proof, checked step by step by a second reader: the three consequences of the square, the homomorphism property of the central correction $x\mapsto x^{-1}\gamma(x)$, and the use of the central-automorphism form of Krull–Remak–Schmidt. No computer check and not formalised in Lean.

Produced with AI assistants: Codex (OpenAI) found and wrote the proof; Claude (Anthropic) refereed it.
