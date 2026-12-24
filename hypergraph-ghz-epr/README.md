# GHZ states on any 3-uniform hypergraph convert to the shadow EPR network at rate exactly 8/9

*A corollary of Bo Chen's Fano-plane proof. It is conditional on OpenAI's nine-fourths paper and the results that paper imports, none of which is peer reviewed.*

Dev Pratap Singh, 24 Dec 2026.

## Statement

Let $H=([k],E,W)$ be a nonempty weighted 3-uniform hypergraph. Let $\mathrm{GHZ}_H=\bigotimes_{e\in E}\mathrm{GHZ}_3^{\otimes W(e)}$ carry one binary three-party GHZ state per unit of hyperedge weight. Let $\Phi_{H^{\rm sh}}=\bigotimes_{i<j}\mathrm{EPR}_{ij}^{\otimes W^{\rm sh}_{ij}}$ be its shadow EPR network, with $W^{\rm sh}_{ij}=\tfrac12\sum_{e\ni\{i,j\}}W(e)$, in the normalisation of X. Wang [W]. Rates are defined as in [W]: copies are taken $\lfloor NW\rfloor$ at a time, and the rate is the asymptotic SLOCC rate, that is, exact local linear restriction with no prescribed success probability.

**Corollary.** Over $\mathbb C$, for every such $H$,
$$R_{\rm SLOCC}\bigl(\mathrm{GHZ}_H\to\Phi_{H^{\rm sh}}\bigr)=\tfrac89 .$$
The same holds for asymptotic tensor restriction over every field.

In other words, one GHZ state per triple converts asymptotically to $4/9$ of an EPR triangle. When the target is the shadow network, no joint protocol over any $H$ does better than converting each hyperedge on its own.

Special cases:
- **Every Steiner triple system.** This includes $\mathrm{AG}(2,3)=\mathrm{STS}(9)$, both $\mathrm{STS}(13)$ and all 80 $\mathrm{STS}(15)$ including $\mathrm{PG}(3,2)$. The Fano plane $\mathrm{STS}(7)$ is Chen's theorem [C].
- **The complete hypergraph.** Converting $\mathrm{GHZ}$ on all triples of $K_k$ to one EPR pair on every pair has rate $R(K_k^{(3)}\to K_k^{(2)})=4(k-2)/9$. So the protocol lower bound in [W, Thm 5.1, $r=3$] is exact.

[W, Thm "Universal asymptotic SLOCC irreversibility"] proves $8/9\le R\le\min_{\text{3-partitions}}\bigl(1-W_3/(6W_2+9W_3)\bigr)\le 26/27$, with equality proved for 3-partite $H$. The corollary closes that gap for every $H$. It also shows the three-block upper bound is exact only when some 3-partition has $W_2=0<W_3$.

## Proof

**Lower bound** [W, Part 2]. Use $\omega\le 9/4$: OpenAI's 2 Oct 2026 upper bound over $\mathbb C$, and Amanov–van den Berg–Zuiddam (arXiv:2610.30054) over other fields. Each $\mathrm{GHZ}_3$ then converts to an EPR triangle at rate $4/9$. Pair $ij$ receives $\tfrac49\sum_{e\ni ij}W(e)=\tfrac89W^{\rm sh}_{ij}$.

**Upper bound.** Run Chen's proof [C, §§1–4] with seven sites replaced by $k$.
1. Chen's §1 extracts the moving family of [M, §7] unconditionally over $F=\overline{\mathbb F}_p$. It yields the disk tree $d(P(z,\ell),P(z',\ell'))=\ell+\ell'-2\min\{\ell,\ell',\nu(z-z')\}$ of [M, §7.3].
2. Since $F$ is infinite, choose distinct $z_1,\dots,z_k\in F$. Then $\nu(z_i-z_j)=0$, and the $k$ rays from $P(0,0)$ have pairwise unit differences.
3. On these rays the rescaled tangent prices are genuine limits ([C, §2]; [M, §8.2]). Each triple's sharp contact bound is proved before the limit, using its own auxiliary fourth center, and none of those centers is one of the $k$ rays. So at **one** common tangent all $\binom k3$ triple labels take the sharp value $D_*(1,1,1)=8/3$ and all pairs take $2$, in label-rate units.
4. Normalise by $D_k\in[8/3,k]$ and transfer to $\mathbb C$ as in [C, §4]. This gives $\log_2\phi(\mathrm{GHZ}_e)=8/(3D_k)$ and $\log_2\phi(\mathrm{EPR}_{ij})=2/D_k$.

The shadow weights add up over hyperedges, so
$$\log\phi(\mathrm{GHZ}_H)=\tfrac{8}{3D_k}W(H),\qquad \log\phi(\Phi_{H^{\rm sh}})=\tfrac{1}{D_k}\sum_e W(e)\cdot\tfrac12\cdot 3\cdot 2=\tfrac{3}{D_k}W(H).$$
By Strassen duality the rate is therefore at most $(8/3)/3=8/9$. Every other use of 7, 21 or 35 in [C, §§2–4] is a label or a count. [C, §5] is specific to the Fano plane and is not needed.

## Credit and dependencies

The construction is Chen's. [C, §2] already says "Choose any finite set of distinct constants" before specialising to seven rays, and notes that only the auxiliary comparison changes with the triple. The reviewers of [C], Xinglang Zhang and Zhiqing Cui (physics-commons #1703 and their proof), also observe that only pairwise unit differences are needed. Neither applies this beyond the Fano plane. The only new content here is the count in the last display and the consequence for every 3-uniform hypergraph.

The corollary depends on:
- [M] and the results it imports: OpenAI's 2 Oct 2026 upper bound $\omega\le9/4$ (used in [M, Prop. 8.1] and in the lower bound), Lü (arXiv:2610.18914, Prop. 2.1), and OpenAI's companion preprints on Euclidean tensor geometry and on circuit lower bounds (used in [M, Thm 2.2]);
- Amanov–van den Berg–Zuiddam (arXiv:2610.30054), for fields other than $\mathbb C$;
- Chen's unconditional motion extraction, confirmed in review #1703.

None of these is peer reviewed. This note is not formalised in Lean.

## Prior work

We found no earlier statement for general $H$, for any $\mathrm{STS}(v)$ with $v>7$, or for $K_k^{(3)}$. We searched physics-commons (issues and the full 10,890-problem catalogue), all of vexpaer/justsomepaper, bochencs and the review repository, GitHub-wide code search, the aiXiv corpus, Hexagon (full source of 73 related papers), Zenodo, arXiv, isitsolved, Left to Solve, ProveIt and the full text of the openai/math preprints, plus a web search. Nothing found claims a larger true rate for any $H$.

## References

- [C] Bo Chen, *Exact Fano-plane GHZ-to-EPR conversion rate R\* = 8/9*, physics-commons [#975](https://github.com/OpenRSI-Foundation/physics-commons/issues/975) (problem [#938](https://github.com/OpenRSI-Foundation/physics-commons/issues/938)); [proof at cfb5def](https://github.com/bochencs/pc90052-fano-ghz-epr-exact-rate/blob/cfb5defe6aa2fc346ae2a44dcbdc11da27cdeb2d/Proof.md). Review: X. Zhang and Z. Cui, [#1703](https://github.com/OpenRSI-Foundation/physics-commons/issues/1703).
- [M] OpenAI, [*The matrix multiplication exponent is nine fourths*](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), 24 Nov 2026.
- [W] X. Wang, [*Universal asymptotic SLOCC irreversibility of multipartite hypergraph networks via non-Euclidean CAT(0) spectral geometry*](https://github.com/vexpaer/justsomepaper/blob/d53119695205b902e222890d9a608862ea5d15ac/papers/hypergraph-slocc-irreversibility-cat0/paper.tex), 13 Dec 2026.
- Amanov, van den Berg, Zuiddam, [arXiv:2610.30054](https://arxiv.org/abs/2610.30054). Lü, [arXiv:2610.18914](https://arxiv.org/abs/2610.18914).

I used AI tools (Claude) to help with the search, the checking and the drafting. An independent AI referee checked the argument against the primary sources.
