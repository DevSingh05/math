# GHZ states on 3- and 4-uniform hypergraphs: no joint protocol beats converting each edge on its own (rate 8/9 for every 3-uniform hypergraph)

*A corollary of Bo Chen's Fano-plane proof, now with the four-party case. It is conditional on OpenAI's nine-fourths paper and the results that paper imports, none of which is peer reviewed.*

Dev Pratap Singh, 24 Dec 2026. Version 2 adds the four-party case.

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

## Four-party GHZ states (added in version 2)

The same point also settles 4-uniform hypergraphs. Let $H$ be any nonempty weighted hypergraph whose edges have size 3 or 4. Give each 3-edge the target weight $\tfrac49$ and each 4-edge the target weight $\tfrac14$ on each of its pairs, and let $\Psi_H=\bigotimes_{i<j}\mathrm{EPR}_{ij}^{\otimes w_{ij}}$ with $w_{ij}=\sum_{e\ni\{i,j\}}c_{|e|}W(e)$, $c_3=\tfrac49$, $c_4=\tfrac14$.

**Corollary 2.** Under the assumptions of Corollary 1, and those of [Z] and H. Zhou (arXiv:2610.34273), $R_{\rm SLOCC}(\mathrm{GHZ}_H\to\Psi_H)=1$. In particular:
- For every weighted 4-uniform $H$, one four-party GHZ state per edge converts to exactly $\tfrac14$ of an EPR network on that edge's six pairs. No joint protocol does better.
- For the complete hypergraph, $R(K_k^{(4)}\to K_k^{(2)})=(k-2)(k-3)/8$. So the protocol lower bound $\tfrac{2(r-1)}{r}\binom kr/\binom k2$ of [W, Thm "Complete $r$-uniform GHZ-to-EPR interconversion"] is exact for $r=4$, as Corollary 1 shows for $r=3$.

*Lower bound.* Zhou [Z, Cor. 5.19] gives $\Gamma(K_4)=4$. Its upper half is the earlier bound $\Gamma(K_n)\le n^2/4$ of H. Zhou ([arXiv:2610.34273](https://arxiv.org/abs/2610.34273), Thm 4.10) and K. Khoruzhii (Lemmata 2610.00005, Thm 3). So $\mathrm{GHZ}_4$ converts to $\tfrac14$ copy of the EPR network on $K_4$ [W, proof of Thm higher-$r$]. Combine this edge by edge with the 3-edge protocol above.

*Upper bound.* Use the same $k$-ray tangent point. In [C, §2, step 2], Chen re-derives the four-site star estimate of [M, (motion-upper)] in his common geometry. In [M] this estimate sits under the hypothesis of Thm 7.1, which is reached only inside a proof by contradiction. Here it holds unconditionally, because [C, §1] proves that motion exists. Three tips sit on constant rays $A,B,C\in F$ and the fourth at a fresh $u$; the generic four-site label rate $Q(\ell)$ at equal depth $\ell$ satisfies $d_0=\lim Q(\ell)/(2\ell)\le 3/2$. For any four of the $k$ rays, call three of them $A,B,C$. Specialising $u$ to the fourth constant can only lower the price ([M, §7, condition 2], transferred to the disk tree in [M, §§7.1–7.3]; see the last paragraph of §7.3, "It also gives specialization for constant depths". [M] uses the same step on its spare arm). Dividing by the depth and passing to the tangent limit, which exists for every nonzero tensor [C, §2], every one of the $\binom k4$ four-ray labels therefore has tangent price at most $2d_0\le 3$ at unit lengths, while every pair has price 2. Each 4-edge contributes at most $3/D_k$ to $\log\phi(\mathrm{GHZ}_H)$ and exactly $\tfrac14\cdot 6\cdot 2/D_k=3/D_k$ to $\log\phi(\Psi_H)$. Each 3-edge contributes $\tfrac{8}{3D_k}$ to both. So the rate is at most 1. Since $\Gamma(K_4)=4$ forces the four-ray label to cost at least 3, in fact $d_0=3/2$, and every four-ray label costs exactly 3 at this point.

For $r\ge5$ the same method would need every $r$-ray label to cost at most $4(r-1)/r$ at the tangent. We do not have such a bound, so the case $r\ge5$ stays open.

## Credit and dependencies

The construction is Chen's. [C, §2] already says "Choose any finite set of distinct constants" before specialising to seven rays, and notes that only the auxiliary comparison changes with the triple. The reviewers of [C], Xinglang Zhang and Zhiqing Cui (physics-commons #1703 and their proof), also observe that only pairwise unit differences are needed. Neither applies this beyond the Fano plane. The only new content here is the count in the last display and the consequence for every 3-uniform hypergraph. Version 2 adds one more step: specialising the fourth tip of the four-site star ([M, §7.4], [C, §2 step 2]) to a constant ray at the common tangent. [M] itself states the generic-tip version: a label shared by all four tips costs at most 3/2 times a wire spanning the diameter.

The corollary depends on:
- [M] and the results it imports: OpenAI's 2 Oct 2026 upper bound $\omega\le9/4$ (used in [M, Prop. 8.1] and in the lower bound), Lü (arXiv:2610.18914, Prop. 2.1), and OpenAI's companion preprints on Euclidean tensor geometry and on circuit lower bounds (used in [M, Thm 2.2]);
- Amanov–van den Berg–Zuiddam (arXiv:2610.30054), for fields other than $\mathbb C$;
- for Corollary 2 only: Zhou [Z, Cor. 5.19], H. Zhou (arXiv:2610.34273, Thm 4.10) and K. Khoruzhii (Lemmata 2610.00005, Thm 3);
- Chen's unconditional motion extraction, confirmed in review #1703.

None of these is peer reviewed. This note is not formalised in Lean.

## Prior work

We found no earlier statement for general $H$, for any $\mathrm{STS}(v)$ with $v>7$, for $K_k^{(3)}$, or (version 2) for 4-uniform $H$ or $K_k^{(4)}$. We searched physics-commons (issues and the full 10,890-problem catalogue), all of vexpaer/justsomepaper, bochencs and the review repository, GitHub-wide code search, the aiXiv corpus, Hexagon (full source of 73 related papers), Zenodo, arXiv, isitsolved, Left to Solve, ProveIt and the full text of the openai/math preprints, plus a web search. Nothing found claims a larger true rate for any $H$.

## References

- [C] Bo Chen, *Exact Fano-plane GHZ-to-EPR conversion rate R\* = 8/9*, physics-commons [#975](https://github.com/OpenRSI-Foundation/physics-commons/issues/975) (problem [#938](https://github.com/OpenRSI-Foundation/physics-commons/issues/938)); [proof at cfb5def](https://github.com/bochencs/pc90052-fano-ghz-epr-exact-rate/blob/cfb5defe6aa2fc346ae2a44dcbdc11da27cdeb2d/Proof.md). Review: X. Zhang and Z. Cui, [#1703](https://github.com/OpenRSI-Foundation/physics-commons/issues/1703).
- [M] OpenAI, [*The matrix multiplication exponent is nine fourths*](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), 24 Nov 2026.
- [Z] H. Zhou, *Asymptotic spectral geometry and the complexity of tensors*, [arXiv:2611.38525v3](https://arxiv.org/abs/2611.38525v3).
- [W] X. Wang, [*Universal asymptotic SLOCC irreversibility of multipartite hypergraph networks via non-Euclidean CAT(0) spectral geometry*](https://github.com/vexpaer/justsomepaper/blob/d53119695205b902e222890d9a608862ea5d15ac/papers/hypergraph-slocc-irreversibility-cat0/paper.tex), 13 Dec 2026.
- Amanov, van den Berg, Zuiddam, [arXiv:2610.30054](https://arxiv.org/abs/2610.30054). Lü, [arXiv:2610.18914](https://arxiv.org/abs/2610.18914).

I used AI tools (Claude) to help with the search, the checking and the drafting. An independent AI referee checked the argument against the primary sources.
