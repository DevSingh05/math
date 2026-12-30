# How far can one row climb?

Dev Pratap Singh · 30 December 2026 · Research drafts for review

[Seven papers in one PDF](https://devsingh05.github.io/math/progression-structures/three-letters/Chains.pdf) · [Source archive](https://devsingh05.github.io/math/progression-structures/three-letters/Chains.zip) · [Verification](Checks.md) · [Follow a chain](https://devsingh05.github.io/math/results/progression-structures/#last-visits)

Colour the nonnegative integers red and blue. Start anywhere and take every $d$th integer. A red adds one point and a blue subtracts one. Let $D_x(d)$ be the largest absolute score over all starts and finite lengths, with infinity allowed.

Could a single colouring keep $D_x(d)\le C\sqrt d$ for every step using one finite constant $C$? That part of [Erdős problem 177](https://www.erdosproblems.com/177) remains open. The [unconditional large-step multiplier](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-9) is still 1.2580504. We now rule out a whole family of recursive constructions and give a different condition that forces much longer chains.

## What counts as a chain?

Keep the step and the length fixed. Advance by a single reading, dropping the sign on the left and taking in the next sign on the right. The change can only be $-2$, $0$ or $2$.

Suppose the scores are $2,4,6,4,4,6,8$. Select the **last** occurrence of each score before reaching eight. This selects positions 1, 5, 6 and 7, numbering from one. The selected scores are $2,4,6,8$. Between any two selected starts the score stays strictly above the earlier selected value. The starts can be unevenly spaced. Each progression itself has every reading and exactly equal gaps.

The [earlier argument](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-10) forced at least a constant times $\sqrt d$ selected starts under an assumed square-root cap. To contradict that cap using a chain we need to beat every fixed multiple of $\sqrt d$.

## All three-letter rules

Choose three letters and one fixed replacement for each letter. Apply the replacements simultaneously and repeat. Finally turn each letter into a string of colours. A rule is primitive if some fixed number of rounds makes every letter produce all three.

[Every primitive substitution on three letters](ThreeLetters.pdf) proves

$$
                     \limsup_{d\to\infty}\frac{D_x(d)}{\sqrt d}=\infty
$$

for every signing covered by such a rule. The three replacement lengths can be different, as can the lengths of the colour strings. The statement allows a different tiling of a tail at every level. If every step separately has finite discrepancy, then for **each** $B>0$ we can choose an arbitrarily large step and one length that give chains longer than $B\sqrt d$ on one residue. Each selected score gains exactly two. If a step already has infinite discrepancy, every multiple of it has infinite discrepancy too.

Earlier proofs covered [equal replacement lengths](https://devsingh05.github.io/math/progression-structures/checkpoints/Mixed.pdf) and [irrational growth](https://devsingh05.github.io/math/progression-structures/advances/Irrational.pdf). The remaining case has two integer growth rates whose powers never coincide. Looking at both rates at the same level hides the slower one. We look ahead just far enough for the slower rate to catch up. The ratio can approach an irrational number. At that scale a finite count of independent coefficients rules out the remaining unknown series. Section 7 gives a stronger estimate at prime steps when both rates occur and every individual step has finite discrepancy.

[Three cycles suffice on any alphabet](Cycles.pdf) works with the graph obtained by joining the end of one letter to the start of the next for each allowed adjacency. At most three independent cycles suffice. The coding may read a fixed number of consecutive letters and output a different colour string for each window. One consequence uses the number $p(n)$ of distinct legal blocks of length $n$. For primitive substitutions it suffices to have $p(n+1)-p(n)\le2$ at even one length.

[Substitutions without primitivity](Spacers.pdf) removes primitivity for a signing built from growing coded iterates on at most three letters. The rules and the final coding may erase letters. The proof also covers every **nonprimitive** rule on four letters. The key point is that if every step separately had finite discrepancy, two growing pieces could not be separated by two different strings of colours in the repeated construction. For different lengths, a suitable choice of step would give one extra reading in every residue and reverse all the parities.

## Longer chains at nearly every step

[Fourier mass and long chains](Flat.pdf) gives a test on the words that occur in a colouring. For instance take a word $w$ of $N$ signs and form

$$
       L(w)=\frac1{\sqrt N}\int_0^1
                 \left|\sum_{j=0}^{N-1}w_j e^{2\pi ijt}\right|\,dt.
$$

If there are arbitrarily long words with $L(w)$ bounded below by a fixed positive number, the test applies. It also allows probability distributions over words, as specified in the paper.

[Long chains at nearly every step](Broad.pdf) shows that under this condition, for each fixed $B>0$, the steps where $D_x(d)\le B\sqrt{d\log d}$ have logarithmic density zero. That means their total weight through $X$, giving step $d$ weight $1/d$, is $o(\log X)$. If every individual discrepancy is finite, we can force chains longer than $B\sqrt{d\log d}$ on a single row outside such an exceptional set. At prime steps the paper also gives a separate estimate for lengths through a constant times $p\log\log p$. The hypothesis covers all positive-entropy signings and some with zero entropy. There is no proof that it holds for arbitrary signings.

## Two other directions

[One origin for many rising progressions](Fans.pdf) gives simultaneous chains on order $\log X$ different steps under a square-root cap. The steps can share a length and a terminal origin. We can even prescribe which colour leads on each of the chosen rows. This does not add the gains of different rows to one another.

[Products of unitary matrices along a rotation](Matrices.pdf) rules out another family of signings, obtained by following a rotation and multiplying a sequence of unitary matrices in order. The rotation condition includes all badly approximable angles and almost every angle. The regularity and coding assumptions are in Theorem 1.

These are research drafts without external peer review. The [verification guide](Checks.md) separates the checks in Lean from the written mathematics.
