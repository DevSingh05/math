# A lower bound for arithmetic progression discrepancy at large steps

Dev Pratap Singh · 30 December 2026 · Seventh edition

[Paper](Chords.pdf) · [Theorem 9 online](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-9) · [Theorem 10 online](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-10) · [Verification](REPRODUCE.md)

Colour the nonnegative integers red and blue. Start anywhere, take every $d$th integer, and stop after a finite number of readings. For arbitrarily large $d$, one colour must lead by more than $1.2580504\sqrt d$ on a single progression of between $d$ and $Kd$ terms.

## How long can a gain last?

Keep the step and the number of terms fixed. Advance the whole progression by one reading. A sign leaves on the left, another enters on the right, and the score changes by zero or two points in either direction.

Suppose a colouring keeps every absolute score within $C\sqrt d$. Theorem 10 lets us start with a score above $\sqrt d$ and reach a score higher by more than $0.172\sqrt d$. The score keeps at least that much of the gain for a stretch of at least $c d/\log^2 d$ consecutive advances. **At every intermediate start the score is strictly higher than where we began.** There can be dips from an intermediate peak.

There are at least $c\sqrt d$ selected starts on one residue row, ordered so that their scores strictly increase. They may be spaced unevenly. They lead to the same high stretch, where we can move the two endpoints independently over a whole square of choices.

The proof finds a stretch of high scores, then works backwards. Subtract a line of small positive slope from the score. After the last crossing of a threshold, choose the lowest remaining point. Adding the line back guarantees a gain at every later start through the chosen stretch.

This differs from [consecutive two-point gains](https://devsingh05.github.io/math/progression-structures/advances/Wings.pdf), where every move helps but the growth rate of the number of moves is unknown. Neither argument shows that the multiplier must be unbounded.

## Where the numerical improvement comes from

The general multiplier rises by 0.0000004. Both graph scans are unchanged. We retain more precision in an earlier rational upper estimate and count medium-sized continued-fraction digits as well as the very large ones. Theorem 9 counts the number of distinct successful steps through $X$ in every sign word of length at least $LX^2$, for sufficiently large $X$.

- At 1.2580504 the count exceeds $X^{1/4+2\cdot10^{-12}}$.
- At 1.25805 it exceeds $X^{1/4+10^{-10}}$.

These small changes in the exponent are asymptotic. They give no practical estimate for short words.

The [interactive comparison](https://devsingh05.github.io/math/results/progression-discrepancy/#proof-margin) uses integer arithmetic. Lean checks 26 selected statements for this edition. The complete proof is a research draft without external peer review.
