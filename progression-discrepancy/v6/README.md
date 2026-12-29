# A lower bound for arithmetic progression discrepancy at large steps

Dev Pratap Singh · 29 December 2026 · Sixth edition

[Paper](Chords.pdf) · [Theorem 8 online](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-8) · [Reproduction guide](REPRODUCE.md) · [Earlier editions](https://devsingh05.github.io/math/results/progression-discrepancy/#history)

Colour the nonnegative integers red and blue. Pick a start and read every $q$th number. For arbitrarily large $q$, one colour must lead by more than

$$
                         1.25805\sqrt q
$$

on a single progression with between $q$ and $Kq$ terms. The constant $K$ is absolute. Each gap is exactly $q$.

Theorem 8 retains the finite count from the previous edition. In every word of length at least $LX^2$ for sufficiently large $X$, more than $X^{1/4+10^{-14}}$ distinct steps through $X$ work. The density conclusion under a uniform square-root cap also survives.

## Why the new comparison helps

Consider step 20. It is a whole progression in the comparison starting at 20, one of the two halves at step 10, and one of four parts at step 5. We can use all three observations if we split the weight of step 20 between them. The same rule works after doubling 20 as many times as we like.

The old proof ended each group after six doublings. The new one lets the groups overlap. This changes one of the two numbers in the comparison and gets past the earlier ceiling of 1.256619. The earlier multiplier was 1.256618. [Try the two estimates](https://devsingh05.github.io/math/results/progression-discrepancy/#proof-margin).

The multiplier is still a fixed number. Whether every colouring must have unbounded normalized discrepancy remains open.

The vertex calculations use rational arithmetic. Both graph runs matched the earlier records. Lean checks 25 selected statements for this edition. The full proof is a research draft without external peer review.
