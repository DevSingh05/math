# What can the spectrum tell us about one row?

Dev Pratap Singh · 30 December 2026 · Research drafts for review

[Seven papers in one PDF](https://devsingh05.github.io/math/progression-structures/rows/RowEntropy.pdf) · [Source archive](https://devsingh05.github.io/math/progression-structures/rows/RowEntropy.zip) · [Verification](Checks.md) · [Compare two sign words](https://devsingh05.github.io/math/results/progression-structures/#same-spectrum)

Imagine knowing, for every distance, how often two signs that far apart agree. Could you tell which step produces a large score?

At step 128, two finite words of 16,512 signs give a first warning. Every lag has exactly the same count of agreeing pairs in both words. One word has 128 consecutive plus signs along a progression of that step. In the other, every progression at that step has absolute score at most 36. The [interactive comparison](https://devsingh05.github.io/math/results/progression-structures/#same-spectrum) lets you change the residue and follow both scores.

The infinite version goes further. It gives a choice between a large score and a small one at each of infinitely many steps, without changing a single limiting correlation.

## The question and the measurement

In a signing $x$, sum every $d$th sign for any finite number of readings, starting anywhere. Write $D_x(d)$ for the supremum of the absolute sums. Can one signing have $D_x(d)\le C\sqrt d$ for one constant and every $d$? This part of [Erdős problem 177](https://www.erdosproblems.com/177) remains open. The [general multiplier here](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-9) remains 1.2580504 in the limit superior.

There are two different entropies to keep track of.

- **Word entropy** measures the exponential growth rate of the number of ordinary consecutive blocks. Zero word entropy allows that number to grow subexponentially.
- **Row entropy** here is an entropy of eigenvalues. Pick a starting position in a long interval and read $R$ signs at step $q$ to form a column $w$. Average $ww^\top/R$. Its eigenvalues sum to one. Their entropy $S_{q,R}$ is largest when all the eigenvalues equal $1/R$. It then equals $\log R$, in the units of the chosen logarithm.

The spectrum records all two-point correlations and therefore determines these matrices for limiting window laws. It says much less about which individual rows occur. A singular continuous spectrum puts the Fourier mass on a set of total length zero, with no mass at single frequencies.

A proposed square-root bound forces zero word entropy and singular continuous coordinate spectra. The [earlier count across steps](../cascade/README.md) also forces entropy at least $\log R-o(\log R)$ for most $q$ between $R$ and $2R$. It was tempting to look for a contradiction among those three demands. They can all hold together.

## What breaks the proposed contradiction?

[The same spectrum and different progression scores](Twins.pdf) gives two uniformly recurrent signings with identical limiting correlations at every lag. Each has finite discrepancy at every fixed step. At infinitely many common steps $q$, the first has a monochromatic progression of length $q^{2/3}$ while every score in the second is at most $q^{1/3+o(1)}$ in absolute value. Both signings have large scores at other steps. Even the complete spectrum cannot locate the large row in this pair.

The mechanism is a reversal. Make signed copies of a word using a second word to choose the signs. Reading the second word backwards preserves the modulus of the word polynomial. On one diagonal, matching signs meet their own copies. Every product on that diagonal is plus one.

[Nearly maximal row entropy with singular spectrum](NearMax.pdf) lets you prescribe a threshold $L(R)$ that tends to infinity as slowly as you like. One signing has $S_{q,R}=\log_2 R-o(1)$ uniformly for **all** $q\ge L(R)$. It has zero word entropy and singular continuous spectrum. Each $D_x(d)$ is finite, and arbitrary finite lower bounds can be prescribed in advance. The construction depends on those choices.

[Nearly maximal rows at spectral dimension one half](Half.pdf) keeps the near-maximal entropy for every $q\ge R$ even when the spectrum is carried by a set of Hausdorff dimension exactly $1/2$. Every short arc of length $s$ has mass at most a constant times $\sqrt s$. Distinct prime periods make it possible to set aside the one piece that can line up repeatedly with the step. That piece costs little entropy and can still hold a long monochromatic progression.

## How close is too close?

[The missing directions in a nearly maximal row](Missing.pdf) finds a finite obstruction that applies to any way of choosing the starting position. Use natural logarithms and write $\Delta=\log R-S_{q,R}$. At length $R=q^2$ a fixed square-root bound requires

$$\Delta\ \ge\ c_C\,\frac{\log q}{q}$$

for all sufficiently large $q$. A deficit at most $O(1/q)$ along unbounded steps would force an absolute score at least a constant times $\sqrt{d\log d}$ on a single intact progression of step $d$ at arbitrarily large $d$. The successful step can be a multiple of $q$. We cannot force the required small deficit in every signing.

[A matching upper bound for the entropy loss on one row](Match.pdf) shows that the logarithm above is real. A random row can satisfy all the square-root constraints on progressions inside it while its entropy loss stays within a constant times $(\log q)/q$. One periodic signing can even satisfy finite tests at many different prime steps simultaneously, attaining this order on average. A separate infinite example attains the sharp order at infinitely many widely separated steps. The infinite problem requires simultaneous control at every length and step.

## What information is still missing?

[How much information does a progression hide?](Hidden.pdf) lets a predictor see the whole state of a periodic clock, or a larger class of systems built from compact group extensions with only rational eigenvalues. Under a square-root bound, a predictor that succeeds with high probability at a fixed advantage still needs nearly $\log_2 R$ additional bits at most comparable steps. In the examples built by signed copies, a sufficiently detailed clock and one extra sign can predict the whole row most of the time. This separates the conditional test from the ordinary row entropy test.

[Flat rows at the vector endpoint](Hecke.pdf) asks whether the inverse-square moment restriction on a spectral measure is enough. For any chosen finite exponent $B\ge1$, a singular continuous measure satisfies that restriction and still has near-maximal row entropy at every large step $q$ through lengths $q^B$. The argument develops the continued-fraction approach of Cinna Davis using a bound of [Clozel, Oh and Ullmo](https://bpb-us-w2.wpmucdn.com/campuspress.yale.edu/dist/5/5177/files/2025/11/hecke.pdf). The resulting complex stationary process is nonergodic. Rounding to signs loses a logarithm in the variance estimate. The simultaneous sign problem is still there.

[What was checked](Checks.md) · [Earlier work on prescribed scores](../cascade/README.md) · [Cinna Davis on the entropy threshold](https://itsdavis.com/solved-conjectures/results/erdos-177-discrepancy/entropy/)
