# Can one signing keep every progression balanced?

Dev Pratap Singh · 28 December 2026 · Research proofs for review

[Eight proofs in one PDF](https://devsingh05.github.io/math/progression-structures/individual/Continuum.pdf) · [Source and checks](https://devsingh05.github.io/math/progression-structures/individual/Individual.zip) · [Verification](Checks.md)

Write a sequence of plus and minus signs. Choose a positive integer $d$, start anywhere, and read every $d$th sign. Let $D_x(d)$ be the greatest absolute lead either sign can build up, over every start and every finite length.

The question in [Erdős problem 177](https://www.erdosproblems.com/177) at the square-root endpoint is whether a single infinite sequence can satisfy $D_x(d)\le C\sqrt d$ for every $d$ with the same constant $C$.

The [neighbouring-step theorem](https://devsingh05.github.io/math/results/progression-structures/note/words/walk/) needs a family with exponentially many different words. Here we study individual signings directly. The results below rule out several constructions even if they have zero entropy. **Whether an unrestricted signing exists remains open.**

## Three letters, no power-of-two cutoff

Choose three letters. Replace each by a string of exactly $2^a$ letters for some fixed integer $a\ge1$. Assume the rule is primitive, meaning that some common number of rounds makes each letter produce all three. Finally, turn the letters into any three nonempty strings of signs. These strings can have different lengths.

For every signing covered by the rule, the proof gives

$$
\limsup_{d\to\infty}\frac{D_x(d)}{\sqrt d}=\infty.
$$

The precise coverage condition is that at every level some tail can be put together from the three coded words at that level. Both the tail and the tiling may change with the level.

[Three letters at every dyadic image length](Dyadic.pdf) covers 16, 32, 64 and every larger power of two. The [earlier proof for eight](https://devsingh05.github.io/math/results/progression-structures/note/words/uniform/) used a search over more than a billion ordered rules. This argument needs no enumeration.

### Why following a single coefficient was risky

The earlier calculation tracked a nonzero coefficient in a polynomial that records the positions of signs. In the general case, a term already present in the previous expression can contribute at the very position we wanted to track. Ignoring it would leave a gap in the proof.

The repair takes the reciprocal of the quotient and shifts the exponent where the collision happens to zero. An entire interval of coefficients then follows a simple additive rule. The proof uses two separated groups of powers of two to rule out an unwanted cancellation. An argument with matrices whose entries are constant along each anti-diagonal recovers a rational formula. This makes it possible to use the [earlier result on products at two rates](https://devsingh05.github.io/math/progression-structures/equal-eight/Scalar.pdf).

[Growth rates with a common base](CommonBase.pdf) gives an additional restriction when the common replacement length has several prime factors. It does not cover every common length.

## Even the rule can change

Take a bounded number of different sign words at each level. Make each word at the next level by concatenating words at the current one. The rule may be changed at every level, with no requirement of repetition or randomness.

[Changing the rule at every scale](Flexible.pdf) excludes the square-root bound if the lengths at level $n$ satisfy

$$
H\ell_{n,i}=q_n^2 w_{n,i}+q_n v_{n,i}.
$$

Here $H$ is a fixed positive integer. The coefficients are uniformly bounded integers with $w_{n,i}>0$. The $q_n$ can be positive reals tending to infinity with a bounded upper ratio $q_{n+1}/q_n$. The same tail coverage requirement applies. [Moving the cuts](Errors.pdf) shows that uniformly bounded additive errors in this length formula are harmless too.

[Try changing the rule](https://devsingh05.github.io/math/results/progression-structures/#tile-walk) on a small example. Two words start at lengths 12 and 4. Each new word takes three copies of itself and one of the other. Whatever the order, their lengths after $n$ rounds are $8\cdot 4^n+4\cdot 2^n$ and $8\cdot 4^n-4\cdot 2^n$. This fits the theorem with $q_n=2^n$.

[The two-rate argument](Critical.pdf) first treats a fixed primitive substitution on any finite alphabet. It includes a version that tests lengths around cycles, allowing certain errors in the lengths. [Unequal growth rates](Normal.pdf) gives a separate restriction on the distribution of spectral frequencies. It requires an extra hypothesis to rule out a signing.

## Reading signs from a Gaussian process

Suppose someone gives you the entire record of a stationary Gaussian process, past and future. Use any fixed measurable rule to output a sign, and shift the record to get the next sign. There is no restriction on how far the rule can look, or on the dependence between Gaussian observations.

[Sign codings of Gaussian processes](Gaussian.pdf) rules out this construction almost surely. In fact, almost every path eventually needs a positive fraction of its signs changed to meet any fixed square-root cap on long finite prefixes. The fraction can depend on the cap and the path. A specially selected exceptional path is outside this conclusion.

[What a Gaussian observation can predict](Range.pdf) asks a different question. The Gaussian record need not generate the signing. It can be correlated with the signs in any jointly stationary way. Suppose the signing obeys even the weaker requirement that every sum of step $d$ has mean square at most $Cd$.

Then the conditional probability of a plus sign given the record either stays at one half or has an entire interval as its closed support. For instance, a prediction taking only the two values 30% and 70% is impossible. The proof gives a quantitative bound on the probability of visiting any small interval in the interior. The distribution of that probability may have atoms. In contrast, if the Gaussian observation is ergodic, the conditional law of the entire signing has no atoms. Neither assertion establishes independence.

The unrestricted large-step [numerical multiplier](https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-6) remains 1.25661. These proofs address which signings could keep the ratio bounded. They do not increase that number.

## Review status

Separate reviews found and corrected the coefficient issue described above. The proofs are research drafts with no external peer review. Lean checks selected parts of the arguments. [What was checked](Checks.md) gives the exact scope and reproduction commands.
