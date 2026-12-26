# Karapetyan–Hambardzumyan Question 1.2 · irreducibility of xⁿ + (1−x)ⁿ + aⁿ

**Status: partial result.** Question 1.2 of [Karapetyan and Hambardzumyan, arXiv:2510.00020](https://arxiv.org/abs/2510.00020) asks whether
$$K_{a,n}(x)=x^n+(1-x)^n+a^n$$
is irreducible over $\mathbb Q$ for every rational $a\notin\{0,1,-1\}$. The general question remains open. Here:

- **Theorem A.** For each fixed $n\ge5$ and number field $k$, all but finitely many $a\in k$ give the full Galois group $C_2\wr S_{\lfloor n/2\rfloor}$. So for each $n\ge5$ there are at most finitely many reducible cases. This is ineffective (it uses Faltings's theorem).
- **Theorem B.** The answer is yes for every allowed rational $a$ when $2\le n\le21$ and when $n\in\{26,39\}$. The smallest exponent not covered is 22.

The full argument is in [STATUS.md](STATUS.md), with one note per hard exponent: [Ninth.md](Ninth.md) (9), [Twelve.md](Twelve.md) (12), [Thirteen.md](Thirteen.md) (13), [Powers.md](Powers.md) (14, 15, 21), [Sixteen.md](Sixteen.md) (16), [Seventeen.md](Seventeen.md) and [Folded17.md](Folded17.md) (17), [Eighteen.md](Eighteen.md) (18), [Nineteen.md](Nineteen.md) (19), [Twenty.md](Twenty.md) (20), [TwentySix.md](TwentySix.md) (26), [ThirtyNine.md](ThirtyNine.md) (39).

## How it works

A root $x$ gives the point $[x:1-x:a]$ on the Fermat curve $X^n+Y^n+Z^n=0$, defined over $\mathbb Q(x)$. A factorization would therefore give a low-degree point, or a rational divisor of a special shape, on a Fermat curve or one of its quotients. Small exponents follow from published classifications of low-degree points on Fermat curves (Gross–Rohrlich, Tzermias, Klassen–Tzermias, Kraus, Ishitsuka–Ito–Ohshita, Aigner). Larger exponents use quotient curves whose Jacobians have known rank one (Faddeev, Gross–Rohrlich, McCallum, McCallum–Tzermias), followed by p-adic (Chabauty–Coleman-type) integration and finite sieves at auxiliary primes. Exponent 17 also uses a Frey elliptic curve and level lowering.

## What has been checked, and what has not

- **Exact computations:** the 14 Python checkers (`check.py`, `nine.py`, `twelve.py`, `local13.py`, `powers.py`, `sixteen.py`, `double13.py`, `triple13.py`, `seventeen.py`, `coleman17.py`, `eighteen.py`, `nineteen.py`, `twenty.py`, `picard.py`) all pass with Python 3 and SymPy. The longest takes about a minute. Run them from this folder (`nine.py` reads `STATUS.md`). If `coleman17.py` fails with a `gmpy2.mpz` error, run it as `SYMPY_GROUND_TYPES=python python3 coleman17.py`.
- **Lean 4:** `Identities.lean`, `Ninth.lean` and `Thirteen.lean` compile against Mathlib with no `sorry` and only standard axioms. They check selected algebraic identities and inequalities, not the main theorems.
- **Not machine-checked:** the monodromy and specialization arguments, the rank inputs taken from the literature, the p-adic integration and precision estimates, and the level-lowering step. These are written mathematics and **have not been independently reviewed**.

## Prior work

The question comes from [arXiv:2510.00020](https://arxiv.org/abs/2510.00020) (v4, May 2026), which proves irreducibility for some families of $a$ (for example $v_2(a)=-1$) but no fixed exponent for all $a$. The earlier paper [arXiv:2503.22421](https://arxiv.org/abs/2503.22421) states the conjecture. No citing papers were found (Semantic Scholar, 20 Dec 2026), and nothing on Left to Solve covers Question 1.2: its entry for this paper targets the related Mirimanoff conjecture. Priority confirmation is pending.

Found with AI assistance, then given a separate AI check.
