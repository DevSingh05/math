# OEIS A189409 is not always squarefree

[A189409](https://oeis.org/A189409): a(n) = (p₁p₂⋯pₙ)² + 1, the square of the n-th primorial plus one.

The OEIS entry (John M. Campbell, 2011) says: *"It is unknown whether or not numbers in this
sequence are always squarefree."* In
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) this is
`OeisA189409.conjecture_1 : ∀ n, Squarefree (a n)`, tagged `research open, question`.

**The answer is no.**

    a(9) = 223092870² + 1 = 49770428644836901 = 29² · 53 · 1116604864937

Check by hand: 223092870 ≡ 800 (mod 841), and 800² + 1 = 640001 = 841 · 761.

## Lean proof

[`OeisA189409/NotSquarefree.lean`](OeisA189409/NotSquarefree.lean) proves

```lean
theorem OeisA189409.not_forall_squarefree : ¬ ∀ n : ℕ, Squarefree (a n)
```

where `a` is imported unchanged from formal-conjectures (commit `9097e2f`). The proof computes
`Nat.kthPrimorial 9 = 223092870`, hence `a 9 = 49770428644836901`, and shows `29 * 29 ∣ a 9`.

`#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`: it is checked by the
Lean kernel alone, with no `sorry` and no `native_decide`.

    lake exe cache get
    lake build

`python3 verify.py` re-checks the arithmetic with plain integers and no libraries.

## Notes

- a(0), …, a(8) are squarefree (full factorisations), so n = 9 is the first failure.
- For n ≤ 1000 and primes q < 2·10⁷, (q, n) = (29, 9) is the only case of q² | a(n).
- The second question in the OEIS entry (infinitely many primes in the sequence) is untouched.

## Prior work

This counterexample is not new. It was first found, and proved in Lean, by the OEIS Open benchmark:
T. Adamczewski, *OEIS Open: How many conjectures can language models turn into theorems?*,
[arXiv:2608.11941](https://arxiv.org/abs/2608.11941) (August 2026), with results at
[epoch-research/LeanOpenProblems-results](https://github.com/epoch-research/LeanOpenProblems-results)
(runs `*/oeis_a189409_conjectures`). Credit for the result belongs there.

I came across it independently on 2026-11-26 in a computational screen, before finding that work.
This repository proves the statement exactly as it is written in formal-conjectures, so that its
`research open` tag can be updated.

The proof here was written with AI assistance (Claude) and is checked by the Lean kernel.
