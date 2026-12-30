# Binary rank functions from simultaneous Selmer groups

Dev Pratap Singh · 30 December 2026 · Preprint

[Read online](https://devsingh05.github.io/math/results/selmer-ranks/read/) · [PDF](Selmer-Ranks.pdf) · [LaTeX](Selmer-Ranks.tex)

## How many primes does a twist need?

Take a collection of subspaces over the two-element field. For each subset of the collection, record the dimension of its sum. Theorem 1 constructs a fixed family of elliptic curves, one per subset. A single squarefree twist realizes the entire list by differences of ordinary dual isogeny Selmer dimensions. Every twist from the specified prime sets gives a list of this form.

Let B be the sum of the individual dimensions, and k the dimension of the sum of all the subspaces. The minimum number of prime factors in this family is exactly B if some linear functional is nonzero on every nonzero subspace in the list. Otherwise it is B + 1. The criterion can be evaluated from the list of dimensions alone.

## A sharp class group bound

For N prime factors, the [Rédei formula](https://arxiv.org/abs/1806.06250) bounds the narrow 4-rank of the real quadratic field by N − 1. With the Selmer profile fixed, the sharp maximum in this family is N − 1 − (B − k) for every feasible positive N. For two identical subspaces of dimension k and N = 2k, this lowers the upper bound from 2k − 1 to k − 1.

## When the extra prime is necessary

Take the three lines in the binary plane. Any nonzero linear functional vanishes on one of the three lines. The minimum is four primes. The paper gives eight curves and the twist

    48049 × 83449 × 946969 × 4977169 = 18898339207579311551761

The dual isogeny Selmer dimensions in binary subset order are 2, 1, 1, 0, 1, 0, 0, 0. Among twists with one prime of each of the four types, ordered by size, this profile has limiting relative frequency 1/64. Theorem 7 computes all fixed-count frequencies. Theorem 8 bounds the error for growing counts.

## Scope and reproducibility

These are isogeny Selmer dimensions in a specified twist family. They do not determine Mordell–Weil ranks. The minimum concerns products of the primes allowed in Section 2.

Run both scripts with Python 3.10 or later, with assertions enabled. They require only the standard library.

- [RankChecks.py](RankChecks.py) checks the explicit prime data, 15,581 rank constructions and Ingleton's inequality on 65,536 ordered quadruples.
- [CountChecks.py](CountChecks.py) compares the complete finite distributions in 39 block configurations with up to six primes. It checks 673 positive coefficients and equality of the supports.

The scripts test finite computations. The general proof is in the paper. Independent AI reviews examined the argument. No formal verification or human peer review is claimed.

## Acknowledgment

The author used AI tools like Astra to perform computations, help develop the proofs and draft the paper.
