# Prescribing cyclic Selmer growth with trivial Galois action

Dev Pratap Singh · 28 December 2026 · Preprint

Let E be an elliptic curve over a global field K. Assume that p is odd and invertible in K, that E[p] is absolutely irreducible and that its Galois image contains −I. Let q be a positive power of p. Divide the base primary Selmer group by its maximal divisible subgroup. Call the resulting finite group A and let c be its minimum number of generators.

## The classification

In a cyclic degree q extension with trivial action on the full primary Selmer group, the old finite cyclic factors grow in order by q. The remaining factors form a double B ⊕ B killed by q. Conversely every such B occurs, with equality of points and explicit transition maps at all intermediate fields. Theorem 1 needs no finiteness assumption on the base Tate–Shafarevich group.

If c is positive and B needs m generators, exactly m + c/2 ramified places suffice and are necessary under the specified splitting. This includes curves of positive rank. When c is zero and exactly one factor of B has order q, the general bounds can still differ by one place.

## The density

Theorem 2 counts successes with no added factors and positive c. It samples distinct places split in a specified field of unit radicals, with independent uniform primitive local characters. When c is two, it gives the absolute density among all single places as well. Corollary 5 also counts all fields with the minimum number of ramified places, allowing partial inertia and retaining the specified splitting at exceptional places. The ordering is by the ramified places as in Theorem 2.

For p = 3, q = 9, two old cyclic factors and divisible corank one, the relative proportion among places split in the larger field F is 32/6561. The denominator depends on which splitting conditions are imposed.

## Reproduction

Compile Selmer-Prescription.tex three times with pdfLaTeX. Run the finite checks with Python 3.10 or later and assertions enabled.

    python3 Check-Selmer.py

The checks enumerate finite matrix, cochain and norm identities. They do not compute Selmer groups for individual curves or formally verify the proof. The manuscript cites the earlier work on fixed groups, abstract elementary divisors and Frobenius commutators.
