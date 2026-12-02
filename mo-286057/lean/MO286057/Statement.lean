/-
MathOverflow 286057 (a): exactly k-tuple-uniform random permutations for which
`M ∪ π(M)` has only small components.   STATEMENT FILE (no proofs here).
The proof is `MO286057.main : MainStatement` in `Main.lean`.

Design choices
* Vertices: `Fin N`.  (The core of the proof, `MO286057.core`, works for any finite linearly
  ordered vertex type `V`; the order is only used to pick one endpoint of each red edge.)
* The perfect matching `M` is a `SimpleGraph (Fin N)` in which every vertex has exactly one
  neighbour (`IsPerfectMatchingGraph`).  This is the textbook definition and needs no encoding.
  (`N` even is then automatic; the hypothesis `Even N` is kept only to mirror the written
  statement.)  In the proof `M` is converted to the fixed-point-free involution "partner of".
* The distribution is a weight function `μ : Perm (Fin N) → ℚ` with `μ ≥ 0` and total mass 1
  (`IsProbabilityWeight`).  Rational weights make "probability exactly `1/(N)_j`" a literal
  equation in `ℚ`; no measure theory is involved.
* Ordered `j`-tuples of distinct vertices are embeddings `Fin j ↪ Fin N`; the event `π a = b`
  is `∀ i, π (a i) = b i`; `(N)_j` is `Nat.descFactorial N j`.
* `π(M)` is `M.map π.toEmbedding` (edges `{π x, π y}` for `{x, y} ∈ M`); the union graph is
  the lattice join `M ⊔ M.map π`; a component is a `SimpleGraph.ConnectedComponent` and its
  number of vertices is `Nat.card c.supp`.  "For every outcome" = for every `π` with `μ π ≠ 0`.
-/
import Mathlib

namespace MO286057
open Equiv

/-- A simple graph is a perfect matching: every vertex has exactly one neighbour. -/
def IsPerfectMatchingGraph {V : Type*} (M : SimpleGraph V) : Prop :=
  ∀ v, ∃! w, M.Adj v w

/-- `μ` is a probability distribution with rational weights. -/
def IsProbabilityWeight {α : Type*} [Fintype α] (μ : α → ℚ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

/-- Exact uniformity on ordered tuples of at most `k` distinct points:
`P(π a = b) = 1/(|V|)_j` for all `j ≤ k` and all injective `a b : Fin j → V`. -/
def TupleUniform {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (μ : Perm V → ℚ) : Prop :=
  ∀ j ≤ k, ∀ a b : Fin j ↪ V,
    ∑ π with (∀ i, π (a i) = b i), μ π = 1 / ((Fintype.card V).descFactorial j : ℚ)

/-- Every connected component of `M ∪ π(M)` has at most `B` vertices. -/
def ComponentsBounded {V : Type*} (M : SimpleGraph V) (π : Perm V) (B : ℕ) : Prop :=
  ∀ c : (M ⊔ M.map π.toEmbedding).ConnectedComponent, Nat.card c.supp ≤ B

/-- **Main theorem (statement).** -/
def MainStatement : Prop :=
  ∀ (k N : ℕ), 1 ≤ k → Even N → k ≤ N →
  ∀ M : SimpleGraph (Fin N), IsPerfectMatchingGraph M →
    ∃ μ : Perm (Fin N) → ℚ,
      IsProbabilityWeight μ ∧ TupleUniform k μ ∧
      ∀ π, μ π ≠ 0 → ComponentsBounded M π (4 * (k / 2) + 2)

end MO286057
