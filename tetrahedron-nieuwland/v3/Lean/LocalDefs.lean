import SharpNumber
import Labels
noncomputable section
namespace Tetra.Spike
open Real
def atPeak (E : Edges) : Prop := ∃ σ : Equiv.Perm I,
  let e := ordered E σ
  e 0 3 = 1 ∧ e 1 3 = 1 ∧ e 2 3 = 1 ∧ e 0 1 = M ∧ e 0 2 = M ∧ e 1 2 = M
def target (a : ℝ) := goal+C*(1-a)
def Attains (E : Edges) (a : ℝ) : Prop :=
  ∃ s : ℝ, Fits E s ∧ target a ≤ s ∧ (s ≤ target a → atPeak E)
structure LocalData (E : Edges) (m : ℝ) : Prop where
  range : 0.280725 ≤ m ∧ m ≤ 0.300724
  base : E 0 1 = m
  side : m ≤ E 0 2 ∧ E 0 2 ≤ m+0.01
  other : m ≤ E 1 2 ∧ E 1 2 ≤ m+0.01
  u : 0.99 ≤ E 0 3 ∧ E 0 3 ≤ 1
  v : 0.99 ≤ E 1 3 ∧ E 1 3 ≤ 1
  w : 0.99 ≤ E 2 3 ∧ E 2 3 ≤ 1
  cmp : E 1 3 ≤ E 0 3
  long : E 0 3 = 1 ∨ E 2 3 = 1
end Tetra.Spike
