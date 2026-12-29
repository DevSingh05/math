import Mathlib.Tactic

/-! Finite counts for the obstruction to prescribing short lists of labels. -/
namespace LocalLabels
open Finset

theorem one_class (m t : ℕ) (h : m ≤ t) :
    m*(m-1) ≤ m*t ∧ (m = 1 ∨ m ≤ m*(m-1)) := by
  constructor
  · exact Nat.mul_le_mul_left m (by omega)
  · by_cases hm : m = 0
    · simp [hm]
    by_cases h1 : m = 1
    · exact Or.inl h1
    right
    simpa using Nat.mul_le_mul_left m (show 1 ≤ m-1 by omega)

theorem row (s : Finset ℕ) (cnt : ℕ → ℕ) (cost : ℕ → ℕ)
    (hs : ∀ i ∈ s, cnt i = 1 → 1 ≤ cost i) :
    ∑ i ∈ s, cnt i ≤ (∑ i ∈ s, cost i) + ∑ i ∈ s, cnt i * (cnt i - 1) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rcases (one_class (cnt i) (cnt i) le_rfl).2 with h|h
  · have := hs i hi h
    omega
  · omega

theorem collision {I J : Type*} (S : Finset I) (P : Finset J)
    (pairs : I → J → ℕ) {L B D : ℕ}
    (hs : ∀ i ∈ S, ∑ p ∈ P, pairs i p ≤ D)
    (hp : ∀ p ∈ P, L ≤ B + ∑ i ∈ S, pairs i p) :
    P.card * L ≤ P.card * B + S.card * D := by
  have h := sum_le_sum hp
  rw [sum_add_distrib, sum_comm] at h
  have g := sum_le_sum hs
  have t := h.trans (Nat.add_le_add_left g _)
  simpa using t

theorem absorb {U D R e : ℝ} (he : 0 ≤ U) (hd : 0 < D)
    (h : U*D ≤ R*D + U*e) (hc : 2*e ≤ D) : U ≤ 2*R := by
  apply le_of_mul_le_mul_right _ hd
  nlinarith [mul_le_mul_of_nonneg_left hc he]

theorem representative {k b err cap η : ℝ} (hη : η < 1)
    (he : err ≤ η*b) (h : (b-2*err)-(k-b) ≤ cap) :
    b ≤ (k+cap)/(2*(1-η)) := by
  apply (le_div_iff₀ (by linarith : 0 < 2*(1-η))).mpr
  linarith

theorem best {N yes no η loss : ℝ} (count : yes+no = N)
    (bound : yes-no ≤ 2*η*N+loss) : yes ≤ (1/2+η)*N + loss/2 := by
  linarith

end LocalLabels
#print axioms LocalLabels.one_class
#print axioms LocalLabels.row
#print axioms LocalLabels.collision
#print axioms LocalLabels.absorb
#print axioms LocalLabels.representative
#print axioms LocalLabels.best
