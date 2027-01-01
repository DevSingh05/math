import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Propagation from the tangential cap bound. The functions F contain
suprema of normal and tangential derivatives, weighted by one and
one-half powers of the depth per derivative, respectively. -/
open Set
noncomputable section
namespace Weyl.Cascade

/-- Integrate the transverse estimate from the sheet where the variation
vanishes. The segment has length at most U. -/
theorem through_depth {f : ℝ → ℂ} {u U D : ℝ} (hu : 0 ≤ u) (hU : u ≤ U)
    (hd : 0 ≤ D) (hf : Differentiable ℝ f) (hz : f 0 = 0)
    (hb : ∀ v ∈ Icc 0 U, ‖deriv f v‖ ≤ D) :
    ‖f u‖ ≤ U * D := by
  have H := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_ : x ∈ Icc 0 U) => hf x) hb (convex_Icc 0 U)
    (show (0:ℝ) ∈ Icc 0 U from ⟨le_rfl,hu.trans hU⟩) (show u ∈ Icc 0 U from ⟨hu,hU⟩)
  rw [hz,sub_zero,sub_zero,Real.norm_of_nonneg hu,mul_comm] at H
  exact H.trans (mul_le_mul_of_nonneg_right hU hd)

/-- j indexes the five components and l the maximum tangential order.
If B dominates all scaled sources, C times B bounds the next component.
The second condition allows any coupling from indices ≥ j-1 into j+1. -/
structure Estimates (F : ℕ → ℕ → ℝ) (L : ℕ) (h M C : ℝ) : Prop where
  initial : ∀ j ≤ 4, ∀ l ≤ L, F j l ≤ C * M
  transverse : ∀ j < 4, ∀ l < L, ∀ B : ℝ,
    (∀ i ≤ 4, j ≤ i → h * F i (l+1) ≤ B) →
    (∀ i ≤ 4, j ≤ i+1 → h^2 * F i l ≤ B) →
    h^4 * M ≤ B → F (j+1) l ≤ C * B

variable {F : ℕ → ℕ → ℝ} {L : ℕ} {h M C : ℝ}

theorem improve (E : Estimates F L h M C) (hh : 0 ≤ h) (ho : h ≤ 1)
    (hp : 0 ≤ M) (hc : 1 ≤ C) (k : ℕ) :
    ∀ j ≤ 4, ∀ l, k+l ≤ L → F j l ≤ C^(k+1) * M * h^(min k j) := by
  have hc' : 0 ≤ C := zero_le_one.trans hc
  induction k with
  | zero =>
    intro j hj l hl
    simpa using E.initial j hj l (by omega)
  | succ k ih =>
    intro j hj l hl
    cases j with
    | zero =>
      have hi := E.initial 0 (by omega) l (by omega)
      simp only [min_zero, pow_zero, mul_one]
      exact hi.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by omega)) hp)
    | succ j =>
      let A := C^(k+1) * M
      have hA : 0 ≤ A := by unfold A; positivity
      have bnd := E.transverse j (by omega) l (by omega) (A * h^(min (k+1) (j+1)))
      rw [show C ^ (k.succ+1) = C*C^(k+1) by rw [pow_succ'],mul_assoc,mul_assoc,← mul_assoc (C^(k+1)) M]
      apply bnd
      · intro i hi hij
        apply (mul_le_mul_of_nonneg_left (ih i hi (l+1) (by omega)) hh).trans
        rw [mul_left_comm, ← pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh ho (by omega)) hA
      · intro i hi hij
        apply (mul_le_mul_of_nonneg_left (ih i hi l (by omega)) (sq_nonneg h)).trans
        rw [mul_left_comm, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh ho (by omega)) hA
      · rw [mul_comm]
        exact mul_le_mul (le_mul_of_one_le_left hp (one_le_pow₀ hc))
          (pow_le_pow_of_le_one hh ho (by omega)) (by positivity) hA

theorem hierarchy (E : Estimates F L h M C) (hh : 0 ≤ h) (ho : h ≤ 1)
    (hp : 0 ≤ M) (hc : 1 ≤ C) {j l : ℕ} (hj : j ≤ 4) (hl : j+l ≤ L) :
    F j l ≤ C^(j+1) * M * h^j := by
  simpa using improve E hh ho hp hc j j hj l hl

#print axioms through_depth
#print axioms improve
#print axioms hierarchy
end Weyl.Cascade
