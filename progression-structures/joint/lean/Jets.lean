import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The return-loop calculation and the linear time per Taylor order
in the substitution argument. -/

namespace Jets
open Polynomial

/-- A common boundary potential modulo a polynomial gives divisibility
of every commutator of two loops at that boundary. -/
theorem commutator (A B C F G J : ℤ[X])
    (hA : C ∣ A - F * J) (hB : C ∣ B - G * J) :
    C ∣ G * A - F * B := by
  have h := dvd_sub (dvd_mul_of_dvd_right hA G) (dvd_mul_of_dvd_right hB F)
  rwa [show G * (A - F * J) - F * (B - G * J) = G*A-F*B by ring] at h

theorem first (m : ℕ) (hm : 0 < m) :
    (taylor (1:ℤ) (X^m-1)).trailingCoeff = (m:ℤ) := by
  let p : ℤ[X] := (X+1)^m-1
  have he : taylor (1:ℤ) (X^m-1) = p := by simp [p]
  have h₀ : p.coeff 0 = 0 := by simp [p, coeff_X_add_one_pow]
  have h₁ : p.coeff 1 = (m:ℤ) := by simp [p, coeff_X_add_one_pow, coeff_one]
  have hne : p.coeff 1 ≠ 0 := by rw [h₁]; positivity
  have hu := natTrailingDegree_le_of_ne_zero hne
  have hl : p.natTrailingDegree ≠ 0 := by
    intro h
    rcases natTrailingDegree_eq_zero.mp h with hz | hz
    · simp [hz] at hne
    · exact hz h₀
  have hd : p.natTrailingDegree = 1 := by omega
  rw [he, trailingCoeff, hd,h₁]

/-- The denominator detected by a prime-power height divides the
first nonvanishing integer Taylor coefficient. -/
theorem detect (K : ℤ[X]) (m : ℕ) (hm : 0 < m) (h : X^m - 1 ∣ K) :
    (m:ℤ) ∣ (taylor 1 K).trailingCoeff := by
  obtain ⟨q,hq⟩ := h
  rw [hq, taylor_mul, trailingCoeff_mul, first m hm]
  exact dvd_mul_right _ _

/-- Stabilization still works for a moving target subspace, when it
moves under the same linear operator as the error. -/
theorem lift_step {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (L : Module.End ℚ V) (B : Submodule ℚ V) (w : V) (n : ℕ)
    (h : (L ^ n) w ∈ B.map (L ^ n)) :
    (L ^ Module.finrank ℚ V) w ∈ B.map (L ^ Module.finrank ℚ V) := by
  obtain ⟨b,hb,he⟩ := h
  have hk : b-w ∈ LinearMap.ker (L ^ n) :=
    LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self])
  have h' := Module.End.ker_pow_le_ker_pow_finrank L n hk
  refine ⟨b,hb,?_⟩
  simpa only [map_sub, sub_eq_zero] using LinearMap.mem_ker.mp h'

end Jets

#print axioms Jets.commutator
#print axioms Jets.first
#print axioms Jets.detect
#print axioms Jets.lift_step
