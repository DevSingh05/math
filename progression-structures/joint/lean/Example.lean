import Mathlib.Tactic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace ThreeWords
open Matrix

instance : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev K := ZMod 7
def M : Matrix (Fin 3) (Fin 3) K := !![4,1,2; 3,3,2; 3,2,4]
def L : Fin 3 → K := ![2,2,2]
def A : Fin 3 → K := ![-1,1,-1]

theorem det : M.det = (20:K) := by
  rw [Matrix.det_fin_three]
  decide

theorem injective (n : ℕ) : Function.Injective ((M ^ n).mulVec) := by
  have hm : IsUnit M.det := by rw [det, isUnit_iff_ne_zero]; decide
  exact Matrix.mulVec_injective_of_isUnit (by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_pow]
    exact hm.pow _)

theorem independent (n : ℕ) (r s : K)
    (h : r • (M ^ n).mulVec L + s • (M ^ n).mulVec A = 0) : r = 0 ∧ s = 0 := by
  have hv : r • L + s • A = 0 := by
    apply injective n
    rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_zero, h]
  have h₀ := congrFun hv 0
  have h₁ := congrFun hv 1
  simp [L,A] at h₀ h₁
  have sol : ∀ a b : K, a*2 + -b = 0 → a*2+b = 0 → a=0 ∧ b=0 := by decide
  exact sol _ _ h₀ h₁

end ThreeWords

#print axioms ThreeWords.det
#print axioms ThreeWords.injective
#print axioms ThreeWords.independent
