import Mathlib.Tactic

/-!
The final budget calculation for a matrix of nonnegative incidence
weights. Rows are divisors and columns are the indices in a block.
Every row must have nonzero Euclidean norm.
-/
namespace Terminal
open Finset
variable {Q I : Type*} [Fintype Q] [Fintype I]

theorem column_total (a : Q → I → ℝ) (u : Q → ℝ)
    (hpos : ∀ q, 0 < u q) (hsq : ∀ q, ∑ d, (a q d)^2 = (u q)^2) :
    (∑ d, ∑ q, (a q d)^2 / u q) = ∑ q, u q := by
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_div, hsq]
  field_simp [(hpos q).ne']

omit [Fintype I] in
theorem budget (a : Q → I → ℝ) (u : Q → ℝ)
    (hpos : ∀ q, 0 < u q) {N D T : ℝ}
    (hN : 0 < N) (hD : 0 < D) (hT : 0 < T) (htot : ∑ q, u q = T)
    (n : I → ℝ) (hn : ∀ d, D ≤ n d) :
    ∃ β : Q → ℝ, (∀ q, 0 < β q) ∧ (∑ q, β q) = 2*T^2/(D*N) ∧
      ∀ d, (∑ q, (a q d)^2 / u q) ≤ 2*T/N →
      (∑ q, (a q d)^2 / (n d * β q)) ≤ 1 := by
  let β := fun q => 2*T*u q/(D*N)
  refine ⟨β, fun q => div_pos (mul_pos (by positivity) (hpos q)) (by positivity),?_,?_⟩
  · dsimp [β]
    rw [← sum_div, ← mul_sum, htot]
    ring
  · intro d hd
    have hnd : 0 < n d := hD.trans_le (hn d)
    calc
      _ = (D*N/(2*T*n d)) * ∑ q, (a q d)^2 / u q := by
        rw [mul_sum]
        apply sum_congr rfl
        intro q _
        dsimp [β]
        field_simp [(hpos q).ne']
      _ ≤ (D*N/(2*T*n d)) * (2*T/N) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = D / n d := by field_simp
      _ ≤ 1 := (div_le_one hnd).mpr (hn d)

#print axioms column_total
#print axioms budget
end Terminal
