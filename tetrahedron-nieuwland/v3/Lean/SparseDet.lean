import Sparse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
noncomputable section
open Matrix
namespace Tetra.Sparse
set_option maxHeartbeats 1800000

abbrev V3 := Fin 3 → ℝ
abbrev S3 := Matrix (Fin 3) (Fin 3) ℝ

def B (m : S3) (p q : V3) := p ⬝ᵥ m *ᵥ q

lemma pair_symm (m : S3) (s : mᵀ = m) (p q : V3) : B m p q = B m q p := by
  unfold B
  rw [dotProduct_mulVec, ← mulVec_transpose, s, dotProduct_comm]

lemma quad (m : S3) (s : mᵀ = m) (p q : V3) (x y : ℝ) :
    B m (x • p+y • q) (x • p+y • q) =
    x^2*B m p p + 2*x*y*B m p q + y^2*B m q q := by
  have k := pair_symm m s q p
  unfold B at *
  simp only [mulVec_add, mulVec_smul, add_dotProduct, smul_dotProduct,
    dotProduct_add, dotProduct_smul, smul_eq_mul, k]
  ring

/-- On a space of dimension three, nonnegative determinant and strict
positivity on a plane imply nonnegativity on the whole space. -/
lemma all_nonneg (m : S3) (s : mᵀ = m) (d : 0 ≤ m.det) (p q : V3)
    (h : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < B m (x • p+y • q) (x • p+y • q))
    (w : V3) : 0 ≤ B m w w := by
  have a : 0 < B m p p := by simpa using h 1 0 (Or.inl one_ne_zero)
  have b : 0 < B m p p * B m q q - B m p q ^ 2 := by
    have r := h (-B m p q) (B m p p) (Or.inr a.ne')
    rw [quad m s] at r
    apply pos_of_mul_pos_right _ a.le
    linarith only [r]
  let P : Fin 3 → V3 := ![p,q,w]
  let T : S3 := Matrix.of P
  have hd : 0 ≤ (T * m * Tᵀ).det := by
    rw [det_mul,det_mul,det_transpose,mul_right_comm]
    exact mul_nonneg (mul_self_nonneg _) d
  have he (i j : Fin 3) : (T * m * Tᵀ) i j = B m (P i) (P j) := by
    rw [B,dotProduct_mulVec]
    rfl
  rw [det_fin_three] at hd
  simp only [he, show P 0 = p from rfl, show P 1 = q from rfl, show P 2 = w from rfl, pair_symm m s q p,
    pair_symm m s w p, pair_symm m s w q] at hd
  apply nonneg_of_mul_nonneg_right _ b
  apply nonneg_of_mul_nonneg_right _ a
  have aux := mul_nonneg b.le (sq_nonneg (B m p w))
  have comb := sq_nonneg (B m p p * B m q w - B m p q * B m p w)
  linarith only [mul_nonneg a.le hd, aux, comb]

/-- Coordinates after quotienting by the constants. -/
def diff (x : Row) : V3 := ![x 1-x 0,x 2-x 0,x 3-x 0]
theorem diff_lin (x y : Row) (a b : ℝ) :
    diff (combo x y a b) = a • diff x + b • diff y := by
  funext i; fin_cases i <;> simp [diff,combo] <;> ring

theorem growth (W : Mat) (u v : Row) (g : grows W u v)
    (a b : ℝ) (ne : a ≠ 0 ∨ b ≠ 0) :
    variance (combo u v a b) < variance (mv W (combo u v a b)) := by
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have bound : 1 ≤ 18-12*Real.sqrt 2 := by nlinarith
  apply lt_of_le_of_lt _ (g a b ne)
  have ht := mul_le_mul_of_nonneg_right bound (var_nonneg (combo u v a b))
  rw [one_mul] at ht
  exact ht

theorem block_all (W : Mat) (u v : Row) (m : S3) (s : mᵀ = m)
    (r : ∀ x, variance (mv W x) - variance x = B m (diff x) (diff x))
    (det : 0 ≤ m.det) (g : grows W u v) :
    ∀ x, variance x ≤ variance (mv W x) := by
  have f (a b : ℝ) (ne : a ≠ 0 ∨ b ≠ 0) :
      0 < B m (a • diff u+b • diff v) (a • diff u+b • diff v) := by
    rw [← diff_lin, ← r]
    exact sub_pos.mpr (growth W u v g a b ne)
  intro x
  rw [← sub_nonneg, r]
  exact all_nonneg m s det _ _ f _

end Tetra.Sparse
