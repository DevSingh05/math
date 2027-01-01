import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The unrepaired constraint residuals are orthogonal in the integer
derivative Sobolev norm because their supports are disjoint. The directed
repairs need not be orthogonal. -/
open scoped InnerProductSpace
noncomputable section
namespace Weyl.Packing

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem squares (f : Fin n → V) (h : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) :
    ‖∑ i, f i‖^2 = ∑ i, ‖f i‖^2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq _
  · exact fun j _ hji => h i j hji.symm
  · simp

/-- If n ≥ c²/s and the scale-weighted residuals have norm at most
B s^(5/2), the average has norm at most (B/c) s³. -/
theorem residual (f : Fin n → V) (h : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0)
    {B c s : ℝ} (hb : 0 ≤ B) (hp : 0 < c) (hs : 0 < s)
    (hn : c^2 ≤ (n : ℝ)*s) (hf : ∀ i, ‖f i‖^2 ≤ B^2*s^5) :
    c * ‖(n:ℝ)⁻¹ • ∑ i, f i‖ ≤ B*s^3 := by
  have hn' := pos_of_mul_pos_left ((sq_pos_of_pos hp).trans_le hn) hs.le
  have hsum : ‖∑ i, f i‖^2 ≤ (n:ℝ)*(B^2*s^5) := by
    rw [squares f h]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn')]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow]
  calc
    _ ≤ ((n:ℝ)*s)*((n:ℝ)⁻¹^2*((n:ℝ)*(B^2*s^5))) :=
      mul_le_mul hn (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
        (by positivity) (by positivity)
    _ = _ := by field_simp

theorem scale_identity {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {a k : ℕ} (ha : k + 3 ≤ a) :
    (s^(a-3)*s^3/s^k)*(t^k/t^(a-1)) = s * (s/t)^(a-1-k) := by
  have e : a - 3 + 3 = a := by omega
  have f : a - 1 = k + (a - 1 - k) := by omega
  have g : a = (1 + (a - 1 - k)) + k := by omega
  rw [← pow_add, e, div_pow]
  conv_lhs =>
    lhs
    lhs
    rw [g,pow_add,pow_add,pow_one]
  conv_lhs =>
    rhs
    rhs
    rw [f,pow_add]
  field_simp

#print axioms squares
#print axioms residual
#print axioms scale_identity
end Weyl.Packing
