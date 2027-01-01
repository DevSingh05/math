import Transport
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The complex Cartan coordinates of the symmetric trace-free matrix E+iB.
These invariants use the complex bilinear metric, without conjugating B. -/

noncomputable section
open Complex Matrix

namespace Weyl.Spectrum

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
abbrev Five := Fin 5 → ℂ

def W (b : Five) : Mat :=
  !![b 0 - 2*b 2 + b 4, I*(b 0-b 4), -2*b 1 + 2*b 3;
    I*(b 0-b 4), -b 0 - 2*b 2 - b 4, -2*I*(b 1+b 3);
    -2*b 1 + 2*b 3, -2*I*(b 1+b 3), 4*b 2]

def coeff (A : Mat) (j : Fin 5) : ℂ :=
  Weyl.Transport.components (fun i k => A i k) j / 4

def quad (b : Five) := b 0*b 4 - 4*b 1*b 3 + 3*b 2^2

def cubic (b : Five) :=
  b 0*b 2*b 4 + 2*b 1*b 2*b 3 - b 2^3 - b 0*b 3^2 - b 4*b 1^2

def dilate (h : ℂ) (b : Five) : Five := fun j => h^j.val * b j

theorem symm (b : Five) : (W b)ᵀ = W b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem trace_zero (b : Five) : (W b).trace = 0 := by
  simp [W, Matrix.trace, Fin.sum_univ_three]
  ring

theorem coeff_W (b : Five) : coeff (W b) = b := by
  funext i
  fin_cases i <;>
    simp [coeff, Weyl.Transport.components, Weyl.Transport.plus, Weyl.Transport.minus, W] <;>
    field_simp <;> apply Complex.ext <;> simp <;> ring

theorem W_coeff (A : Mat) (hs : Aᵀ = A) (ht : A.trace = 0) : W (coeff A) = A := by
  have sym (i j : Fin 3) : A j i = A i j := by
    change Aᵀ i j = A i j
    rw [hs]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at ht
  have h2 : A 2 2 = -(A 0 0 + A 1 1) := eq_neg_of_add_eq_zero_right ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coeff, Weyl.Transport.components, Weyl.Transport.plus, Weyl.Transport.minus, W,
      sym 0 1, sym 0 2, sym 1 2, h2] <;>
    field_simp <;> apply Complex.ext <;> simp <;> ring

theorem trace_sq (b : Five) : (W b ^ 2).trace = 8 * quad b := by
  simp [pow_two, Matrix.trace, Fin.sum_univ_three, W, quad]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem det_eq (b : Five) : (W b).det = -16 * cubic b := by
  simp [Matrix.det_fin_three, W, cubic]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem characteristic (b : Five) (z : ℂ) :
    (z • (1 : Mat) - W b).det = z^3 - 4*quad b*z + 16*cubic b := by
  simp [Matrix.det_fin_three, W, quad, cubic]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem quad_dilate (h : ℂ) (b : Five) : quad (dilate h b) = h^4 * quad b := by
  simp [quad, dilate]
  ring

theorem cubic_dilate (h : ℂ) (b : Five) : cubic (dilate h b) = h^6 * cubic b := by
  simp [cubic, dilate]
  ring


theorem trace_dilate (h : ℂ) (b : Five) :
    (W (dilate h b) ^ 2).trace = h^4 * (W b ^ 2).trace := by
  rw [trace_sq,trace_sq,quad_dilate]
  ring

theorem det_dilate (h : ℂ) (b : Five) :
    (W (dilate h b)).det = h^6 * (W b).det := by
  rw [det_eq, det_eq, cubic_dilate]
  ring

theorem characteristic_dilate (h z : ℂ) (b : Five) :
    ((h^2*z) • (1 : Mat) - W (dilate h b)).det = h^6 * (z • (1 : Mat) - W b).det := by
  rw [characteristic, characteristic, quad_dilate, cubic_dilate]
  ring

/-- The boost multiplied by h, so its entries are polynomial even at h=0. -/
def scaledBoost (h : ℂ) : Mat :=
  !![(1+h^2)/2, I*(h^2-1)/2, 0;
    -I*(h^2-1)/2, (1+h^2)/2, 0;
    0, 0, h]

theorem boost_metric (h : ℂ) :
    (scaledBoost h)ᵀ * scaledBoost h = h^2 • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaledBoost,Matrix.mul_apply,Fin.sum_univ_three] <;>
    field_simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem boost_action (h : ℂ) (b : Five) :
    scaledBoost h * W b * (scaledBoost h)ᵀ = W (dilate h b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaledBoost,W,dilate,Matrix.mul_apply,Fin.sum_univ_three] <;>
    field_simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring


/-- The normalized matrix is complex orthogonal. Conjugating by it
expresses the anisotropic dilation as a similarity times h². -/
theorem boost_conjugation {h : ℂ} (hh : h ≠ 0) (b : Five) :
    let R := h⁻¹ • scaledBoost h
    Rᵀ * R = (1 : Mat) ∧ h^2 • (R * W b * Rᵀ) = W (dilate h b) := by
  dsimp only
  constructor
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, boost_metric,
      smul_smul, smul_smul, show h⁻¹ * h⁻¹ * h^2 = 1 by field_simp, one_smul]
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      boost_action, smul_smul, smul_smul, show h^2 * h⁻¹ * h⁻¹ = 1 by field_simp, one_smul]

theorem spectrum_scale {h : ℂ} (hh : h ≠ 0) (z : ℂ) (b : Five) :
    ((h^2*z) • (1 : Mat) - W (dilate h b)).det = 0 ↔
        (z • (1 : Mat) - W b).det = 0 := by
  rw [characteristic_dilate,mul_eq_zero]
  simp [hh]

#print axioms W
#print axioms coeff
#print axioms quad
#print axioms cubic
#print axioms dilate
#print axioms symm
#print axioms trace_zero
#print axioms coeff_W
#print axioms W_coeff
#print axioms trace_sq
#print axioms det_eq
#print axioms characteristic
#print axioms quad_dilate
#print axioms cubic_dilate
#print axioms trace_dilate
#print axioms det_dilate
#print axioms characteristic_dilate
#print axioms scaledBoost
#print axioms boost_metric
#print axioms boost_action
#print axioms boost_conjugation
#print axioms spectrum_scale
end Weyl.Spectrum
