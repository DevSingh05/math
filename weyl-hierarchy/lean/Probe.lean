import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Principal symbol identities in stereographic coordinates. -/
noncomputable section
open Complex
namespace WeylProbe

def nx (z w : ℂ) := z+w
def ny (z w : ℂ) := -I*(z-w)
def nz (z w : ℂ) := 1-z*w
def mx (z : ℂ) := 1-z^2
def my (z : ℂ) := I*(1+z^2)
def mz (z : ℂ) := -2*z

theorem null_screen (z w : ℂ) :
    nx z w ^ 2 + ny z w ^ 2 + nz z w ^ 2 = (1+z*w)^2 ∧
    mx z ^ 2 + my z ^ 2 + mz z ^ 2 = 0 ∧
    nx z w * mx z + ny z w * my z + nz z w * mz z = 0 := by
  refine ⟨?_,?_,?_⟩ <;> apply Complex.ext <;>
    simp [nx,ny,nz,mx,my,mz,pow_two] <;> ring

theorem helicity (z w : ℂ) :
    ny z w * mz z - nz z w * my z = -I*(1+z*w)*mx z ∧
    nz z w * mx z - nx z w * mz z = -I*(1+z*w)*my z ∧
    nx z w * my z - ny z w * mx z = -I*(1+z*w)*mz z := by
  refine ⟨?_,?_,?_⟩ <;> apply Complex.ext <;>
    simp [nx,ny,nz,mx,my,mz,pow_two] <;> ring

theorem slopes (a : Fin 5 → ℂ) (ha : Function.Injective a) {t : ℂ} (ht : t ≠ 0) :
    (Matrix.of (fun i j : Fin 5 => (t*a i)^j.val / t^j.val)).det ≠ 0 := by
  have h : Matrix.of (fun i j : Fin 5 => (t*a i)^j.val / t^j.val) =
      Matrix.vandermonde a := by
    ext i j
    rw [Matrix.of_apply,Matrix.vandermonde_apply,mul_pow]
    field_simp
  rw [h]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr ha

#print axioms null_screen
#print axioms helicity
#print axioms slopes
end WeylProbe

open Complex
namespace WeylProbe

theorem polynomial_coordinates (z : ℂ) :
    let a := mx z
    let b := my z
    let c := mz z
    a*a-b*b-2*I*a*b = 4 ∧ I*b*c-a*c = 4*z ∧ c*c = 4*z^2 ∧
      I*b*c+a*c = 4*z^3 ∧ a*a-b*b+2*I*a*b = 4*z^4 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply Complex.ext <;>
    simp [mx,my,mz,pow_succ] <;> ring

#print axioms polynomial_coordinates
end WeylProbe
