import Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
The full complex coefficient box admits an exact outer spectral radius.
Every sufficiently small trace-free triple is realized with multiplicity.
-/

noncomputable section
open Weyl.Spectrum Matrix
namespace Weyl.Roots

def radius : ℝ := 2 + 2*Real.sqrt 5

theorem radius_eq : radius^2 - 4*radius - 16 = 0 := by
  unfold radius
  nlinarith only [Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)]

theorem radius_ge : 4 ≤ radius := by
  unfold radius
  nlinarith [Real.sqrt_nonneg (5:ℝ),Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)]

/-- Recenter the characteristic equation at the repeated diagonal entry
in the null basis. This improves the triangle bound on the invariants. -/
theorem recenter {z : ℂ} {b : Five} (hz : (z • (1:Mat) - W b).det = 0) :
    (z - 4*b 2) * ((z+2*b 2)^2 - 4*b 0*b 4) =
    16 * (b 0*b 3^2 + b 4*b 1^2 - b 1*b 3*(z+2*b 2)) := by
  rw [characteristic] at hz
  unfold quad cubic at hz
  linear_combination hz

theorem squeeze {r R q g : ℝ}
    (hr : 0 ≤ R) (h : 4*R < r)
    (hlo : r - 2*R ≤ q) (hhi : q ≤ r + 2*R) (hadd : 3*r ≤ 2*q + g)
    (hbound : g * (q^2 - 4*R^2) ≤ 16 * (2*R^3 + R^2*q)) :
    r ≤ radius * R := by
  have hu : g * (q - 2*R) ≤ 16*R^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < q+2*R by linarith)
    linarith only [hbound]
  have hl : r*(r-4*R) ≤ g*(q-2*R) := by
    have h1 : 0 ≤ (r+2*R-q)*(2*q-r) := mul_nonneg (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hadd (show 0 ≤ q-2*R by linarith)
    linarith only [h1,h2]
  by_contra! hbad
  have he := congrArg (fun x : ℝ => x*R^2) radius_eq
  change (radius^2 - 4*radius - 16) * R^2 = 0 * R^2 at he
  have hp : 0 < (r - radius*R)*(r+radius*R-4*R) :=
    mul_pos (by linarith) (by linarith [mul_le_mul_of_nonneg_right radius_ge hr])
  linarith only [hp, he, hu, hl]


theorem outer {z : ℂ} {b : Five} {R : ℝ} (hb : ‖b‖ ≤ R)
    (hz : (z • (1:Mat) - W b).det = 0) :
    ‖z‖ ≤ radius * R := by
  have hr := (norm_nonneg _).trans hb
  have h (j : Fin 5) : ‖b j‖ ≤ R := (norm_le_pi_norm _ j).trans hb
  by_cases hl : ‖z‖ ≤ 4*R
  · exact hl.trans (mul_le_mul_of_nonneg_right radius_ge hr)
  let q := z + 2*b 2
  let g := z - 4*b 2
  have h2 : ‖2*b 2‖ ≤ 2*R := by
    rw [norm_mul]
    norm_num
    linarith [h 2]
  apply squeeze (q := ‖q‖) (g := ‖g‖) hr (lt_of_not_ge hl)
  · have hn := norm_sub_le q (2*b 2)
    rw [show q-2*b 2 = z by unfold q; ring] at hn
    linarith
  · exact (norm_add_le z _).trans (by linarith)
  · have hn := norm_add_le (2*q) g
    rw [show 2*q + g = 3*z by unfold q g; ring, norm_mul, norm_mul] at hn
    norm_num at hn
    exact hn
  have hmain : ‖q‖^2 - 4*R^2 ≤ ‖q^2 - 4*b 0*b 4‖ := by
    have hh := norm_sub_le (q^2 - 4*b 0*b 4) (-(4*b 0*b 4))
    rw [sub_neg_eq_add, sub_add_cancel, norm_pow, norm_neg,mul_assoc (4:ℂ),
        norm_mul (4:ℂ),norm_mul] at hh
    norm_num at hh
    rw [mul_assoc (4:ℂ)]
    linarith [mul_le_mul (h 0) (h 4) (norm_nonneg _) hr]
  have h3 (i j : Fin 5) : ‖b i * b j^2‖ ≤ R^3 := by
    rw [norm_mul,norm_pow,show R^3 = R*R^2 by ring]
    exact mul_le_mul (h i) (pow_le_pow_left₀ (norm_nonneg _) (h j) _) (sq_nonneg _) hr
  have hp : ‖b 1 * b 3 * q‖ ≤ R^2 * ‖q‖ := by
    rw [norm_mul,norm_mul,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (h 1) (h 3) (norm_nonneg _) hr)
      (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left hmain (norm_nonneg _)).trans
  rw [← norm_mul]
  change ‖(z - 4*b 2) * ((z+2*b 2)^2 - 4*b 0*b 4)‖ ≤ _
  rw [recenter hz, norm_mul]
  norm_num
  change ‖b 0*b 3^2 + b 4*b 1^2 - b 1*b 3*q‖ ≤ _
  apply (norm_sub_le _ _).trans
  rw [two_mul (R^3)]
  exact add_le_add ((norm_add_le _ _).trans (add_le_add (h3 0 3) (h3 4 1))) hp


/-- The exact outer radius of the coefficient box is attained. -/
theorem attained {R : ℝ} (hr : 0 ≤ R) :
    ∃ b : Five, ‖b‖ ≤ R ∧ ∃ z : ℂ, (z • (1:Mat) - W b).det = 0 ∧ ‖z‖ = radius * R := by
  let r : ℂ := R
  let b : Five := ![r,r,r,-r,r]
  have hrad : (radius:ℂ)^2 - 4*radius - 16 = 0 := by exact_mod_cast radius_eq
  refine ⟨b,?_,(radius:ℂ)*r,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg hr).mpr
    intro i
    fin_cases i <;> simp [b,r,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  · rw [characteristic]
    simp [quad,cubic,b]
    linear_combination r^3 * ((radius:ℂ)+4) * hrad
  · have hp : 0 ≤ radius := by linarith [radius_ge]
    simp [r,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hp]

def prescribe (x y z : ℂ) : Five := ![(x-y)/4,0,z/4,0,(x-y)/4]

theorem prescribe_bound {x y z : ℂ} {R : ℝ}
    (hx : ‖x‖ ≤ 2*R) (hy : ‖y‖ ≤ 2*R) (hz : ‖z‖ ≤ 2*R) :
    ‖prescribe x y z‖ ≤ R := by
  have hr : 0 ≤ R := by linarith [norm_nonneg x]
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  fin_cases i <;> norm_num [prescribe,norm_div] <;> linarith [norm_sub_le x y]

theorem prescribe_exact {x y z : ℂ} (h : x+y+z=0) (u : ℂ) :
    (u • (1:Mat) - W (prescribe x y z)).det = (u-x)*(u-y)*(u-z) := by
  rw [characteristic, show z = -(x+y) from eq_neg_of_add_eq_zero_right h]
  simp [quad,cubic,prescribe]
  ring

/-- Trace-free spectra are specified exactly, including repeated roots. -/
theorem realize {x y z : ℂ} {R : ℝ} (h : x+y+z=0)
    (hx : ‖x‖ ≤ 2*R) (hy : ‖y‖ ≤ 2*R) (hz : ‖z‖ ≤ 2*R) :
    ∃ b : Five, ‖b‖ ≤ R ∧ ∀ u : ℂ,
      (u • (1:Mat) - W b).det = (u-x)*(u-y)*(u-z) :=
  ⟨prescribe x y z, prescribe_bound hx hy hz, prescribe_exact h⟩


theorem scaled_outer {h z : ℂ} {b : Five} {R : ℝ} (hb : ‖b‖ ≤ R)
    (hz : (z • (1:Mat) - W (dilate h b)).det = 0) :
    ‖z‖ ≤ ‖h‖^2 * (radius * R) := by
  by_cases hh : h = 0
  · subst h
    rw [characteristic,quad_dilate,cubic_dilate] at hz
    simp at hz
    simp [hz]
  have heq : h^2*(z/h^2) = z := mul_div_cancel₀ _ (pow_ne_zero _ hh)
  have he := outer hb ((spectrum_scale hh (z/h^2) b).mp (by rwa [heq]))
  rw [← heq,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem scaled_attained (h : ℂ) {R : ℝ} (hr : 0 ≤ R) :
    ∃ b : Five, ‖b‖ ≤ R ∧ ∃ z : ℂ, (z • (1:Mat) - W (dilate h b)).det = 0 ∧
      ‖z‖ = ‖h‖^2 * (radius*R) := by
  obtain ⟨b,hb,z,hz,hn⟩ := attained hr
  exact ⟨b,hb,h^2*z,by rw [characteristic_dilate,hz,mul_zero],by rw [norm_mul,norm_pow,hn]⟩

theorem scaled_realize {h x y z : ℂ} {R : ℝ} (hh : h ≠ 0) (htr : x+y+z=0)
    (hx : ‖x‖ ≤ 2*R*‖h‖^2) (hy : ‖y‖ ≤ 2*R*‖h‖^2) (hz : ‖z‖ ≤ 2*R*‖h‖^2) :
    ∃ b : Five, ‖b‖ ≤ R ∧ ∀ u : ℂ,
      (u • (1:Mat) - W (dilate h b)).det = (u-x)*(u-y)*(u-z) := by
  have scale {w : ℂ} (hw : ‖w‖ ≤ 2*R*‖h‖^2) : ‖w/h^2‖ ≤ 2*R := by
    rw [norm_div,norm_pow,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hh))]
    exact hw
  have h0 : x/h^2 + y/h^2 + z/h^2 = 0 := by rw [← add_div,← add_div,htr,zero_div]
  obtain ⟨b,hb,hm⟩ := realize h0 (scale hx) (scale hy) (scale hz)
  refine ⟨b,hb,fun u => ?_⟩
  have hc := characteristic_dilate h (u/h^2) b
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hh),hm] at hc
  rw [hc]
  field_simp

#print axioms radius
#print axioms radius_eq
#print axioms radius_ge
#print axioms recenter
#print axioms squeeze
#print axioms outer
#print axioms attained
#print axioms prescribe
#print axioms prescribe_bound
#print axioms prescribe_exact
#print axioms realize
#print axioms scaled_outer
#print axioms scaled_attained
#print axioms scaled_realize
end Weyl.Roots
