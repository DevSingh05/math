import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic

/-! The sign of the kernel correction in the determinant estimate.
u denotes the displacement in angle units, with values between zero and π. -/
namespace TransportChord
open Real MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem log_chord {u : α → ℝ} {h : ℝ}
    (hu : ∀ᵐ x ∂μ, u x ∈ Set.Ioo (0:ℝ) π)
    (uInt : Integrable u μ) (sInt : Integrable (sin ∘ u) μ)
    (lInt : Integrable (fun x => log (sin (u x) / sin h)) μ)
    (hm : ∫ x, u x ∂μ = h) (hh : h ∈ Set.Ioo (0:ℝ) π) :
    ∫ x, log (sin (u x) / sin h) ∂μ ≤ 0 := by
  have hp := sin_pos_of_pos_of_lt_pi hh.1 hh.2
  have hs := strictConcaveOn_sin_Icc.concaveOn.le_map_integral
    continuous_sin.continuousOn isClosed_Icc
    (show ∀ᵐ x ∂μ, u x ∈ Set.Icc (0:ℝ) π from
      hu.mono fun _ hx => ⟨hx.1.le,hx.2.le⟩) uInt sInt
  rw [hm] at hs
  have hb := (sInt.div_const (sin h)).sub (integrable_const (1:ℝ))
  apply le_trans (integral_mono_ae lInt hb ?_)
  · change (∫ x, ((sin ∘ u) x / sin h - 1) ∂μ) ≤ 0
    simp only [integral_sub (sInt.div_const (sin h)) (integrable_const (1:ℝ)),
      integral_div,integral_const,probReal_univ,one_smul]
    exact sub_nonpos.mpr ((div_le_one hp).mpr hs)
  · filter_upwards [hu] with x hx
    exact log_le_sub_one_of_pos (div_pos (sin_pos_of_pos_of_lt_pi hx.1 hx.2) hp)

theorem displacement {u v : α → ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (h : ℝ) (eq : ∫ x, v x ∂μ = ∫ x, u x ∂μ) :
    ∫ x, (v x - u x + h) ∂μ = h := by
  have hi : Integrable (fun x => v x - u x) μ := hv.sub hu
  rw [integral_add hi (integrable_const h), integral_sub hv hu, eq]
  simp

theorem tilt {q : α → ℝ} (hq : ∀ᵐ x ∂μ, 0 < q x)
    (hi : Integrable q μ) (hl : Integrable (fun x => log (q x)) μ)
    (hp : 0 < ∫ x, q x ∂μ) :
    ∫ x, log (q x) ∂μ ≤ log (∫ x, q x ∂μ) := by
  let m := ∫ x, q x ∂μ
  change 0 < m at hp
  have b : (∫ x, (log (q x) - log m) ∂μ) ≤ ∫ x, (q x / m - 1) ∂μ := by
    apply integral_mono_ae (hl.sub (integrable_const (log m)))
      ((hi.div_const m).sub (integrable_const (1:ℝ)))
    filter_upwards [hq] with x hx
    change log (q x) - log m ≤ q x / m - 1
    rw [← log_div hx.ne' hp.ne']
    exact log_le_sub_one_of_pos (div_pos hx hp)
  rw [integral_sub hl (integrable_const (log m)),
    integral_sub (hi.div_const m) (integrable_const (1:ℝ)), integral_div] at b
  simp only [integral_const,probReal_univ,one_smul] at b
  change (∫ x, log (q x) ∂μ) - log m ≤ m / m - 1 at b
  rw [div_self hp.ne', sub_self] at b
  exact sub_nonpos.mp b

end TransportChord
#print axioms TransportChord.log_chord
#print axioms TransportChord.displacement
#print axioms TransportChord.tilt
