import Mathlib.Tactic
import Mathlib.Analysis.Normed.Group.Tannery

/-!
The summation step in the upper harmonic profile of Moving.tex. The
spectral series and the exceptional harmonic series are inputs.
-/
namespace HarmonicProfile

open Finset Filter Topology

/-- Weighted summability forces the cumulative mass divided by the
weight to tend to zero. -/
theorem profile (w L : ℕ → ℝ)
    (hw : ∀ d, 0 ≤ w d) (hL : ∀ d, 0 < L d)
    (hmono : Monotone L) (hinf : Tendsto L atTop atTop)
    (hs : Summable (fun d => w d / L d)) :
    Tendsto (fun n => (∑ d ∈ range n, w d) / L n) atTop (𝓝 0) := by
  let f (n d : ℕ) := if d < n then w d / L n else 0
  have hconv (d : ℕ) : Tendsto (fun n => f n d) atTop (𝓝 0) := by
    refine (tendsto_const_nhds.div_atTop hinf (a := w d)).congr' ?_
    filter_upwards [eventually_gt_atTop d] with n hn
    simp [f,hn]
  have hbound (n d : ℕ) : ‖f n d‖ ≤ w d / L d := by
    unfold f
    rw [Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_of_nonneg (div_nonneg (hw _) (hL _).le)]
      exact div_le_div_of_nonneg_left (hw d) (hL d) (hmono h.le)
    · rw [abs_zero]
      exact div_nonneg (hw _) (hL _).le
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0)
    hs hconv (Eventually.of_forall hbound)
  rw [tsum_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hx (d) (hd : d ∉ range n) : f n d = 0 := by
    simp only [mem_range] at hd
    simp [f,hd]
  change (∑' d, f n d) = (∑ d ∈ range n, w d) / L n
  rw [tsum_eq_sum hx, Finset.sum_div]
  exact sum_congr rfl (fun d hd => if_pos (mem_range.mp hd))

/-- Outside the exceptional set, C L(d) φ(d)/d ≥ 1.
Here the variable t stands for L(d), r for φ(d)/d, and a for L(d)^γ. -/
theorem good_weight (w C t r a : ℝ) (hw : 0 ≤ w) (ht : 0 < t)
    (ha : 0 < a) (h : 1 ≤ C*t*r) :
    w / (t^2 / a^2) ≤ C^2 * (w * r^2 * a^2) := by
  rw [div_div_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < t^2)).mpr
  have hs : 1 ≤ (C*t*r)^2 := one_le_pow₀ h
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ w*a^2 by positivity)
  linarith

/-- The exceptional set may be discarded when its mass is summable.
On the remaining terms a constant multiple of the spectral series
dominates the target weighted series. -/
theorem discard_exception (w L v : ℕ → ℝ) (E : ℕ → Prop) [DecidablePred E]
    (hw : ∀ d, 0 ≤ w d) (hL : ∀ d, 1 ≤ L d)
    (hv : ∀ d, 0 ≤ v d) (C : ℝ)
    (hgood : ∀ d, ¬E d → w d / L d ≤ C^2 * v d)
    (hs : Summable v) (he : Summable (fun d => if E d then w d else 0)) :
    Summable (fun d => w d / L d) := by
  refine Summable.of_nonneg_of_le
    (fun d => div_nonneg (hw _) (by linarith [hL d])) ?_
    ((hs.mul_left (C^2)).add he)
  intro d
  by_cases h : E d
  · rw [if_pos h]
    exact (div_le_self (hw _) (hL _)).trans
      (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (hv _)))
  · rw [if_neg h, add_zero]
    exact hgood _ h

end HarmonicProfile

#print axioms HarmonicProfile.profile
#print axioms HarmonicProfile.good_weight
#print axioms HarmonicProfile.discard_exception
