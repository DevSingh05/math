import Mathlib.Tactic

/-!
Finite estimates for the widths in Moving.tex. Each band has probability
at most C (ℓ+1)/J. The sum controlling the prefix variance and the sum
controlling the area after exchanges both gain a factor 1/J.
-/

namespace StageWeights

open Finset

theorem inv_sq_sum (n : ℕ) :
    ∑ l ∈ range n, 1 / ((l:ℝ)+1)^2 ≤ 2 - 2 / ((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    refine (add_le_add_left ih _).trans ?_
    have hn : 0 ≤ (n:ℝ) := by positivity
    field_simp
    nlinarith

theorem powers (l : ℕ) :
    ((l:ℝ)+1)^6 ≤ 64 * (1 + (l:ℝ)^6) := by
  rcases Nat.eq_zero_or_pos l with h|h
  · subst l; norm_num
  have h1 : 1 ≤ (l:ℝ) := by exact_mod_cast h
  calc
    _ ≤ (2 * (l:ℝ))^6 := by gcongr; linarith
    _ ≤ _ := by ring_nf; norm_num

theorem variance (ρ : ℕ → ℝ) (n : ℕ) {C J : ℝ}
    (hC : 0 ≤ C) (hJ : 0 < J)
    (hρ : ∀ l ∈ range n, ρ l ≤ C * ((l:ℝ)+1) / J) :
    ∑ l ∈ range n, ρ l / ((l:ℝ)+1)^3 ≤ 2*C/J := by
  calc
    _ ≤ ∑ l ∈ range n, (C/J) * (1/((l:ℝ)+1)^2) := by
      refine sum_le_sum fun l hl => ?_
      refine (div_le_div_of_nonneg_right (hρ l hl) (by positivity)).trans_eq ?_
      field_simp
    _ ≤ (C/J) * 2 := by
      rw [← mul_sum]
      gcongr
      exact (inv_sq_sum n).trans (sub_le_self _ (by positivity))
    _ = _ := by ring

theorem area (ρ : ℕ → ℝ) (n : ℕ) {C J : ℝ}
    (hC : 0 ≤ C) (hJ : 0 < J)
    (hρ : ∀ l ∈ range n, ρ l ≤ C * ((l:ℝ)+1) / J) :
    ∑ l ∈ range n, ρ l * ((l:ℝ)+1)^3 / (1 + (l:ℝ)^6) ≤ 128*C/J := by
  calc
    _ ≤ ∑ l ∈ range n, (64*C/J) * (1/((l:ℝ)+1)^2) := by
      refine sum_le_sum fun l hl => ?_
      have h1 := mul_le_mul_of_nonneg_right (hρ l hl)
        (show 0 ≤ ((l:ℝ)+1)^3 by positivity)
      refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
      field_simp
      have h2 := mul_le_mul_of_nonneg_left (powers l) hC
      linarith
    _ ≤ (64*C/J) * 2 := by
      rw [← mul_sum]
      gcongr
      exact (inv_sq_sum n).trans (sub_le_self _ (by positivity))
    _ = _ := by ring

/-- The common prefactor Jd/A cancels the 1/J in the variance estimate. -/
theorem inverse_width (ρ : ℕ → ℝ) (n : ℕ) {C J d A : ℝ}
    (hC : 0 ≤ C) (hJ : 0 < J) (hd : 0 ≤ d) (hA : 0 < A)
    (hρ : ∀ l ∈ range n, ρ l ≤ C * ((l:ℝ)+1) / J) :
    J*d/A * (∑ l ∈ range n, ρ l / ((l:ℝ)+1)^3) ≤ 2*C*d/A := by
  refine (mul_le_mul_of_nonneg_left (variance ρ n hC hJ hρ)
    (show 0 ≤ J*d/A by positivity)).trans_eq ?_
  field_simp

/-- After dilating by four, each enlarged arc has length at most
8 R (ℓ+1)³/(J d²). The stage has harmonic mass at most 2m. -/
theorem stage_area {ι : Type*} (D : Finset ι) (d : ι → ℝ)
    (ρ : ι → ℕ → ℝ) (n : ℕ) {C J m R : ℝ}
    (hC : 0 ≤ C) (hJ : 0 < J) (hd : ∀ i ∈ D, 0 < d i) (hR : 0 ≤ R)
    (hρ : ∀ i ∈ D, ∀ l ∈ range n, ρ i l ≤ C * ((l:ℝ)+1) / J)
    (hm : ∑ i ∈ D, 1 / d i ≤ 2*m) :
    (∑ i ∈ D, (8*R/(J*d i)) *
      ∑ l ∈ range n, ρ i l * ((l:ℝ)+1)^3 / (1 + (l:ℝ)^6)) ≤
      2048*C*m*R/J^2 := by
  calc
    _ ≤ ∑ i ∈ D, (1024*C*R/J^2) * (1/d i) := by
      refine sum_le_sum fun i hi => ?_
      have hdi := hd i hi
      refine (mul_le_mul_of_nonneg_left (area (ρ i) n hC hJ (hρ i hi))
        (show 0 ≤ 8*R/(J*d i) by positivity)).trans_eq ?_
      field_simp
      ring
    _ ≤ (1024*C*R/J^2) * (2*m) := by rw [← mul_sum]; gcongr
    _ = _ := by ring

end StageWeights

#print axioms StageWeights.inverse_width
#print axioms StageWeights.stage_area
