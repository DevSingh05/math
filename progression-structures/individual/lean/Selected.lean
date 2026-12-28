import Mathlib.Tactic

/-! Finite estimates in the two-scale selection argument. -/
namespace Selected
open Finset

/-- The two rotation comparisons yield a uniform lower bound on
the mass in selected degrees above the cutoff. -/
theorem rotation {b K f g tail h ε j : ℝ}
    (hK : 0 < K) (hb : 4*K ≤ b) (hf : 0 ≤ f) (hj : 0 ≤ j)
    (h₁ : b^2/2 * (f-tail) ≤ g) (h₂ : g ≤ K*b*f)
    (h₃ : ε*h ≤ K*j*f) :
    ε*h ≤ 2*K*j*tail := by
  have hp : 0 < b := by linarith
  have h₄ := mul_le_mul_of_nonneg_right hb (show 0 ≤ b*f by positivity)
  have hh : f ≤ 2*tail := by
    apply le_of_mul_le_mul_left _ (show 0 < b^2 by positivity)
    linarith
  have h₅ := mul_le_mul_of_nonneg_left hh (show 0 ≤ K*j by positivity)
  linarith

/-- The rescaled pair variance does not require that the subcells
have equal weights. -/
theorem subcells {ι : Type*} (s : Finset ι) (p w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    (∑ i ∈ s, p i * w i)^2 ≤ (∑ i ∈ s, (p i)^2 * w i) * (s.card:ℝ) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => p i * Real.sqrt (w i))
    (fun i => Real.sqrt (w i))
  have e (i) (hi : i ∈ s) : p i * Real.sqrt (w i) * Real.sqrt (w i) =
      p i * w i := by rw [mul_assoc, ← sq, Real.sq_sqrt (hw i hi).1]
  rw [sum_congr rfl e] at h
  refine h.trans ?_
  have ea : ∑ i ∈ s, (p i * Real.sqrt (w i))^2 =
      ∑ i ∈ s, (p i)^2 * w i := by
    exact sum_congr rfl (fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi).1])
  rw [ea]
  have eb : ∑ i ∈ s, Real.sqrt (w i)^2 ≤ (s.card:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ s, (1:ℝ) := sum_le_sum fun i hi => by
        rw [Real.sq_sqrt (hw i hi).1]
        exact (hw i hi).2
      _ = _ := by simp
  exact mul_le_mul_of_nonneg_left eb
    (sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (hw i hi).1)

/-- A positive first moment forces a separated pair, allowing the
diagonal and all short gaps to be discarded. -/
theorem separated {ι : Type*} [DecidableEq ι] (s : Finset ι) (near : Finset (ι × ι))
    (v : ι → ℝ) (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1)
    (hs : near ⊆ s ×ˢ s)
    (h : (near.card:ℝ)*2 < (∑ i ∈ s, v i)^2) :
    ∑ x ∈ near, v x.1 * v x.2 <
      ∑ x ∈ (s ×ˢ s) \ near, v x.1 * v x.2 := by
  have ht : ∑ x ∈ near, v x.1 * v x.2 ≤ (near.card:ℝ) := by
    calc
      _ ≤ ∑ _x ∈ near, (1:ℝ) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨ha,hb⟩ := mem_product.mp (hs hx)
        simpa using mul_le_mul (hv x.1 ha).2 (hv x.2 hb).2
          (hv x.2 hb).1 (zero_le_one' ℝ)
      _ = _ := by simp
  have he : (∑ x ∈ (s ×ˢ s) \ near, v x.1 * v x.2) +
      ∑ x ∈ near, v x.1 * v x.2 = (∑ i ∈ s, v i)^2 := by
    rw [sum_sdiff hs, sum_product, sq, sum_mul]
    simp [mul_sum]
  linarith

/-- The entropy increment argument, after summing all offsets. -/
theorem variance {L c N S loss : ℝ} (hL : 4 ≤ L*c) (hn : 0 ≤ N)
    (h : L*(c*N-loss) ≤ 3*N+S) : N-L*loss ≤ S := by
  linarith [mul_le_mul_of_nonneg_right hL hn]

end Selected
#print axioms Selected.rotation
#print axioms Selected.subcells
#print axioms Selected.separated
#print axioms Selected.variance
