import Mathlib.Tactic

/-! Finite components of the prime-grid argument for two dilation rates. -/

namespace MixedRates

open Finset

/-- Count the pairs of small values by their difference. The indicator
of the small set is f. The quantities A and B bound the overlaps for
ordinary and exceptional translations, respectively. -/
theorem shift_overlap {G : Type*} [Fintype G] [AddGroup G]
    (f : G → ℝ) (bad : G → Prop) [DecidablePred bad] {A B : ℝ}
    (hb : ∀ h, bad h → ∑ z, f z * f (z+h) ≤ B)
    (hg : ∀ h, ¬bad h → ∑ z, f z * f (z+h) ≤ A) :
    (∑ z, f z)^2 ≤
      (Fintype.card G : ℝ) * A + (univ.filter bad).card * (B-A) := by
  calc
    _ = ∑ h, ∑ z, f z * f (z+h) := by
      rw [sum_comm, sq, sum_mul]
      apply sum_congr rfl
      intro z _
      rw [← mul_sum]
      exact congrArg (fun u => f z * u) (Equiv.sum_comp (Equiv.addLeft z) f).symm
    _ ≤ ∑ h, (A + (if bad h then (1 : ℝ) else 0) * (B-A)) := by
      apply sum_le_sum
      intro h _
      by_cases hm : bad h
      · rw [if_pos hm, one_mul, add_sub_cancel]
        exact hb h hm
      · rw [if_neg hm, zero_mul, add_zero]
        exact hg h hm
    _ = _ := by rw [sum_add_distrib, ← sum_mul, sum_boole, sum_const, card_univ, nsmul_eq_mul]

/-- The shift with phase of the last summand removed. The remaining sum
runs over one fewer index and both original values are small. -/
theorem shift_cancel {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (j : ι) (hj : j ∈ s) (a χ : ι → ℂ) (hχ : ‖χ j‖ = 1) {ε : ℝ}
    (h₁ : ‖∑ i ∈ s, a i‖ < ε) (h₂ : ‖∑ i ∈ s, a i * χ i‖ < ε) :
    ‖∑ i ∈ s.erase j, a i * (χ i - χ j)‖ < 2 * ε := by
  have hsum : (∑ i ∈ s.erase j, a i * (χ i - χ j)) =
      (∑ i ∈ s, a i * χ i) - (∑ i ∈ s, a i) * χ j := by
    rw [sum_mul, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    simpa using (sum_erase_add s (fun i => a i * (χ i - χ j)) hj)
  rw [hsum, two_mul]
  apply lt_of_le_of_lt (norm_sub_le _ _)
  rw [norm_mul,hχ,mul_one]
  exact add_lt_add h₂ h₁


theorem zero_of_short_multiple {d z : ℤ} (h : d ∣ z) (hz : |z| < d) : z = 0 := by
  by_contra ne
  have hh : d ∣ |z| := by
    rcases le_total 0 z with hp | hn
    · rwa [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn]
      exact dvd_neg.mpr h
  exact hz.not_ge (Int.le_of_dvd (abs_pos.mpr ne) hh)

/-- A nonzero late horizontal frequency cannot cancel the vertical coordinate. -/
theorem late_separation {x y m : ℤ} (hx : m ∣ x) (hy : |y| < m) (hz : x + y = 0) :
    x = 0 ∧ y = 0 := by
  have hd : m ∣ y := by
    rw [show y = -x by omega]
    exact dvd_neg.mpr hx
  have := zero_of_short_multiple hd hy
  omega

/-- Least active digit, after removing a common power. -/
theorem digit_separation {x t m : ℤ} (hn : x ≠ 0) (ha : |x| < m) :
    ¬ m ∣ x + m * t := by
  intro h
  exact hn (zero_of_short_multiple ((Int.dvd_add_left (Int.dvd_mul_right m t)).mp h) ha)

/-- Two exponent differences in one partition are parallel once the
prime exceeds their determinant. -/
theorem common_line {u v a b x y p : ℤ}
    (hp : Prime p) (hx : ¬ p ∣ x)
    (h₁ : p ∣ u*x+v*y) (h₂ : p ∣ a*x+b*y)
    (hs : |u*b-a*v| < p) : u*b-a*v = 0 := by
  have hm : p ∣ (u*b-a*v)*x := by
    rw [show (u*b-a*v)*x = (u*x+v*y)*b-(a*x+b*y)*v by ring]
    exact dvd_sub (dvd_mul_of_dvd_left h₁ b) (dvd_mul_of_dvd_left h₂ v)
  exact zero_of_short_multiple ((hp.dvd_or_dvd hm).resolve_right hx) hs

/-- Exact second moment of the subset expansion. -/
theorem subset_norm {α : Type*} (s : Finset α) (b : ℝ) :
    (∑ t ∈ s.powerset, (b^2/2)^t.card) = (1+b^2/2)^s.card := by
  simpa [add_comm] using (sum_pow_mul_eq_add_pow (b^2/2) (1 : ℝ) s)

/-- The discarded norm is at most 2^(-d) times the tilted second moment. -/
theorem subset_tail {α : Type*} (s : Finset α) (b : ℝ) (d : ℕ) :
    2^d * (∑ t ∈ s.powerset with d < t.card, (b^2/2)^t.card) ≤ (1+b^2)^s.card := by
  rw [mul_sum]
  calc
    _ ≤ ∑ t ∈ s.powerset with d < t.card, (b^2)^t.card := by
      apply sum_le_sum
      intro t ht
      calc
        _ ≤ 2^t.card * (b^2/2)^t.card := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (le_of_lt (mem_filter.mp ht).2)
        _ = _ := by rw [← mul_pow, show (2:ℝ) * (b^2/2) = b^2 by ring]
    _ ≤ ∑ t ∈ s.powerset, (b^2)^t.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by simpa [add_comm] using (sum_pow_mul_eq_add_pow (b^2) (1 : ℝ) s)

/-- A weighted grid average that exceeds the worst allowed loss on the
exceptional set gives an individual good point. -/
theorem grid_witness {α : Type*} (s : Finset α) (w f : α → ℝ)
    (bad : α → Prop) [DecidablePred bad] {U L : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (upper : ∀ i ∈ s, bad i → f i ≤ U)
    (gain : L + (∑ i ∈ s with bad i, w i)*(U-L) < ∑ i ∈ s, w i * f i) :
    ∃ i ∈ s, ¬bad i ∧ L < f i := by
  by_contra! no
  apply gain.not_ge
  have hm : L = ∑ i ∈ s, w i * L := by rw [← sum_mul, mass, one_mul]
  nth_rw 1 [hm]
  rw [sum_filter, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases h : bad i
  · rw [if_pos h]
    exact (mul_le_mul_of_nonneg_left (upper i hi h) (hw i hi)).trans_eq (by ring)
  · rw [if_neg h, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (no i hi h) (hw i hi)

/-- Equal labels at two different levels force common positive powers. -/
theorem two_hits {A B c u : ℝ} (hA : 1 < A) (hB : 1 < B) (hc : 0 < c)
    {m n j k : ℕ} (hmn : m < n)
    (h₁ : c*A^m = u*B^j) (h₂ : c*A^n = u*B^k) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ A^a = B^b := by
  have hp : 0 < c*A^m := by positivity
  have hu : 0 < u := pos_of_mul_pos_left (h₁ ▸ hp) (by positivity)
  have hjk : j < k := by
    have hlt := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hA hmn) hc
    rw [h₁,h₂] at hlt
    exact (pow_lt_pow_iff_right₀ hB).mp (lt_of_mul_lt_mul_left hlt hu.le)
  refine ⟨n-m,k-j,by omega,by omega,?_⟩
  apply mul_left_cancel₀ hp.ne'
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmn.le, h₂, h₁,
    mul_assoc, ← pow_add, Nat.add_sub_of_le hjk.le]

/-- Absolute values in the remaining resonance equation have a finite
list of possible coefficients. This rules out the entire infinite tail. -/
theorem resonance_excluded {α : Type*} [Finite α] {A B c : ℝ}
    (hA : 1 < A) (hB : 1 < B) (hc : 0 < c)
    (indep : ∀ a b : ℕ, 0 < a → 0 < b → A^a ≠ B^b)
    (v : α → ℝ) (N : ℕ)
    (hits : ∀ n ≥ N, ∃ i : α, ∃ j : ℕ, c*A^n = v i*B^j) : False := by
  choose i j eq using fun n : ℕ => hits (n+N) (by omega)
  obtain ⟨m,n,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite i
  have hm := eq m
  rw [he] at hm
  have both : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ A^a = B^b := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact two_hits hA hB hc (by omega) hm (eq n)
    · exact two_hits hA hB hc (by omega) (eq n) hm
  obtain ⟨a,b,ha,hb,hab⟩ := both
  exact indep a b ha hb hab

end MixedRates

#print axioms MixedRates.zero_of_short_multiple
#print axioms MixedRates.late_separation
#print axioms MixedRates.digit_separation
#print axioms MixedRates.common_line
#print axioms MixedRates.subset_norm
#print axioms MixedRates.subset_tail
#print axioms MixedRates.grid_witness
#print axioms MixedRates.two_hits
#print axioms MixedRates.resonance_excluded

#print axioms MixedRates.shift_overlap
#print axioms MixedRates.shift_cancel
