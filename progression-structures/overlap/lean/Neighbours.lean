import Mathlib.Tactic

/-! Arithmetic and summation used in the neighbouring-step argument. -/
namespace NeighbourSteps
open Finset

/-- Two distinct ratios cannot use the same large prime as a witness.
The two affine congruences are given after clearing denominators. -/
theorem exclusive {p z d a b s t : ℤ}
    (hd : d ≠ 0) (hneq : b*s ≠ a*t)
    (hsize : |d*(b*s-a*t)| < p)
    (h : p ∣ z*a+d*b) (h' : p ∣ z*s+d*t) : False := by
  have hx := dvd_sub (dvd_mul_of_dvd_right h s) (dvd_mul_of_dvd_right h' a)
  rw [show s*(z*a+d*b)-a*(z*s+d*t) = d*(b*s-a*t) by ring] at hx
  have hy : p ∣ |d*(b*s-a*t)| := by
    rcases le_total 0 (d*(b*s-a*t)) with h₁ | h₂
    · rwa [abs_of_nonneg h₁]
    · rwa [abs_of_nonpos h₂, dvd_neg]
  exact (not_lt_of_ge (Int.le_of_dvd (abs_pos.mpr
    (mul_ne_zero hd (sub_ne_zero.mpr hneq))) hy)) hsize

/-- Removing competitors with denominators above B loses at most a quarter
of the conditional mass when B dominates the number of competitors. -/
theorem discard {ι : Type*} (I : Finset ι) (b : ι → ℝ) (B : ℝ)
    (hB : 0 < B) (hb : ∀ i ∈ I, B ≤ b i) (hn : 4*(I.card : ℝ) ≤ B) :
    ∑ i ∈ I, 1 / b i ≤ 1/4 := by
  calc
    _ ≤ ∑ _i ∈ I, 1 / B := sum_le_sum (fun i hi =>
      one_div_le_one_div_of_le hB (hb i hi))
    _ = (I.card : ℝ)/B := by simp [div_eq_mul_inv]
    _ ≤ 1/4 := (div_le_iff₀ hB).mpr (by linarith)

/-- The inverse-square sum in distinct dyadic ranges is controlled
by the first term, without a factor for the number of ranges. -/
theorem dyadic (n : ℕ) (u : ℕ → ℝ) (B : ℝ) (hn : 0 ≤ B)
    (h : ∀ i < n, u i ≤ 4*B*(1/4:ℝ)^i) :
    ∑ i ∈ range n, u i ≤ 16*B/3 := by
  have aux (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ range k, u i ≤ 16*B/3*(1-(1/4:ℝ)^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_succ]
      linarith [ih (by omega), h k hk]
  exact (aux n (le_refl n)).trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

/-- Aggregating the retained masses in the last Cauchy--Schwarz step. -/
theorem aggregate {Q D : Type*} (U : Finset Q) (I : Finset D)
    (w : Q → D → ℝ) (z : D → ℝ) (β : Q → ℝ) (K : ℝ)
    (hβ : ∀ q ∈ U, 0 < β q)
    (hbudget : ∀ d ∈ I, ∑ q ∈ U, w q d ^ 2 / β q ≤ z d ^ 2)
    (hscale : ∀ q ∈ U, (∑ d ∈ I, w q d)^2 ≤ K^2 * ∑ d ∈ I, w q d ^ 2)
    (hlower : ∑ d ∈ I, z d ^ 2 ≤ ∑ q ∈ U, ∑ d ∈ I, w q d) :
    ∑ d ∈ I, z d ^ 2 ≤ K^2 * ∑ q ∈ U, β q := by
  let t (q : Q) := ∑ d ∈ I, w q d
  let A := ∑ d ∈ I, z d ^ 2
  have ha : 0 ≤ A := sum_nonneg (fun d _ => sq_nonneg _)
  have hb : 0 ≤ ∑ q ∈ U, β q := sum_nonneg (fun q h => (hβ q h).le)
  have hz : A^2 ≤ (∑ q ∈ U, β q) * (K^2 * A) := by
    have hc := sum_mul_sq_le_sq_mul_sq U (fun q => Real.sqrt (β q))
      (fun q => t q / Real.sqrt (β q))
    have h1 : ∑ q ∈ U, Real.sqrt (β q) * (t q / Real.sqrt (β q)) =
        ∑ q ∈ U, t q := sum_congr rfl (fun q h =>
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hβ q h)).ne')
    have h2 : ∑ q ∈ U, Real.sqrt (β q) ^ 2 =
        ∑ q ∈ U, β q := sum_congr rfl (fun q h => Real.sq_sqrt (hβ q h).le)
    rw [h1,h2] at hc
    refine (pow_le_pow_left₀ ha hlower 2).trans (hc.trans ?_)
    apply mul_le_mul_of_nonneg_left _ hb
    calc
      _ ≤ ∑ q ∈ U, K^2 * (∑ d ∈ I, w q d ^ 2 / β q) := by
        refine sum_le_sum fun q h => ?_
        rw [div_pow, Real.sq_sqrt (hβ q h).le, ← sum_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hscale q h) (hβ q h).le
      _ ≤ _ := by
        rw [← mul_sum, sum_comm]
        exact mul_le_mul_of_nonneg_left (sum_le_sum hbudget) (sq_nonneg _)
  rcases ha.eq_or_lt with he | hp
  · rw [show (∑ d ∈ I, z d ^ 2) = 0 from he.symm]
    exact mul_nonneg (sq_nonneg _) hb
  apply le_of_mul_le_mul_right _ hp
  linarith

end NeighbourSteps

#print axioms NeighbourSteps.exclusive
#print axioms NeighbourSteps.discard
#print axioms NeighbourSteps.dyadic
#print axioms NeighbourSteps.aggregate
