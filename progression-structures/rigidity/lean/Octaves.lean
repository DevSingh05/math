import Mathlib.Tactic

/-! Estimates for the interval obstruction. -/
namespace Octaves
open Finset Real

/-- A displacement by five times the mean makes the two
intervals that witness the total variation disjoint. -/
theorem shift {a x : ℝ} (ha : 0 < a) (hx : |x| ≤ 4*a) :
    4*a < |x+2*(5*a)| := by
  have hh := (abs_le.mp hx).1
  linarith [le_abs_self (x+2*(5*a))]

/-- One node of the telescope of prefix maxima. -/
theorem split {u a b c d e f g h : ℝ}
    (ha : a ≤ u) (hb : b ≤ u) (hc : c ≤ u) (hd : d ≤ u)
    (he : e ≤ u) (hf : f ≤ u) (hg : g ≤ u) (hh : h ≤ u) :
    |b-f|/8 ≤ u-(a+b+c+d+e+f+g+h)/8 := by
  rcases le_total 0 (b-f) with hp|hn
  · rw [abs_of_nonneg hp]; linarith
  · rw [abs_of_nonpos hn]; linarith

theorem oscillation {a j : ℝ} (ha : 0 < a) (hj : 0 ≤ j)
    (h : 1/2 ≤ 5*a*sqrt j) : (1/a)^2 ≤ 100*j := by
  have he : 1/a ≤ 10*sqrt j := by
    apply (div_le_iff₀ ha).mpr
    linarith
  have h2 := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,sq_sqrt hj] at h2
  linarith

/-- Weighted Cauchy--Schwarz twice give exactly the three powers of
the number of levels after squaring the final estimate. -/
theorem aggregate {ι : Type*} (I : Finset ι) (a w j : ι → ℝ)
    (ha : ∀ i ∈ I, 0 < a i) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hj : ∀ i ∈ I, 0 ≤ j i) (h : ∀ i ∈ I, 1/2 ≤ 5*a i*sqrt (j i)) :
    (∑ i ∈ I, w i)^3 ≤ 100*(∑ i ∈ I, w i*a i)^2 * (∑ i ∈ I, w i*j i) := by
  let W := ∑ i ∈ I, w i
  let U := ∑ i ∈ I, w i*a i
  let T := ∑ i ∈ I, w i*(1/a i)
  let V := ∑ i ∈ I, w i*j i
  have hW : 0 ≤ W := sum_nonneg hw
  have h1 : W^2 ≤ U*T := by
    have hh := sum_mul_sq_le_sq_mul_sq I
      (fun i => sqrt (w i * a i)) (fun i => sqrt (w i * (1/a i)))
    have e₁ : ∑ i ∈ I, sqrt (w i*a i) * sqrt (w i*(1/a i)) = W := by
      refine sum_congr rfl fun i hi => ?_
      have ht := ha i hi
      rw [← Real.sqrt_mul (mul_nonneg (hw i hi) ht.le),
          show w i*a i*(w i*(1/a i)) = w i^2 by field_simp,
          Real.sqrt_sq (hw i hi)]
    have e₂ : ∑ i ∈ I, sqrt (w i*a i)^2 = U :=
      sum_congr rfl fun i hi => sq_sqrt (mul_nonneg (hw i hi) (ha i hi).le)
    have e₃ : ∑ i ∈ I, sqrt (w i*(1/a i))^2 = T :=
      sum_congr rfl fun i hi =>
        sq_sqrt (mul_nonneg (hw i hi) (one_div_nonneg.mpr (ha i hi).le))
    rwa [e₁,e₂,e₃] at hh
  have h2 : T^2 ≤ W*(100*V) := by
    have hh := sum_mul_sq_le_sq_mul_sq I
      (fun i => sqrt (w i)) (fun i => sqrt (w i)*(1/a i))
    have e₁ : ∑ i ∈ I, sqrt (w i)*(sqrt (w i)*(1/a i)) = T := by
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_assoc,← sq,sq_sqrt (hw i hi)]
    have e₂ : ∑ i ∈ I, sqrt (w i)^2 = W :=
      sum_congr rfl fun i hi => sq_sqrt (hw i hi)
    rw [e₁,e₂] at hh
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ hW
    dsimp [V]
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_pow,sq_sqrt (hw i hi),mul_left_comm (100:ℝ)]
    exact mul_le_mul_of_nonneg_left (oscillation (ha i hi) (hj i hi) (h i hi)) (hw i hi)
  change W^3 ≤ 100*U^2*V
  rcases hW.eq_or_lt with h0|hp
  · have hv : 0 ≤ V := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hj i hi)
    rw [← h0]
    norm_num
    positivity
  apply le_of_mul_le_mul_left _ hp
  have hh := pow_le_pow_left₀ (sq_nonneg W) h1 2
  rw [mul_pow] at hh
  linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg U)]

end Octaves
#print axioms Octaves.shift
#print axioms Octaves.split
#print axioms Octaves.oscillation
#print axioms Octaves.aggregate
