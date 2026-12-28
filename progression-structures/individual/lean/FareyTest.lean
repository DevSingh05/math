import Mathlib.Tactic

/-! Pointwise and summed estimates in the two alternatives for a
scaled rational-approximation lattice. -/
namespace FareyTest
open Finset

/-- One short vector, including a denominator far below Q/B.
One can take u to be the maximum of the phase distance and qε,
so exact rational hits are included. -/
theorem short {q B Q C ε u : ℝ} (hq : 0 < q) (hB : 0 < B) (hQ : 0 < Q)
    (hC : 1 ≤ C) (he : 0 < ε) (hu : 0 < u)
    (h₁ : q ≤ C*Q/B) (h₂ : u ≤ 2*C/(B*Q)) (h₃ : q*ε ≤ 2*C/(B*Q)) :
    B^4/(4*C^4) ≤ min 1 ((B*q/Q)^2) / q^2 *
      min (1/u^2) (1/(q*ε)^2) := by
  have hc : 0 < C := by linarith
  have hm : (B*q/(C*Q))^2 ≤ min 1 ((B*q/Q)^2) := by
    have h : B*q/(C*Q) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      nlinarith [(le_div_iff₀ hB).mp h₁]
    apply le_min
    · simpa using pow_le_pow_left₀ (by positivity) h 2
    · apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) hQ
      nlinarith
  have hx : 1/(2*C/(B*Q))^2 ≤ min (1/u^2) (1/(q*ε)^2) := by
    apply le_min
    · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hu.le h₂ 2)
    · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h₃ 2)
  calc
    _ = (B*q/(C*Q))^2 / q^2 * (1/(2*C/(B*Q))^2) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right hm (by positivity))
      hx (by positivity) (by positivity)

/-- One term when an approximant lies in the rectangular window. -/
theorem point {B q Q ε : ℝ} (hb : 2 ≤ B) (hq : 0 < q)
    (hQ : 0 < Q) (he : 0 < ε) (h₁ : B*Q/2 ≤ q) (h₂ : q ≤ B*Q) :
    1/((B*Q)^4*ε^2) ≤ min 1 ((B*q/Q)^2) / q^2 * (1/(q*ε)^2) := by
  have hB : 0 < B := by linarith
  have hs : 1 ≤ B*q / Q := by
    rw [le_div_iff₀ hQ]
    nlinarith [mul_le_mul_of_nonneg_right hb hQ.le,
      mul_le_mul_of_nonneg_right hb hq.le]
  have hm : 1 ≤ (B*q/Q)^2 := by nlinarith
  rw [min_eq_left hm]
  calc
    _ ≤ 1/(q^4*ε^2) := by
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq.le h₂ 4) (sq_nonneg _))
    _ = _ := by field_simp

/-- The sum of the displayed pointwise lower bounds survives truncation
even if their events overlap. -/
theorem truncate {ι : Type*} (s : Finset ι) (v w : ι → ℝ) (cap M : ℝ)
    (h : ∀ i ∈ s, v i ≤ w i) (hm : ∀ i ∈ s, v i ≤ M)
    (hc : (s.card:ℝ)*M ≤ cap) : ∑ i ∈ s, v i ≤ min cap (∑ i ∈ s, w i) := by
  refine le_min ?_ (sum_le_sum h)
  exact (sum_le_sum hm).trans (by simpa using hc)

/-- Substitution of the cell length and microscopic radius. -/
theorem scales {B Q k T A : ℝ} (hb : 0 < B) (hq : 0 < Q) (hk : 0 < k)
    (ht : 0 < T) (ha : 0 < A) :
    1/((B*Q)^4*(A/(Q^2*Real.sqrt k*T))^2) = k*T^2/(A^2*B^4) := by
  rw [div_pow, mul_pow (Q^2*Real.sqrt k), mul_pow (Q^2), Real.sq_sqrt hk.le]
  field_simp

/-- k is the number of coordinates, T the resolution ratio, and B
the denominator window factor. Both alternatives beat sqrt k. -/
theorem gain (T B k : ℝ) (hb : 0 < B) (h₁ : B^2 * T^(1/16:ℝ) = T)
    (h₂ : Real.sqrt k * T^(1/16:ℝ) ≤ B^4) :
    Real.sqrt k * T^(1/16:ℝ) ≤ min (B^4) (Real.sqrt k * T / B^2) := by
  apply le_min h₂
  rw [le_div_iff₀ (by positivity), mul_assoc, mul_comm _ (B^2), h₁]

end FareyTest
#print axioms FareyTest.short
#print axioms FareyTest.point
#print axioms FareyTest.truncate
#print axioms FareyTest.scales
#print axioms FareyTest.gain
