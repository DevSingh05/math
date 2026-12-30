import Mathlib.Tactic

/-! Selection from several prime ranges and the two-direction argument.
Weights are nonnegative reals. The small-ball bounds on conditional
moments and the upper tail for the signed average are inputs. -/
namespace AcrossBands
open Finset
variable {ι : Type*}

theorem range_cost (s : Finset ι) (z w : ι → ℝ) {K L : ℝ}
    (hk : 0 ≤ K) (hp : ∀ i ∈ s, 0 < z i)
    (hc : ∀ i ∈ s, z i * w i ≤ K)
    (h : ∑ i ∈ s, (z i)⁻¹ ≤ L) :
    ∑ i ∈ s, w i ≤ K*L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hk)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← div_eq_mul_inv, le_div_iff₀ (hp i hi),mul_comm]
  exact hc i hi

theorem choose_range (s : Finset ι) (z e : ι → ℝ) {K L : ℝ}
    (hs : s.Nonempty) (hp : ∀ i ∈ s, 0 < z i) (hk : 0 ≤ K)
    (budget : ∑ i ∈ s, e i ≤ K*L)
    (h : L ≤ ∑ i ∈ s, (z i)⁻¹) :
    ∃ i ∈ s, z i * e i ≤ K := by
  have hd := budget.trans (mul_le_mul_of_nonneg_left h hk)
  rw [mul_sum] at hd
  obtain ⟨i,hi,le⟩ := exists_le_of_sum_le hs hd
  rw [← div_eq_mul_inv, le_div_iff₀ (hp i hi), mul_comm] at le
  exact ⟨i,hi,le⟩

theorem fourth_event {a b c : ℝ} (hc : 0 < c)
    (mass : 1/2 ≤ 1/4+a) (cs : a^2 ≤ b*c) : 1/(16*c) ≤ b := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 16*c)]
  nlinarith [show 1/4 ≤ a by linarith]

theorem high_tails {a b c : ℝ} (hc : 0 < c)
    (mass : 1/2 ≤ 1/16+a) (cs : a^2 ≤ (2*b)*c) : 1/(16*c) ≤ b := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 16*c)]
  nlinarith [show 7/16 ≤ a by linarith]

theorem interp {d₁ d₂ d₄ v : ℝ} (ha : 0 ≤ d₁) (hv : 0 < v)
    (h₂ : 1/4 ≤ d₂) (h₄ : d₄ ≤ v^2) (h : d₂^3 ≤ d₁^2 * d₄) :
    1/(8*v) ≤ d₁ := by
  have lower : (1/4:ℝ)^3 ≤ d₂^3 := by gcongr
  have hi := mul_le_mul_of_nonneg_left h₄ (sq_nonneg d₁)
  have hl : 0 ≤ d₁*v := mul_nonneg ha hv.le
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 8*v)]
  nlinarith [show (1/8:ℝ)^2 ≤ (d₁*v)^2 by nlinarith]

theorem both_directions {a pos neg : ℝ}
    (absolute : a ≤ pos + neg) (bias : |pos-neg| ≤ a/2) :
    a/4 ≤ pos ∧ a/4 ≤ neg := by
  rw [abs_le] at bias
  constructor <;> linarith

theorem fraction {a x y b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (mass : a/4 ≤ a/8 + x) (cs : x^2 ≤ y*b) : a^2/(64*b) ≤ y := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 64*b)]
  nlinarith [show a/8 ≤ x by linarith]

theorem normalize {q p u l A t : ℝ} (hp : p ≤ 2*q)
    (ht : 0 ≤ t) (hl : 0 < l) (hq : 0 ≤ q) (hA : 2 ≤ A*t^2)
    (hlen : A * u^2 * q ≤ l) : u * Real.sqrt p ≤ t * Real.sqrt l := by
  by_cases pos : 0 ≤ p
  · have h := mul_le_mul_of_nonneg_left hp (sq_nonneg u)
    have h' := mul_le_mul_of_nonneg_right hA (mul_nonneg (sq_nonneg u) hq)
    have h'' := mul_le_mul_of_nonneg_right hlen (sq_nonneg t)
    have e : (u * Real.sqrt p)^2 ≤ (t * Real.sqrt l)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt pos,Real.sq_sqrt hl.le]
      linarith
    exact le_of_sq_le_sq e (by positivity)
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith : p ≤ 0), mul_zero]
    positivity

#print axioms range_cost
#print axioms choose_range
#print axioms fourth_event
#print axioms high_tails
#print axioms interp
#print axioms both_directions
#print axioms fraction
#print axioms normalize
end AcrossBands
