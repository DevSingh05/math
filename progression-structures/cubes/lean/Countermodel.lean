import Mathlib.Tactic

/-! Some finite ingredients in the construction with repeated labels. -/
namespace RepeatedLabels
open Finset

theorem balance {R : ℕ} (s : ℕ → ℤ)
    (h : ∀ i < R, s (2*i+1) = -s (2*i)) :
    ∑ i ∈ range (2*R), s i = 0 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih (fun i hi => h i (by omega)),
      h R (by omega)]
    simp

theorem same_digit {M B : ℕ} (a c c' r r' : ℕ) :
    ((a+B*c')*M+r' : ℤ) - ((a+B*c)*M+r : ℤ) =
      ((c':ℤ)-c)*(B*M) + ((r':ℤ)-r) := by ring

theorem top_distance {d M T R : ℤ} (ht : M ≤ T)
    (hd : M ≤ d) (c c' r r' : ℤ) (hc : 0 ≤ c) (hc' : c' < 2*R)
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (lr : r < M) (lr' : r' < M)
    (dist : d = (c'-c)*T + (r'-r)) :
    ∃ l, 1 ≤ l ∧ l < 2*R ∧ |d-l*T| < M := by
  have pos : 0 < c'-c := by
    by_contra! hh
    have := mul_nonpos_of_nonpos_of_nonneg hh (by omega : 0 ≤ T)
    omega
  exact ⟨c'-c, by omega, by omega, by rw [abs_lt]; omega⟩

theorem few_forbidden {d M l : ℤ} (hM : 0 < M) (hl : 0 < l)
    {a b : ℤ} (ha : |d - l*a*M| < M) (hb : |d - l*b*M| < M) :
    |a-b| ≤ 1 := by
  rw [abs_lt] at ha hb
  have hm : M ≤ l*M := by nlinarith
  rw [abs_le]
  constructor
  · by_contra! he
    have hi : 2 ≤ b-a := by omega
    nlinarith [mul_le_mul_of_nonneg_right hi (by omega : 0 ≤ l*M)]
  · by_contra! he
    have hi : 2 ≤ a-b := by omega
    nlinarith [mul_le_mul_of_nonneg_right hi (by omega : 0 ≤ l*M)]

/-- An elementary estimate controlling the count of collision differences. -/
theorem collision_count {M Y : ℝ} (hM : 1 ≤ M) (h : M ≤ Y)
    (hh : Y ≤ 4*M^8) :
    M^3 * (1+Y/M^5)^7 ≤ 8^7 * Y^3 := by
  have mp : 0 < M := by linarith
  have yp : 0 < Y := by linarith
  rcases le_total Y (M^5) with a | a
  · have hi : 1+Y/M^5 ≤ 8 := by
      have := (div_le_one (by positivity : 0 < M^5)).mpr a
      linarith
    calc
      _ ≤ Y^3 * 8^7 := by gcongr
      _ = _ := by ring
  · have hi : 1 + Y/M^5 ≤ 2*Y/M^5 := by
      field_simp
      linarith
    calc
      _ ≤ M^3*(2*Y/M^5)^7 := by gcongr
      _ = (2^7 * Y^3 * Y^4) / M^32 := by field_simp
      _ ≤ (2^7 * Y^3 * (4*M^8)^4) / M^32 := by gcongr
      _ = 2^15 * Y^3 := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num

theorem variance {I : Type*} (S : Finset I) (w : I → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ w i) {B : ℝ}
    (hb : ∀ i ∈ S, w i ≤ B) :
    ∑ i ∈ S, (2*w i)^2 ≤ 4*B*∑ i ∈ S, w i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => by nlinarith [mul_le_mul_of_nonneg_left (hb i hi) (hp i hi)]

theorem concentration {M m N V : ℝ} (hM : 0 < M) (hm : 0 < m)
    (hn : m/2 ≤ N*M) (hv : 0 ≤ V) :
    V/N ≤ 2*V*M/m := by
  have hp : 0 < N := by
    by_contra! hh
    nlinarith
  rw [div_le_div_iff₀ hp hm]
  nlinarith [mul_le_mul_of_nonneg_right hn hv]

end RepeatedLabels
#print axioms RepeatedLabels.balance
#print axioms RepeatedLabels.same_digit
#print axioms RepeatedLabels.top_distance
#print axioms RepeatedLabels.few_forbidden
#print axioms RepeatedLabels.collision_count
#print axioms RepeatedLabels.variance
#print axioms RepeatedLabels.concentration
