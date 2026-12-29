import Mathlib.Tactic

/-! Order calculations for the projective recurrence in Irrational. -/
namespace MovingOrders

/-- Positive orders strictly below the next threshold stay in the
interior and the update becomes a reflection. -/
theorem interior (c r : ℕ → ℤ) (start : ℕ) (hc : ∀ i, c i < c (i+1))
    (rule : ∀ i, 0 < r i → r (i+1) = c i-r i)
    (h0 : 0 < r start ∧ r start < c start) (n : ℕ) :
    0 < r (start+n) ∧ r (start+n) < c (start+n) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h := hc (start+n)
    have g := rule (start+n) ih.1
    rw [← Nat.add_assoc]
    omega

theorem alternating (c r v : ℕ → ℚ)
    (hr : ∀ i, r (i+1) = c i - r i)
    (hv : ∀ i, v (i+1) + v i = c i) (n : ℕ) :
    r n - v n = (-1)^n * (r 0 - v 0) := by
  induction n with
  | zero => ring1
  | succ n ih =>
    rw [hr, pow_succ]
    linear_combination -(hv n) - ih

theorem no_persistent_offset (a : ℤ) (ha : ∀ n : ℕ, (2:ℤ)^n ∣ a) :
    a = 0 := by
  by_contra h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt a.natAbs (by decide : 1 < (2:ℕ))
  have hv := Int.natAbs_dvd_natAbs.mpr (ha n)
  have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr h) hv
  simp only [Int.natAbs_pow] at ht
  exact (not_le.mpr hn) ht

/-- If a zero-order input is followed by the next threshold, invert
the pair in one operation. -/
theorem pair_inverse {d e y : ℚ} (hd : d ≠ 0) (hy : y ≠ 0) (h : y ≠ -1)
    (he : e ≠ 0) :
    let z := d*(1+1/y)
    let w := e*(1+1/z)
    (e/(d*(w-e))-1)⁻¹ = y := by
  have hp : y+1 ≠ 0 := by intro heq; exact h (by linarith)
  have hz : d*(1+1/y) ≠ 0 := by
    apply mul_ne_zero hd
    field_simp
    exact div_ne_zero hp hy
  have hdif : e*(1+1/(d*(1+1/y)))-e = e/(d*(1+1/y)) := by ring1
  dsimp only
  rw [hdif]
  have hdiv : e/(d*(e/(d*(1+1/y)))) = 1+1/y := by
    have h' : 1+1/y ≠ 0 := (mul_ne_zero_iff.mp hz).2
    field_simp
  rw [hdiv]
  simp

theorem reciprocal_difference {E x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (1+E/x)-(1+E/y) = -E*(x-y)/(x*y) := by
  field_simp
  ring1

/-- The cumulative gain of orders from n to n+k. -/
theorem cumulative (T r : ℕ → ℚ) (n k : ℕ)
    (step : ∀ i, r (i+1) = r i + (T (i+1) - T i)) :
    r (n+k) = r n + (T (n+k)-T n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, step, ih]
    ring1

theorem stability (T r : ℕ → ℚ) (n k : ℕ) {B : ℚ}
    (step : ∀ i, r (i+1) = r i + (T (i+1) - T i))
    (prec : T (n+k) + B ≤ r (n+k)) :
    T n + B ≤ r n := by
  linarith [cumulative T r n k step]

/-- Subtract the stabilized polynomial, keeping the full nonlinear
denominator before passing to a leading order. -/
theorem normalized {E P Pnext m t K : ℚ} (hp : P ≠ 0)
    (hu : P + m*K ≠ 0) (ht : t ≠ 0) :
    (1 + E/(P+m*K) - Pnext)/t =
      (1 + E/P - Pnext)/t - (m*E/t)*K/(P*(P+m*K)) := by
  field_simp
  ring1

theorem leading_offset {τ v : ℝ} (n : ℕ) {base : ℝ} (h : 1 < base)
    (hv : v < τ) (hl : τ*(1-1/base^n) ≤ v) :
    -τ ≤ base^n * (v-τ) ∧ base^n * (v-τ) < 0 := by
  have hpos := pow_pos (show 0 < base by linarith) n
  constructor
  · field_simp at hl
    linarith
  · exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr hv)

#print axioms interior
#print axioms alternating
#print axioms no_persistent_offset
#print axioms pair_inverse
#print axioms reciprocal_difference
#print axioms cumulative
#print axioms stability
#print axioms normalized
#print axioms leading_offset
end MovingOrders
