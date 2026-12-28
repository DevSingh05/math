import Mathlib.Tactic

namespace Packing

/-- Window size rules in integer units of q. Let α l / q be represented by a/b
where a,b are integers. The floor is lifted to one at small scales. -/
theorem small_window (a b L : ℕ) (hb : 0 < b) (hL : 0 < L) (ha : a ≤ b*L) :
    let k := max 1 (a / b)
    k ≤ L ∧ a ≤ 2*k*b ∧ (k-1)*b ≤ a := by
  intro k
  have hr := Nat.mod_add_div a b
  have hl := Nat.mod_lt a hb
  have hh := Nat.div_mul_le_self a b
  have hu : a/b ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ hb
    rw [mul_comm L]
    exact hh.trans ha
  unfold k
  constructor
  · omega
  rcases le_or_gt (a/b) 1 with h|h
  · rw [max_eq_left h]
    have hh' := Nat.mul_le_mul_left b h
    rw [mul_one] at hh'
    constructor
    · simp
      omega
    · simp
  · rw [max_eq_right h.le]
    have hh' := Nat.mul_le_mul_left b h.le
    rw [mul_one] at hh'
    rw [Nat.mul_assoc, Nat.sub_mul, one_mul]
    rw [Nat.mul_comm b (a/b)] at *
    constructor <;> omega

/-- Each error is counted in at most k windows. After normalizing by
their common length k*q, its total weight is at most 1/q. -/
theorem weighted_errors (q k e visits : ℝ) (hq : 0 < q) (hk : 0 < k)
    (hv : visits ≤ k*e) : visits/(k*q) ≤ e/q := by
  rw [div_le_div_iff₀ (by positivity) hq]
  nlinarith [mul_le_mul_of_nonneg_right hv hq.le]

theorem pack_count {r s a P q trials good E : ℝ}
    (hs : 0 < s) (hq : 0 < q) (ht : (1-a)*P ≤ trials*q)
    (he : E*q ≤ r*P) (hb : s*(trials-good) ≤ E) :
    (1-a-r/s)*P/q ≤ good := by
  rw [div_le_iff₀ hq,sub_mul,div_mul_eq_mul_div,sub_le_comm,le_div_iff₀ hs]
  nlinarith [mul_le_mul_of_nonneg_right hb hq.le, mul_le_mul_of_nonneg_right ht hs.le]

#print axioms small_window
#print axioms weighted_errors
#print axioms pack_count
end Packing
