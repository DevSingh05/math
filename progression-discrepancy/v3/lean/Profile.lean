import Mathlib.Tactic
namespace Profile

theorem rounding (k q : ℕ) (hq : 0 < q) :
    let m := (k+q-1)/q
    k ≤ q*m ∧ q*m < k+q := by
  intro m
  have h₁ := Nat.div_mul_le_self (k+q-1) q
  have h₂ := Nat.mod_add_div (k+q-1) q
  have h₃ := Nat.mod_lt (k+q-1) hq
  dsimp [m]
  rw [Nat.mul_comm q]
  rw [Nat.mul_comm q] at h₂
  omega

theorem spike (H D k q m : ℝ) (hq : 0 < q)
    (hr : k ≤ q*m ∧ q*m < k+q)
    (hs : D+2*m ≤ H ∧ H ≤ D+2*m+6) :
    D + 2*k/q ≤ H ∧ H < D + 2*k/q + 8 := by
  constructor
  · have hh : k/q ≤ m := (div_le_iff₀ hq).mpr (by nlinarith [hr.1])
    rw [mul_div_assoc]; linarith [hs.1]
  · have hh : m - 1 < k/q := (lt_div_iff₀ hq).mpr (by nlinarith [hr.2])
    rw [mul_div_assoc]; linarith [hs.2]

theorem tuned_upper (T D H q k r : ℝ) (hq : 1 ≤ q) (hu : k ≤ r + 1)
    (ht : 2*r ≤ q*(T-D)) (hh : H ≤ D + 2*k/q + 8) : H ≤ T+10 := by
  have hv : 2*k/q ≤ T-D+2 := (div_le_iff₀ (by linarith : 0 < q)).mpr (by nlinarith)
  linarith

theorem tuned_lower (T D H q k r : ℝ) (hq : 0 < q) (hu : r ≤ k)
    (ht : 2*r = q*(T-D)) (hh : D+2*k/q ≤ H) : T ≤ H := by
  have hv : T-D ≤ 2*k/q := (le_div_iff₀ hq).mpr (by nlinarith)
  linarith

theorem density_scale (M q b : ℝ) (_hm : 0 ≤ M) (hq : 0 < q) (hb : 0 ≤ b)
    (h : M^2 ≤ b^2*q^3) : M/(q*Real.sqrt q) ≤ b := by
  have hc := Real.sq_sqrt hq.le
  apply (div_le_iff₀ (by positivity : 0 < q*Real.sqrt q)).mpr
  have hs : M^2 ≤ (b*(q*Real.sqrt q))^2 := by
    rw [mul_pow,mul_pow,hc]
    exact h.trans_eq (by ring)
  nlinarith [show 0 ≤ b*(q*Real.sqrt q) by positivity]
end Profile
