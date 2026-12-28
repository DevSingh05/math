import Mathlib.Tactic

namespace Seven

/-- Trace and norm alternatives for the irrational expanding root. -/
theorem alternatives (a b : ℝ) (t m : ℤ) (lo : 5/2 < a) (hi : a < 7/2)
    (ne : a ≠ 3) (dom : |b| < a) (trace : a+b=t) (norm : a*b=m) :
    (t=1 ∧ (m= -4 ∨ m= -5 ∨ m= -7 ∨ m= -8)) ∨
    (t=2 ∧ (m= -2 ∨ m= -4 ∨ m= -5)) ∨
    (t=3 ∧ (m=1 ∨ m= -1)) ∨ (t=4 ∧ m=2) := by
  have hb := abs_lt.mp dom
  have l : (0:ℝ) < t := by linarith
  have h : (t:ℝ) < 7 := by linarith
  have h0 : 0 < t := by exact_mod_cast l
  have h1 : t < 7 := by exact_mod_cast h
  have gap (x y : ℤ) (hx : (x:ℝ)<m) (hy : (m:ℝ)<y) : x<m ∧ m<y :=
    ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
  interval_cases t <;> norm_num at trace <;> rcases lt_or_gt_of_ne ne with h3 | h3
  · have := gap (-6) (-3) (by push_cast; nlinarith) (by push_cast; nlinarith)
    omega
  · have := gap (-9) (-6) (by push_cast; nlinarith) (by push_cast; nlinarith)
    omega
  · have := gap (-3) (-1) (by push_cast; nlinarith) (by push_cast; nlinarith)
    omega
  · have := gap (-6) (-3) (by push_cast; nlinarith) (by push_cast; nlinarith)
    omega
  · have := gap (0) (2) (by push_cast; nlinarith) (by push_cast; nlinarith)
    omega
  · have := gap (-2) (0) (by push_cast; nlinarith) (by push_cast; nlinarith)
    omega
  · have := gap (3) (4) (by push_cast; nlinarith) (by push_cast; nlinarith)
    omega
  · have := gap (1) (3) (by push_cast; nlinarith) (by push_cast; nlinarith)
    omega
  · have := gap (6) (7) (by push_cast; nlinarith) (by push_cast; nlinarith)
    omega
  · have := gap (5) (6) (by push_cast; nlinarith) (by push_cast; nlinarith)
    omega
  · exfalso; linarith
  · have := gap (8) (9) (by push_cast; nlinarith) (by push_cast; nlinarith [sq_pos_of_pos (sub_pos.mpr h3)])
    omega

theorem divisibility (T D : ℤ) (ht : 2 ∣ T) (hd : 2 ∣ D)
    (z : ℕ → ℤ) (hz : ∀ n, z (n+2) = T*z (n+1)-D*z n) (i : ℕ) :
    (2:ℤ)^i ∣ z (2*i) ∧ (2:ℤ)^i ∣ z (2*i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have a : (2:ℤ)^(i+1) ∣ z (2*i+2) := by
      rw [hz,pow_succ']
      exact dvd_sub (mul_dvd_mul ht ih.2) (mul_dvd_mul hd ih.1)
    rw [show 2*(i+1) = 2*i+2 by omega]
    refine ⟨a,?_⟩
    rw [show 2*i+2+1=2*i+1+2 by omega,hz]
    refine dvd_sub (dvd_mul_of_dvd_right a _) ?_
    rw [pow_succ']
    exact mul_dvd_mul hd ih.2

#print axioms alternatives
#print axioms divisibility
end Seven
