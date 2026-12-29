import Mathlib.Tactic

/-! Finite algebra for the frequency decomposition at a group of digits. -/
namespace MarkedLevels
open Finset

theorem above {m n k d u : ℕ} (h : n+k ≤ d) :
    m^n * m^k ∣ u * m^d := by
  rw [← pow_add]
  exact dvd_mul_of_dvd_right (pow_dvd_pow m h) _

theorem low {m n : ℕ} (hm : 2 ≤ m) (v : ℕ → ℤ) {D : ℤ}
    (h : ∀ i, |v i| ≤ D) :
    |∑ i ∈ range n, v i * (m:ℤ)^i| ≤ D * ((m:ℤ)^n - 1) := by
  have hm' : 2 ≤ (m:ℤ) := by exact_mod_cast hm
  have hp : 0 ≤ D := (abs_nonneg (v 0)).trans (h 0)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ (m:ℤ)^n by positivity)]
    apply (add_le_add ih (mul_le_mul_of_nonneg_right (h n) (by positivity :
                                                    0 ≤ (m:ℤ)^n))).trans
    linarith only [mul_le_mul_of_nonneg_left hm' (show 0 ≤ D * (m:ℤ)^n by positivity)]

theorem remove {M L : ℤ} (low high offset : ℤ) (h : M * L ∣ high) :
    (high + low + offset) % (M * L) = (low + offset) % (M * L) := by
  rw [add_assoc,Int.add_emod,Int.emod_eq_zero_of_dvd h,zero_add,Int.emod_emod]

theorem marked {m n j a b : ℕ} (ha : n = a*j) (i : ℕ) :
    m^(b*(j+i)) = m^(b*j) * m^(b*i) ∧ m^(a*(j+i)) = m^n * m^(a*i) := by
  simp only [ha,Nat.mul_add,pow_add,and_self]

theorem split {M L : ℕ} (hM : 0 < M) (hL : 0 < L) (u : ℕ) :
    ∃ b a r : ℕ, u = b*(L*M)+a*M+r ∧ a < L ∧ r < M := by
  refine ⟨(u/M)/L,(u/M)%L,u%M,?_,Nat.mod_lt _ hL,Nat.mod_lt _ hM⟩
  have h1 := Nat.div_add_mod u M
  have h2 := congrArg (fun z : ℕ => z*M) (Nat.div_add_mod (u/M) L)
  linarith

theorem bands {P I : Type*} [Fintype P] [Fintype I] [DecidableEq I]
    (l : P → I) (c φ χ : P → ℂ) (phase : I → ℂ)
    (h : ∀ u, φ u = phase (l u) * χ u) :
    ∑ u, c u * φ u = ∑ i, phase i * ∑ u, if l u = i then c u * χ u else 0 := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_congr rfl
  intro u _
  simp [h, mul_ite]
  ring

end MarkedLevels
#print axioms MarkedLevels.above
#print axioms MarkedLevels.low
#print axioms MarkedLevels.remove
#print axioms MarkedLevels.marked
#print axioms MarkedLevels.split
#print axioms MarkedLevels.bands
