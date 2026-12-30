import Mathlib.Tactic

/-! Multiplicity in the sum of squared Fourier coefficients over steps. -/
namespace ManyRows
open Finset

theorem prime_unique {q p h k R : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : R ≤ p) (hr : 0 < h) (hh : h < R) (he : h*q = k*p) :
    q = p ∧ h = k := by
  have hd : p ∣ h*q := he.symm ▸ dvd_mul_left p k
  have hn : ¬p ∣ h := fun x => (hh.trans_le pq).not_ge (Nat.le_of_dvd hr x)
  have e := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp hd).resolve_left hn)
  subst q
  exact ⟨rfl,mul_right_cancel₀ hp.ne_zero he⟩

theorem count_energy {I : Type*} [DecidableEq I] (A : Finset I)
    (n : I → ℕ) (weights : ℕ → ℝ) (nonneg : ∀ j, 0 ≤ weights j)
    (M L : ℕ) (range_bound : ∀ i ∈ A, n i < M)
    (multiplicity : ∀ j, (A.filter fun i => n i = j).card ≤ L) :
    ∑ i ∈ A, weights (n i) ≤ L * ∑ j ∈ range M, weights j := by
  classical
  calc
    _ = ∑ i ∈ A, ∑ j ∈ range M, if n i = j then weights j else 0 := by
      apply sum_congr rfl
      intro i hi
      simp [range_bound i hi]
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro j _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast multiplicity j) (nonneg _)

theorem budget {I : Type*} (A : Finset I) (s : I → ℝ) {a B : ℝ}
    (small : ∀ i ∈ A, s i ≤ a) (h : ∑ i ∈ A, (2:ℝ)^(-s i) ≤ B) :
    A.card * (2:ℝ)^(-a) ≤ B := by
  have e : ∑ _i ∈ A, (2:ℝ)^(-a) ≤ B :=
    le_trans (sum_le_sum fun i hi => Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (neg_le_neg (small i hi))) h
  simpa [nsmul_eq_mul] using e

#print axioms prime_unique
#print axioms count_energy
#print axioms budget
end ManyRows
