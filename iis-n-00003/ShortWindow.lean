import Mathlib

namespace ShortBinomialWindow

/-- Missing the units carry is exactly a lattice point immediately above the hyperbola. -/
theorem strip_iff {n k p : ℕ} (hp : 0<p) (hlo : k<2*p) (hhi : p≤k) :
    k-p ≤ n%p ↔ ∃ j : ℕ, n < j*p ∧ j*p ≤ n+(2*p-k) := by
  have hrem := Nat.mod_lt n hp
  have hdiv := Nat.div_add_mod n p
  constructor
  · intro h
    refine ⟨n/p+1, ?_, ?_⟩ <;> rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n/p) p] <;> omega
  · rintro ⟨j,hj,ht⟩
    have hj' : n/p < j := (Nat.div_lt_iff_lt_mul hp).mpr hj
    have hm := Nat.mul_le_mul_right p (show n/p+1 ≤ j by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n/p) p] at hm
    omega

/-- All primes that fail divisibility necessarily have the lattice point.
The converse may fail because of a higher-place carry. -/
theorem missed_prime_in_strip {n k p : ℕ} (hp : p.Prime) (hkn : k≤n)
    (hlo : k<2*p) (hhi : p≤k) (miss : ¬p ∣ n.choose k) :
    ∃ j : ℕ, n < j*p ∧ j*p ≤ n+(2*p-k) := by
  apply (strip_iff hp.pos hlo hhi).mp
  by_contra! h
  have hmod : k%p = k-p := by
    rw [Nat.mod_eq_sub_mod hhi,Nat.mod_eq_of_lt (by omega)]
  have hc : p ≤ k%p + (n-k)%p := by
    by_contra! fail
    have he := Nat.add_mod k (n-k) p
    rw [Nat.add_sub_of_le hkn,Nat.mod_eq_of_lt fail] at he
    omega
  have hpos : 0<n := by have := hp.pos; omega
  have hlog : 1 ≤ Nat.log p n :=
    (Nat.le_log_iff_pow_le hp.one_lt hpos.ne').mpr (by simpa using hhi.trans hkn)
  have hv := Nat.factorization_choose hp hkn (Nat.lt_succ_self (Nat.log p n))
  have hm : 1 ∈ (Finset.Ico 1 (Nat.log p n+1)).filter
      (fun i => p^i ≤ k % p^i + (n-k) % p^i) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by simpa using hc⟩
  exact miss (Nat.dvd_of_factorization_pos (by rw [hv]; exact (Finset.card_pos.mpr ⟨1,hm⟩).ne'))

#print axioms missed_prime_in_strip
end ShortBinomialWindow
