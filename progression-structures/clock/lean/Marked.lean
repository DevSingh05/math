import Mathlib.Tactic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Divisors

/-! Distinct denominators for the sparse set of steps. -/
namespace Marks
open Finset

def idx (m e : ℕ) := e / e.gcd m
def marked (m r : ℕ) := (m*r).divisors.filter (fun e => idx m e = r)
def weight (m r : ℕ) := ∑ e ∈ marked m r, e.totient

theorem reduces {m r e : ℕ} (hm : 0 < m) :
    idx m e ∣ r ↔ e ∣ m*r := by
  have hg := Nat.gcd_pos_of_pos_right e hm
  have hd := Nat.gcd_dvd_right e m
  have he := Nat.gcd_dvd_left e m
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have eq : e.gcd m * (m / e.gcd m * r) = m*r := by
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' hd]
  unfold idx
  constructor
  · intro h
    rw [← eq]
    exact (Nat.div_dvd_iff_dvd_mul he hg).mp (dvd_mul_of_dvd_right h _)
  · intro h
    rw [← eq] at h
    exact hc.dvd_of_dvd_mul_left ((Nat.div_dvd_iff_dvd_mul he hg).mpr h)

theorem membership {m r n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ∈ n.divisors) :
    ((m*n).divisors.filter (fun e => idx m e = r)) = marked m r := by
  have rp := Nat.pos_of_mem_divisors hr
  ext e
  simp only [marked,mem_filter,Nat.mem_divisors]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨⟨(reduces hm).mp (dvd_of_eq h),mul_ne_zero hm.ne' rp.ne'⟩, h⟩
  · rintro ⟨h,hi⟩
    exact ⟨⟨h.1.trans (Nat.mul_dvd_mul_left m (Nat.mem_divisors.mp hr).1),
      mul_ne_zero hm.ne' hn.ne'⟩,hi⟩

theorem total {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∑ r ∈ n.divisors, weight m r = m*n := by
  have maps : ∀ i ∈ (m*n).divisors, idx m i ∈ n.divisors := by
    intro i hi
    exact Nat.mem_divisors.mpr ⟨(reduces hm).mpr (Nat.mem_divisors.mp hi).1,hn.ne'⟩
  have h := sum_fiberwise_of_maps_to maps Nat.totient
  rw [Nat.sum_totient] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun i hi => by rw [membership hm hn hi]; rfl

theorem totient_mass {m : ℕ} (hm : 0 < m) (r : ℕ) :
    weight m r = m*r.totient := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r = 0
    · simp [hr,weight,marked]
    have h0 : ∑ t ∈ r.divisors, weight m t =
        ∑ t ∈ r.divisors, m*t.totient := by
      rw [total hm (Nat.pos_of_ne_zero hr),← mul_sum,Nat.sum_totient]
    have h1 : ∑ t ∈ r.divisors.erase r, weight m t =
        ∑ t ∈ r.divisors.erase r, m*t.totient := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨hne, hmem⟩ := mem_erase.mp ht
      exact ih t (lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hr)
        (Nat.mem_divisors.mp hmem).1) hne)
    have mem : r ∈ r.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hr⟩
    rw [← sum_erase_add _ _ mem,← sum_erase_add _ (fun t => m*t.totient) mem,h1] at h0
    exact Nat.add_left_cancel h0

theorem unique {m e a b : ℕ} (ha : e ∈ marked m a) (hb : e ∈ marked m b) :
    a = b := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2

theorem later {m e r : ℕ} (h : e ∈ marked m r) : r ≤ e := by
  rw [← (mem_filter.mp h).2]
  exact Nat.div_le_self _ _

theorem quarter {m r : ℕ} (hm : 0 < m) (hr : r ≤ 4*r.totient) :
    m*r ≤ 4*weight m r := by
  rw [totient_mass hm, mul_left_comm 4 m]
  exact Nat.mul_le_mul_left _ hr

#print axioms reduces
#print axioms membership
#print axioms total
#print axioms totient_mass
#print axioms unique
#print axioms later
#print axioms quarter
end Marks
