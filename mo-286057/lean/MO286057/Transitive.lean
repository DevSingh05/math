/-
The automorphism group of a perfect matching (centraliser of the involution `m`) is transitive
on injective tuples with a given "red pattern" (which pairs of positions are partners).
-/
import Mathlib

namespace MO286057
open Equiv

variable {V : Type*} [DecidableEq V]

theorem swap_partner_comm (m : Perm V) (hm2 : ∀ v, m (m v) = v) (x : V) :
    m * swap x (m x) = swap x (m x) * m := by
  rw [Equiv.mul_swap_eq_swap_mul, hm2, swap_comm]

theorem swap_swap_comm (m : Perm V) (hm2 : ∀ v, m (m v) = v) (hm1 : ∀ v, m v ≠ v) (x x' : V)
    (h1 : x ≠ x') (h2 : x' ≠ m x) :
    m * (swap x x' * swap (m x) (m x')) = (swap x x' * swap (m x) (m x')) * m := by
  have h3 : x ≠ m x' := fun e => h2 (by rw [e, hm2])
  have hd : Perm.Disjoint (swap x x') (swap (m x) (m x')) := by
    apply Perm.disjoint_swap_swap
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true, m.injective.eq_iff]
    exact ⟨⟨h1, (hm1 x).symm, h3⟩, ⟨h2, (hm1 x').symm⟩, h1⟩
  calc m * (swap x x' * swap (m x) (m x'))
      = (m * swap x x') * swap (m x) (m x') := by rw [mul_assoc]
    _ = swap (m x) (m x') * (m * swap (m x) (m x')) := by
        rw [Equiv.mul_swap_eq_swap_mul m x x', mul_assoc]
    _ = swap (m x) (m x') * (swap x x' * m) := by
        rw [Equiv.mul_swap_eq_swap_mul m (m x) (m x'), hm2, hm2]
    _ = (swap x x' * swap (m x) (m x')) * m := by
        rw [← mul_assoc, hd.commute.eq]

/-- Extension lemma: two injective families with the same partner pattern differ by an
automorphism of the matching (proved by induction on a finite set of indices, using explicit
(double) transpositions). -/
theorem exists_centralizer_extend {ι : Type*} [DecidableEq ι] (m : Perm V)
    (hm2 : ∀ v, m (m v) = v) (hm1 : ∀ v, m v ≠ v)
    (a a' : ι → V) (ha : Function.Injective a) (ha' : Function.Injective a')
    (hpat : ∀ i i', m (a i) = a i' ↔ m (a' i) = a' i') (s : Finset ι) :
    ∃ h : Perm V, m * h = h * m ∧ ∀ i ∈ s, h (a i) = a' i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨h, hc, hs⟩ := ih
    have hc' : ∀ v, h (m v) = m (h v) := fun v => by
      have := congrArg (fun f : Perm V => f v) hc
      simpa [Perm.mul_apply] using this.symm
    by_cases hx : h (a j) = a' j
    · exact ⟨h, hc, fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi
        exacts [hx, hs i hi]⟩
    · have n1 : ∀ i ∈ s, a' i ≠ h (a j) := by
        intro i hi e
        rw [← hs i hi] at e
        exact hj ((ha (h.injective e)) ▸ hi)
      have n2 : ∀ i ∈ s, a' i ≠ a' j := fun i hi e => hj (ha' e ▸ hi)
      have n3 : ∀ i ∈ s, m (a' i) ≠ h (a j) := by
        intro i hi e
        have e1 : h (m (a i)) = h (a j) := by rw [hc', hs i hi, e]
        have e2 := (hpat i j).mp (h.injective e1)
        exact hx (by rw [← e, e2])
      have n4 : ∀ i ∈ s, m (a' i) ≠ a' j := by
        intro i hi e
        have e2 := (hpat i j).mpr e
        apply hx
        rw [← e2, hc', hs i hi, e]
      have n3' : ∀ i ∈ s, a' i ≠ m (h (a j)) := fun i hi e => n3 i hi (by rw [e, hm2])
      have n4' : ∀ i ∈ s, a' i ≠ m (a' j) := fun i hi e => n4 i hi (by rw [e, hm2])
      by_cases hxx : a' j = m (h (a j))
      · refine ⟨swap (h (a j)) (m (h (a j))) * h, ?_, ?_⟩
        · rw [← mul_assoc, swap_partner_comm m hm2, mul_assoc, hc, mul_assoc]
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · rw [Perm.mul_apply, swap_apply_left, hxx]
          · rw [Perm.mul_apply, hs i hi, swap_apply_of_ne_of_ne (n1 i hi) (n3' i hi)]
      · refine ⟨swap (h (a j)) (a' j) * swap (m (h (a j))) (m (a' j)) * h, ?_, ?_⟩
        · rw [← mul_assoc, swap_swap_comm m hm2 hm1 _ _ hx hxx, mul_assoc, hc]
          simp only [mul_assoc]
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · rw [Perm.mul_apply, Perm.mul_apply,
              swap_apply_of_ne_of_ne (fun e => hm1 _ e.symm) (fun e => hxx (by rw [e, hm2])),
              swap_apply_left]
          · rw [Perm.mul_apply, Perm.mul_apply, hs i hi,
              swap_apply_of_ne_of_ne (n3' i hi) (n4' i hi),
              swap_apply_of_ne_of_ne (n1 i hi) (n2 i hi)]

end MO286057
