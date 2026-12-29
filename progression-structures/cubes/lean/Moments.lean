import Mathlib.Tactic

/-! From all nonempty sign moments to a complete joint law. -/
namespace CornerMoments
open Finset
variable {I J : Type*}

theorem pattern (s : Finset I) (a x : I → ℝ)
    (ha : ∀ i ∈ s, a i = 1 ∨ a i = -1)
    (hx : ∀ i ∈ s, x i = 1 ∨ x i = -1)
    [Decidable (∀ i ∈ s, x i = a i)] :
    (if ∀ i ∈ s, x i = a i then (2:ℝ)^s.card else 0) =
         ∑ t ∈ s.powerset, ∏ i ∈ t, a i * x i := by
  rw [← prod_one_add]
  split_ifs with h
  · rw [prod_congr rfl (show ∀ i ∈ s, 1+a i*x i = 2 from by
      intro i hi
      rw [h i hi]
      rcases ha i hi with he|he <;> norm_num [he])]
    simp
  · push Not at h
    obtain ⟨i,hi,hne⟩ := h
    symm
    apply prod_eq_zero hi
    rcases ha i hi with h1|h1 <;> rcases hx i hi with h2|h2
    · exact (hne (h2.trans h1.symm)).elim
    · norm_num [h1,h2]
    · norm_num [h1,h2]
    · exact (hne (h2.trans h1.symm)).elim

theorem margin (s : Finset I) (p : Finset I → ℝ) (u : ℝ) (h : p ∅ = 1)
    (hu : 0 ≤ u) (hp : ∀ t ∈ s.powerset, t ≠ ∅ → |p t| ≤ u) :
    |(∑ t ∈ s.powerset, p t) - 1| ≤ (2:ℝ)^s.card * u := by
  classical
  rw [← h, ← sum_erase_eq_sub (show ∅ ∈ s.powerset by simp)]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _t ∈ s.powerset.erase ∅, u := sum_le_sum fun t ht =>
      hp t (mem_erase.mp ht).2 (mem_erase.mp ht).1
    _ ≤ ∑ _t ∈ s.powerset, u :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => hu
    _ = _ := by simp

theorem combine (s : Finset I) (w : I → ℝ) (f : I → Finset J → ℝ)
    (t : Finset J) :
    ∑ i ∈ s, w i * (∑ A ∈ t.powerset, f i A) =
       ∑ A ∈ t.powerset, ∑ i ∈ s, w i * f i A := by
  simp_rw [mul_sum]
  exact sum_comm

theorem sixteen : (2:ℕ)^(2^4) = 65536 := by norm_num

end CornerMoments
#print axioms CornerMoments.pattern
#print axioms CornerMoments.margin
#print axioms CornerMoments.combine
#print axioms CornerMoments.sixteen
