import Mathlib.Tactic

/-! Finite covering and entropy bookkeeping for Digits.tex.
The numbers h are conditional entropies measured in base m. -/
namespace DigitCover
open Finset
theorem window {a T R : ℕ} (h : ℕ → ℝ) (bad : Finset ℕ)
    (hp : ∀ n, 0 ≤ h n) (ho : ∀ n, h n ≤ 1)
    {B : ℝ} (hb : 0 ≤ B)
    (cheap : ∀ n ∈ bad, ∑ j ∈ Ico n (n+T), h j ≤ B) :
    ∑ j ∈ (Ico (a-R) (a+T)).filter
       (fun j => ∃ n ∈ bad, a ≤ n ∧ n < a+T ∧ j ≤ n ∧ n < j+R), h j ≤ R + B := by
  classical
  let S := bad ∩ Ico a (a+T)
  by_cases hs : S.Nonempty
  · let n := S.min' hs
    have hn : n ∈ S := min'_mem S hs
    obtain ⟨hnb,hna⟩ := mem_inter.mp hn
    have ha := mem_Ico.mp hna
    have sub : (Ico (a-R) (a+T)).filter
        (fun j => ∃ l ∈ bad, a ≤ l ∧ l < a+T ∧ j ≤ l ∧ l < j+R)
         ⊆ Ico (n-R) (n+T) := by
      intro j hj
      obtain ⟨hj,l,hl,h1,h2,_,h4⟩ := mem_filter.mp hj
      have hj' := mem_Ico.mp hj
      have hn' : n ≤ l := min'_le S l (mem_inter.mpr ⟨hl,mem_Ico.mpr ⟨h1,h2⟩⟩)
      exact mem_Ico.mpr (by omega)
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => hp i)
    have decomp : Ico (n-R) (n+T) = Ico (n-R) n ∪ Ico n (n+T) := by
      ext j
      simp only [mem_Ico,mem_union]
      omega
    rw [decomp, sum_union (by
       simp only [disjoint_left,mem_Ico]
       omega)]
    apply add_le_add _ (cheap n hnb)
    have hc : #(Ico (n-R) n) ≤ R := by rw [Nat.card_Ico]; omega
    apply le_trans (sum_le_sum (s := Ico (n-R) n) fun i _ => ho i)
    simpa using (show (#(Ico (n-R) n):ℝ) ≤ R by exact_mod_cast hc)
  · have he : (Ico (a-R) (a+T)).filter
        (fun j => ∃ l ∈ bad, a ≤ l ∧ l < a+T ∧ j ≤ l ∧ l < j+R) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨_,l,hl,h1,h2,_⟩ := mem_filter.mp hj
      exact hs ⟨l,mem_inter.mpr ⟨hl,mem_Ico.mpr ⟨h1,h2⟩⟩⟩
    rw [he,sum_empty]
    positivity

theorem remaining (I S : Finset ℕ) (h : ℕ → ℝ)
    {cost debt : ℝ} (ho : ∀ n, h n ≤ 1)
    (hi : (#I:ℝ)/2 - debt ≤ ∑ j ∈ I, h j)
    (hb : ∑ j ∈ I ∩ S, h j ≤ cost) :
    (#I:ℝ)/2 - debt - cost ≤ (#(I \ S):ℝ) := by
  have hg : ∑ j ∈ I \ S, h j ≤ (#(I \ S):ℝ) := by
    simpa using sum_le_sum (s := I \ S) (fun i _ => ho i)
  have hh := sum_inter_add_sum_sdiff I S h
  linarith

end DigitCover
#print axioms DigitCover.window
#print axioms DigitCover.remaining
