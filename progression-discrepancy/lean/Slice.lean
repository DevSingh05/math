import Repeat
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic

namespace Slice
open Finset Repeat
variable {κ : Type} [Fintype κ] {β : Type}

/-- Length indices in a single colour. One sum advances, the other is held fixed. -/
def Chain (y : ℕ → ℤ) (z : ℕ → β) (c : ℕ → κ) (a : ℤ) (N i k : ℕ) : Prop :=
  ∃ b : ℕ → ℕ, b 0 = i ∧ (∀ t ≤ k, b t < N ∧ z (b t) = z i ∧ c (b t) = c i) ∧
    ∀ t < k, b t < b (t+1) ∧ y (b t)+a ≤ y (b (t+1))

def Width (y : ℕ → ℤ) (z : ℕ → β) (a : ℤ) (N w : ℕ) :=
  ∀ s : Finset ℕ, s ⊆ range N →
    (∀ i ∈ s, ∀ j ∈ s, i < j → z i = z j → y j < y i+a) → s.card ≤ w

variable {y : ℕ → ℤ} {z : ℕ → β} {a : ℤ} {c : ℕ → κ} {N i j k w : ℕ}

omit [Fintype κ] in
theorem prepend (hj : Chain y z c a N j k) (hlt : i < j) (hc : c i = c j)
    (hz : z i = z j) (hy : y i+a ≤ y j) : Chain y z c a N i (k+1) := by
  obtain ⟨b,hb,hm,hd⟩ := hj
  let v : ℕ → ℕ := fun n => match n with | 0 => i | t+1 => b t
  refine ⟨v,rfl,?_,?_⟩
  · intro t ht
    cases t with
    | zero =>
      have h₁ := (hm 0 (Nat.zero_le _)).1
      rw [hb] at h₁
      exact ⟨hlt.trans h₁,rfl,rfl⟩
    | succ t =>
      rw [hc,hz]
      exact hm t (by omega)
  · intro t ht
    cases t with
    | zero =>
      change i < b 0 ∧ y i+a ≤ y (b 0)
      rw [hb]
      omega
    | succ t => exact hd t (by omega)

/-- A deterministic bound valid even when the colours depend on the whole walk. -/
theorem count (hw : Width y z a N w) (c : ℕ → κ) (k : ℕ)
    (s : Finset ℕ) (hs : s ⊆ range N) (hf : ∀ i ∈ s, ¬ Chain y z c a N i k) :
    s.card ≤ k * (Fintype.card κ * w) := by
  classical
  induction k generalizing s with
  | zero =>
    have he : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hf i hi ⟨fun _ => i,rfl,fun _ _ => ⟨mem_range.mp (hs hi),rfl,rfl⟩,
        fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    simp [he]
  | succ k ih =>
    let U := s.filter (fun i => ¬Chain y z c a N i k)
    let V := fun q : κ => s.filter (fun i => c i = q ∧ Chain y z c a N i k)
    have hu : U.card ≤ k*(Fintype.card κ*w) := by
      apply ih U ((filter_subset _ _).trans hs)
      exact fun i hi => (mem_filter.mp hi).2
    have hv : ∀ a, (V a).card ≤ w := by
      intro a
      apply hw _ ((filter_subset _ _).trans hs)
      intro i hi j hj hlt hz
      obtain ⟨h₁,he,_⟩ := mem_filter.mp hi
      obtain ⟨_,he',hj'⟩ := mem_filter.mp hj
      by_contra! h
      exact hf i h₁ (prepend hj' hlt (he.trans he'.symm) hz h)
    have hc : s ⊆ U ∪ univ.biUnion V := by
      intro i hi
      by_cases h : Chain y z c a N i k
      · exact mem_union_right _ (mem_biUnion.mpr ⟨c i,mem_univ _,mem_filter.mpr ⟨hi,rfl,h⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    have ht : (univ.biUnion V).card ≤ Fintype.card κ * w :=
      card_biUnion_le.trans ((sum_le_sum (fun a _ => hv a)).trans (by simp))
    rw [Nat.succ_mul]
    exact (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add hu ht))

end Slice
