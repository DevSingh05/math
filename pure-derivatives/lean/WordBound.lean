import Lists

/-! # Recurrence and complete lists of bounded width -/

open Filter Set PiNat KTail

namespace Narrow

noncomputable section

def words (n : ℕ) : Finset Word :=
  Finset.univ.image (List.ofFn : (Fin n → Bool) → Word)

theorem mem_words {n : ℕ} {w : Word} : w ∈ words n ↔ w.length = n := by
  constructor
  · intro hw
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw
    exact List.length_ofFn
  · rintro rfl
    exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get _⟩

/-- The least eventual upper bound is attained infinitely often. -/
theorem recurrent_size {E : Set ℕ} {w : ℕ → ℕ} {B : ℕ}
    (hE : ∀ N, ∃ n ≥ N, n ∈ E) (hw : ∀ n ∈ E, w n ≤ B) :
    ∃ d ≤ B, ∃ N, (∀ n ≥ N, n ∈ E → w n ≤ d) ∧
      ∀ m, ∃ n ≥ m, n ∈ E ∧ w n = d := by
  classical
  let P (d : ℕ) := ∃ N, ∀ n ≥ N, n ∈ E → w n ≤ d
  have hex : ∃ d, P d := ⟨B, 0, fun n _ hn => hw n hn⟩
  let d := Nat.find hex
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  refine ⟨d, Nat.find_min' hex ⟨0, fun n _ hn => hw n hn⟩, N, hN, ?_⟩
  intro m
  by_contra! hn
  obtain ⟨i, hi, hiE⟩ := hE (max m N)
  have hneq := hn i (le_trans (le_max_left _ _) hi) hiE
  have hle := hN i (le_trans (le_max_right _ _) hi) hiE
  have hd : 0 < d := Nat.zero_lt_of_lt (lt_of_le_of_ne hle hneq)
  apply Nat.find_min hex (m := d-1) (show d-1 < d by omega)
  refine ⟨max m N, ?_⟩
  intro n hnm hne
  have hl : w n ≤ d := hN n (le_trans (le_max_right _ _) hnm) hne
  have hh : w n ≠ d := hn n (le_trans (le_max_left _ _) hnm) hne
  omega

theorem recurrent_infinite {E : Set ℕ} {w : ℕ → ℕ} {B : ℕ}
    (hE : E.Infinite) (hw : ∀ n ∈ E, w n ≤ B) :
    ∃ d ≤ B, ∃ N, (∀ n ≥ N, n ∈ E → w n ≤ d) ∧
      ∀ m, ∃ n ≥ m, n ∈ E ∧ w n = d := by
  apply recurrent_size _ hw
  intro N
  obtain ⟨n, he, hn⟩ := hE.exists_gt N
  exact ⟨n, hn.le, he⟩

/-- Once d distinct entries have appeared beyond the cutoff the list
is complete. This does not require deciding which entries will appear. -/
theorem complete_at_size {L S : Finset Word} {d : ℕ}
    (hsub : S ⊆ L) (hseen : d ≤ S.card) (hmax : L.card ≤ d) : S = L :=
  Finset.eq_of_subset_of_card_le hsub (hmax.trans hseen)


/-- Extract a strictly increasing sequence of complete lists. -/
theorem retained_lists {E : Set ℕ} {L : ℕ → Finset Word} {B : ℕ}
    (hE : ∀ M, ∃ n ≥ M, n ∈ E) (hL : ∀ n ∈ E, (L n).card ≤ B) :
    ∃ d ≤ B, ∃ t, (∀ n ≥ t, n ∈ E → (L n).card ≤ d) ∧
      ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ i, t ≤ N i ∧ N i ∈ E ∧ (L (N i)).card = d := by
  obtain ⟨d, hd, t, ht, hr⟩ := recurrent_size (w := fun n => (L n).card) hE hL
  choose f hf using fun m => hr (max m t)
  let N : ℕ → ℕ := Nat.rec (f 0) (fun _ n => f (n+1))
  have hN : StrictMono N := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact (le_max_left _ _).trans (hf (N i+1)).1
  refine ⟨d, hd, t, ht, N, hN, ?_⟩
  have h (m : ℕ) : t ≤ f m ∧ f m ∈ E ∧ (L (f m)).card = d :=
    ⟨(le_max_right _ _).trans (hf m).1, (hf m).2⟩
  rintro (_ | i)
  · exact h 0
  · exact h (N i + 1)

end

end Narrow

#print axioms Narrow.mem_words
#print axioms Narrow.recurrent_size
#print axioms Narrow.recurrent_infinite
#print axioms Narrow.complete_at_size
#print axioms Narrow.retained_lists
