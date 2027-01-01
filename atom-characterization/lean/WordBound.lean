import Lists

/-!
# Bounded lists at accurate lengths

The coding bound is a hypothesis on all words of a given length.
The table supplies a lower estimate of the complexity of each length,
accurate within a fixed additive error at arbitrarily large lengths.
The recurrent size and its cutoff need only exist.
-/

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

/-- k measures word complexity, K measures complexity of lengths and
h is read from the table. -/
def candidates (k : Word → ℕ) (h : ℕ → ℕ) (a b n : ℕ) : Finset Word :=
  (words n).filter fun w => k w ≤ h n + a + b

variable {k : Word → ℕ} {K h : ℕ → ℕ} {a b n : ℕ} {C : ℝ}

theorem prefix_candidate {x : Tape}
    (htriv : k (stem x n) ≤ K n + b) (hacc : K n ≤ h n + a) :
    stem x n ∈ candidates k h a b n :=
  Finset.mem_filter.mpr ⟨mem_words.mpr List.length_ofFn, by omega⟩

theorem list_width
    (hcode : (∑ w ∈ words n, ((2 : ℝ) ^ k w)⁻¹) ≤ C * ((2 : ℝ) ^ K n)⁻¹)
    (hlo : h n ≤ K n) (a b : ℕ) :
    ((candidates k h a b n).card : ℝ) ≤ C * 2^(a+b) := by
  let L := candidates k h a b n
  let t := ((2 : ℝ) ^ (K n + (a+b)))⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hsub : L ⊆ words n := Finset.filter_subset _ _
  apply le_of_mul_le_mul_right _ ht
  calc
    (L.card : ℝ) * t = ∑ _w ∈ L, t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ L, ((2 : ℝ)^k w)⁻¹ := by
      apply Finset.sum_le_sum
      intro w hw
      have hk : k w ≤ h n + a + b := (Finset.mem_filter.mp hw).2
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num) (show k w ≤ K n + (a+b) by omega))
    _ ≤ ∑ w ∈ words n, ((2 : ℝ)^k w)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ C * ((2 : ℝ)^K n)⁻¹ := hcode
    _ = C * 2^(a+b) * t := by
      unfold t
      rw [pow_add _ (K n), mul_inv_rev, ← mul_assoc, mul_inv_cancel_right₀ (by positivity)]

theorem uniform_width
    (hcode : ∀ n, (∑ w ∈ words n, ((2 : ℝ)^k w)⁻¹) ≤ C * ((2 : ℝ)^K n)⁻¹)
    (hlo : ∀ n, h n ≤ K n) (a b n : ℕ) :
    (candidates k h a b n).card ≤ ⌈C * 2^(a+b)⌉₊ :=
  (Nat.cast_le (α := ℝ)).mp ((list_width (hcode n) (hlo n) a b).trans (Nat.le_ceil _))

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

/-- Composition with finite recovery. The same size, cutoff, increasing
subsequence and isolating prefix work at every requested precision. -/
theorem recovery_of_coding {x : Tape}
    (hcode : ∀ n, (∑ w ∈ words n, ((2 : ℝ)^k w)⁻¹) ≤ C * ((2 : ℝ)^K n)⁻¹)
    (hlo : ∀ n, h n ≤ K n) (hacc : ∀ M, ∃ n ≥ M, K n ≤ h n + a)
    (htriv : ∀ n, k (stem x n) ≤ K n + b) :
    let L := candidates k h a b
    ∃ d ≤ ⌈C * 2^(a+b)⌉₊, ∃ t, (∀ n ≥ t, K n ≤ h n + a → (L n).card ≤ d) ∧
      ∃ N : ℕ → ℕ, StrictMono N ∧
        (∀ i, t ≤ N i ∧ K (N i) ≤ h (N i) + a ∧ (L (N i)).card = d) ∧
        ∃ l, ∀ m, ∃ u : Finset ℕ, (∀ i ∈ u, stem x (N i) ∈ L (N i)) ∧
          ∀ y ∈ cylinder x l, (∀ i ∈ u, stem y (N i) ∈ L (N i)) → y ∈ cylinder x m := by
  let L := candidates k h a b
  let E := {n | K n ≤ h n + a}
  obtain ⟨d, hd, t, ht, N, hN, hr⟩ := retained_lists (L := L) (E := E) hacc
    (fun n _ => uniform_width hcode hlo a b n)
  refine ⟨d, hd, t, ht, N, hN, hr, ?_⟩
  exact finite_recovery (L := fun i => L (N i)) hN.tendsto_atTop
    (fun i => (hr i).2.2.le) x (fun i => prefix_candidate (htriv _) (hr i).2.1)

end

end Narrow

#print axioms Narrow.mem_words
#print axioms Narrow.prefix_candidate
#print axioms Narrow.list_width
#print axioms Narrow.uniform_width
#print axioms Narrow.recurrent_size
#print axioms Narrow.recurrent_infinite
#print axioms Narrow.complete_at_size
#print axioms Narrow.retained_lists
#print axioms Narrow.recovery_of_coding
