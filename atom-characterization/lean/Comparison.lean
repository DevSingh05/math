import KTail

/-!
# Comparing length tails with delayed enumeration

A stage and a finite word can be encoded by appending a delimiter
and a unary stage label. Injective encodings turn pointwise lower
bounds on assigned weights into simultaneous bounds on all prefixes.
In the other direction, delaying the enumeration until the length
of the word gives a direct upper estimate.
-/

open Function
open scoped ENNReal

namespace KTail

noncomputable section

/-- Append a one followed by as many zeros as the stage number. -/
def pad (p : ℕ × Word) : Word :=
  p.2 ++ (true :: List.replicate p.1 false)

theorem pad_length (p : ℕ × Word) : p.1 ≤ (pad p).length := by
  simp only [pad, List.length_append, List.length_cons, List.length_replicate]
  omega

theorem pad_prefix (p : ℕ × Word) : List.IsPrefix p.2 (pad p) :=
  List.prefix_append _ _

theorem decode_padding {s t : ℕ} {u v : Word}
    (h : List.replicate s false ++ (true :: u) =
      List.replicate t false ++ (true :: v)) : s = t ∧ u = v := by
  induction s generalizing t with
  | zero =>
    cases t with
    | zero => simpa using h
    | succ t => simp [List.replicate_succ] at h
  | succ s ih =>
    cases t with
    | zero => simp [List.replicate_succ] at h
    | succ t =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hst, huv⟩ := ih h
      exact ⟨congrArg Nat.succ hst, huv⟩

theorem pad_injective : Injective pad := by
  rintro ⟨s, u⟩ ⟨t, v⟩ he
  have h := congrArg List.reverse he
  simp [pad] at h
  obtain ⟨hst, huv⟩ := decode_padding h
  exact Prod.ext hst (List.reverse_injective huv)

def longMass (K : Word → ℕ) (n : ℕ) (u : Word) : ℝ≥0∞ :=
  ∑' w : Word, if List.IsPrefix u w then weight K n w else 0

def lateMass (d : ℕ → Word → ℝ≥0∞) (n : ℕ) (u : Word) : ℝ≥0∞ :=
  ∑' s : ℕ, ∑' w : Word, if n ≤ s ∧ List.IsPrefix u w then d s w else 0

theorem longMass_empty (K : Word → ℕ) (n : ℕ) :
    longMass K n [] = tail K n := by simp [longMass, tail]

theorem longMass_formula (K : Word → ℕ) (n : ℕ) (u : Word) :
    longMass K n u =
      ∑' w : Word, if n ≤ w.length ∧ w.take u.length = u then decay (K w) else 0 := by
  apply tsum_congr
  intro w
  simp only [List.prefix_iff_eq_take]
  by_cases hu : w.take u.length = u
  · by_cases hn : n ≤ w.length <;> simp [weight, hu, hn]
  · have h : u ≠ w.take u.length := Ne.symm hu
    simp [h, hu]

variable {K : Word → ℕ} {d : ℕ → Word → ℝ≥0∞} {c : ℝ≥0∞}

/-- The coding constant is independent of the cutoff n and the prefix u.
No summability premise is needed for this extended-real inequality. -/
theorem coding_lower (F : ℕ × Word → Word) (hinj : Injective F)
    (hp : ∀ p, List.IsPrefix p.2 (F p)) (hl : ∀ p, p.1 ≤ (F p).length)
    (hcode : ∀ p, c * d p.1 p.2 ≤ decay (K (F p))) (n : ℕ) (u : Word) :
    c * lateMass d n u ≤ longMass K n u := by
  let f (p : ℕ × Word) := if n ≤ p.1 ∧ List.IsPrefix u p.2 then d p.1 p.2 else 0
  have hsum : (∑' p, f p) = lateMass d n u := ENNReal.tsum_prod'
  rw [← hsum, ← ENNReal.tsum_mul_left]
  unfold longMass
  refine ENNReal.summable.tsum_le_tsum_of_inj F hinj (fun _ _ => zero_le) ?_
    ENNReal.summable
  intro p
  unfold f
  by_cases ht : n ≤ p.1 ∧ List.IsPrefix u p.2
  · rw [ite_eq_left ht, ite_eq_left (ht.2.trans (hp p)),
      weight, ite_eq_left (ht.1.trans (hl p))]
    exact hcode p
  · simp [ht]

theorem padding_lower (hcode : ∀ p, c * d p.1 p.2 ≤ decay (K (pad p)))
    (n : ℕ) (u : Word) : c * lateMass d n u ≤ longMass K n u :=
  coding_lower pad pad_injective pad_prefix pad_length hcode n u

/-- When each word's full mass is released at or after its length,
all of its weight is still present at any earlier cutoff. -/
theorem delayed_upper
    (hdelay : ∀ s w, s < w.length → d s w = 0)
    (hfull : ∀ w, (∑' s, d s w) = decay (K w)) (n : ℕ) (u : Word) :
    longMass K n u ≤ lateMass d n u := by
  unfold lateMass
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro w
  by_cases hu : List.IsPrefix u w
  · rw [ite_eq_left hu]
    by_cases hn : n ≤ w.length
    · rw [weight, ite_eq_left hn, ← hfull]
      apply ENNReal.tsum_le_tsum
      intro s
      by_cases hs : n ≤ s
      · simp [hs, hu]
      · simp [hs, hdelay s w (by omega)]
    · simp [weight, hn]
  · simp [hu]

/-- A simultaneous sandwich with the same constants for every cutoff
and every cylinder, including the empty prefix. -/
theorem comparison
    (hdelay : ∀ s w, s < w.length → d s w = 0)
    (hfull : ∀ w, (∑' s, d s w) = decay (K w))
    (hcode : ∀ p, c * d p.1 p.2 ≤ decay (K (pad p))) (n : ℕ) (u : Word) :
    c * lateMass d n u ≤ longMass K n u ∧ longMass K n u ≤ lateMass d n u :=
  ⟨padding_lower hcode n u, delayed_upper hdelay hfull n u⟩

/-- Bounds for the relative cylinder masses. The right hand side uses
the coding factor on the denominator, avoiding a second division. -/
theorem relative_comparison
    (hdelay : ∀ s w, s < w.length → d s w = 0)
    (hfull : ∀ w, (∑' s, d s w) = decay (K w))
    (hcode : ∀ p, c * d p.1 p.2 ≤ decay (K (pad p))) (n : ℕ) (u : Word) :
    c * lateMass d n u / lateMass d n [] ≤ longMass K n u / tail K n ∧
      longMass K n u / tail K n ≤ lateMass d n u / (c * lateMass d n []) := by
  have hu := comparison hdelay hfull hcode n u
  have h0 := comparison hdelay hfull hcode n []
  rw [longMass_empty] at h0
  exact ⟨ENNReal.div_le_div hu.1 h0.2, ENNReal.div_le_div hu.2 h0.1⟩

end

end KTail

#print axioms KTail.pad_length
#print axioms KTail.pad_prefix
#print axioms KTail.decode_padding
#print axioms KTail.pad_injective
#print axioms KTail.longMass_empty
#print axioms KTail.longMass_formula
#print axioms KTail.coding_lower
#print axioms KTail.padding_lower
#print axioms KTail.delayed_upper
#print axioms KTail.comparison
#print axioms KTail.relative_comparison
