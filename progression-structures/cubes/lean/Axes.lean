import Mathlib.Tactic

/-! Binary parity differences, finite carry cancellation, and the
interval estimates for the local version of digit uniformity. -/
namespace DigitAxes
open Finset

section Parity
variable {I : Type*} [DecidableEq I] (f : Finset I → ZMod 2)

/-- The parity of the labels in the coordinate cube obtained by
varying the digits in P and fixing all other digits. -/
def cube (P b : Finset I) : ZMod 2 :=
  ∑ U ∈ P.powerset, f ((b \ P) ∪ U)

theorem insert_cube (P b : Finset I) (i : I) (hi : i ∉ P) :
    cube f (insert i P) b = cube f P (insert i b) + cube f P (b.erase i) := by
  have h1 (U : Finset I) :
      (b \ insert i P) ∪ insert i U = (insert i b \ P) ∪ U := by
    ext x
    by_cases hx : x = i
    · subst x
      simp [hi]
    · simp [hx]
  have h2 : b \ insert i P = b.erase i \ P := by
    ext x
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  unfold cube
  rw [sum_powerset_insert hi,add_comm]
  simp only [h1]
  rw [h2]

theorem one_face (P b : Finset I) (i : I) (hi : i ∉ P)
    (h : cube f (insert i P) b ≠ 0) :
    cube f P (insert i b) ≠ 0 ∨ cube f P (b.erase i) ≠ 0 := by
  rw [insert_cube f P b i hi] at h
  by_contra! hn
  simp [hn.1,hn.2] at h

theorem face (P T b : Finset I) (h : cube f (P ∪ T) b ≠ 0) :
    ∃ c, cube f P c ≠ 0 := by
  induction T using Finset.induction_on generalizing b with
  | empty => exact ⟨b, by simpa using h⟩
  | @insert i T hi ih =>
    by_cases h' : i ∈ P
    · have hh : P ∪ insert i T = P ∪ T := by
        ext x
        by_cases hx : x = i
        · simp [hx,h']
        · simp [hx]
      rw [hh] at h
      exact ih b h
    · rw [union_insert] at h
      have hx : i ∉ P ∪ T := by simp [hi,h']
      rcases one_face f (P ∪ T) b i hx h with hl|hr
      · exact ih _ hl
      · exact ih _ hr

/-- A table not using a digit cannot contribute to a mixed parity
difference in that digit. -/
theorem missing (P b : Finset I) (i : I) (hi : i ∉ P)
    (h : ∀ c, f (insert i c) = f c) : cube f (insert i P) b = 0 := by
  rw [insert_cube f P b i hi]
  have e : cube f P (insert i b) = cube f P (b.erase i) := by
    apply sum_congr rfl
    intro U _
    have eh : (insert i b \ P) ∪ U = insert i ((b.erase i \ P) ∪ U) := by
      ext x
      by_cases hx : x = i
      · subst x
        simp [hi]
      · simp [hx]
    rw [eh,h]
  rw [e]
  exact (by decide : ∀ a : ZMod 2, a+a=0) _

end Parity

/-- The update at any fixed set of positions involves only strict supersets. -/
theorem later {I : Type*} [DecidableEq I] {P J Q : Finset I}
    (h : Q ∈ (J \ P).powerset.erase ∅) : P ⊂ P ∪ Q := by
  obtain ⟨hne,hs⟩ := mem_erase.mp h
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
  exact ⟨subset_union_left,fun hh =>
    (mem_sdiff.mp ((mem_powerset.mp hs) hi)).2 (hh (mem_union_right _ hi))⟩

/-- An interval meeting a longer interval lies in its threefold enlargement. -/
theorem triple (a b n m i j : ℤ) (hm : m ≤ n)
    (h1 : a ≤ j ∧ j < a+n) (h2 : b ≤ j ∧ j < b+m)
    (hi : b ≤ i ∧ i < b+m) : a-n ≤ i ∧ i < a+2*n := by omega

theorem coverage {I : Type*} [DecidableEq I]
    (A : Finset I) (len : I → ℕ) (big : I → Finset ℕ) (sites : Finset ℕ)
    (h : sites ⊆ A.biUnion big) (b : ∀ i ∈ A, (big i).card ≤ 3*len i) :
    sites.card ≤ 3*∑ i ∈ A, len i := by
  rw [mul_sum]
  exact (card_le_card h).trans (card_biUnion_le.trans (sum_le_sum b))

theorem gain {I : Type*} (A : Finset I) (len score : I → ℝ)
    (weight ε : ℝ) (he : 0 ≤ ε) (hw : weight ≤ 3*∑ i ∈ A, len i)
    (h : ∀ i ∈ A, ε*len i ≤ score i) :
    ε*weight ≤ 3*∑ i ∈ A, score i := by
  have h1 := sum_le_sum h
  rw [← mul_sum] at h1
  linarith [mul_le_mul_of_nonneg_left hw he]

end DigitAxes
#print axioms DigitAxes.insert_cube
#print axioms DigitAxes.one_face
#print axioms DigitAxes.face
#print axioms DigitAxes.missing
#print axioms DigitAxes.later
#print axioms DigitAxes.triple
#print axioms DigitAxes.coverage
#print axioms DigitAxes.gain
