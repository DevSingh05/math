import Mathlib.Tactic

/-! Additive phases with values in an arbitrary commutative group.
This includes phases of order four on the binary cube. -/
namespace DigitTables
open Finset

variable {V T : Type*} [AddCommGroup V] [AddCommGroup T]
def second (P : V → T) (x a b : V) : T := P (x+a+b) - P (x+a) - P (x+b) + P x

theorem constant_difference (P : V → T)
    (h : ∀ x a b c, second P (x+c) a b - second P x a b = 0)
    (x a b : V) : second P x a b = second P 0 a b := by
  simpa using sub_eq_zero.mp (h 0 a b x)

theorem increment (P : V → T)
    (h : ∀ x a b, second P x a b = second P 0 a b)
    (x : V) (f : ℕ → V) (n : ℕ) :
    P ((∑ i ∈ range n, f i)+x) - P (∑ i ∈ range n, f i) =
      P x - P 0 + ∑ i ∈ range n, second P 0 (f i) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have he := h (∑ i ∈ range n, f i) (f n) x
    rw [← he]
    unfold second at *
    rw [← add_assoc, ← ih]
    abel

theorem quadratic_table (P : V → T)
    (h : ∀ x a b c, second P (x+c) a b - second P x a b = 0)
    (f : ℕ → V) (n : ℕ) :
    P (∑ i ∈ range n, f i) = P 0 +
       (∑ i ∈ range n, (P (f i) - P 0)) +
       ∑ j ∈ range n, ∑ i ∈ range j, second P 0 (f i) (f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    have he := increment P (constant_difference P h) (f n) f n
    rw [sub_eq_iff_eq_add.mp he, ih]
    abel

/-- Changing the lower digit first, including simultaneous carries. -/
theorem split_pair {B : Type*} (p : B → B → T) (a b c d : B) :
    p c d - p a b = (p c b - p a b) + (p c d - p c b) := by abel

theorem update {I B : Type*} (S : Finset I)
    (p : I → I → B → B → T) (old new : I → B) :
    (∑ i ∈ S, ∑ j ∈ S, p i j (new i) (new j)) -
    (∑ i ∈ S, ∑ j ∈ S, p i j (old i) (old j)) =
    (∑ i ∈ S, ((∑ j ∈ S, p i j (new i) (old j)) -
                (∑ j ∈ S, p i j (old i) (old j)))) +
    (∑ j ∈ S, ∑ i ∈ S, (p i j (new i) (new j) - p i j (new i) (old j))) := by
  rw [sum_comm (f := fun j i => p i j (new i) (new j) - p i j (new i) (old j))]
  simp only [sum_sub_distrib]
  abel

theorem shear (χ : V →+ T) :
    Function.Bijective (fun z : V × T => (z.1,z.2+χ z.1)) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,he⟩ := h
    rw [add_right_cancel he]
  · rintro ⟨a,b⟩
    exact ⟨(a,b-χ a), by simp⟩
end DigitTables
#print axioms DigitTables.constant_difference
#print axioms DigitTables.increment
#print axioms DigitTables.quadratic_table
#print axioms DigitTables.split_pair
#print axioms DigitTables.update
#print axioms DigitTables.shear
