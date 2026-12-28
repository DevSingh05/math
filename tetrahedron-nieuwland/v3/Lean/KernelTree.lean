import KernelFast
import FarOrder
namespace Tetra.Far.Fast
set_option maxHeartbeats 3000000

inductive Proof where
  | leaf (w : Witness)
  | fork (i j : J) (l r : Proof)

/-- Compact constructors for proposed integer witnesses.
The proof checks the integers directly. -/
def E (x y z : ℤ) : Proof := .leaf (.exclude (vec x y z))
def T (u v : ℤ) : Proof := .leaf (.thin u v)
def L (_apex : ℤ) : Proof := .leaf .localFit
def G (base price x y z a b c d e f g h i j k l : ℤ) : Proof :=
  let m := ![bary a b c, bary d e f, bary g h i, bary j k l]
  let u := if y == 0 && z == 0 then (0:ℤ) else 1
  let v := 1-u
  let X := -z*v
  let Y := z*u
  let Z := x*v-y*u
  .leaf (.gain base price m (vec X Y Z) (vec (y*Z-z*Y) (z*X-x*Z) (x*Y-y*X)))

def even (s : Cell) (i j : J) (k : K) :=
  decide (mid s i j k + mid s i j k = s i k+s j k)

def halved (s : Cell) (i j : J) :=
  even s i j 0 && even s i j 1 && even s i j 2 && even s i j 3 && even s i j 4

def validates (s : Cell) : Proof → Bool
  | .leaf w => quick s w
  | .fork i j l r =>
    decide (i ≠ j) && halved s i j &&
       validates (split s i j) l && validates (split s j i) r

theorem halves_ok {s : Cell} {i j : J} (h : halved s i j = true) : halves s i j := by
  simp only [halved,Bool.and_eq_true,even,decide_eq_true_eq] at h
  intro k
  fin_cases k <;> tauto

theorem sound (s : Cell) (p : Proof) (h : validates s p = true) : Valid s := by
  induction p generalizing s with
  | leaf w => exact .finish w (ok _ _ h)
  | fork i j l r left right =>
    simp only [validates,Bool.and_eq_true,decide_eq_true_eq] at h
    exact .bisect i j h.1.1.1 (halves_ok h.1.1.2) (left _ h.1.2) (right _ h.2)

#print axioms sound
end Tetra.Far.Fast

namespace Tetra.Far.Fast
theorem glue (s : Cell) (i j : J) (l : Valid (split s i j)) (r : Valid (split s j i))
    (ok : (decide (i ≠ j) && halved s i j) = true) : Valid s := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact Valid.bisect i j ok.1 (halves_ok ok.2) l r

theorem consRoot {s : Cell} {ss : List Cell} (a : Valid s)
    (b : ∀ x ∈ ss, Valid x) : ∀ x ∈ s::ss, Valid x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact a
  · exact b x h

theorem nilRoot : ∀ x ∈ ([] : List Cell), Valid x := by simp
end Tetra.Far.Fast
