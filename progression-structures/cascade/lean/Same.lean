import Mathlib.Tactic

/-! Extending an earlier score to the new common length.
The two tile signs can be chosen independently. -/
namespace SameLength
open Finset

def score (x : ℕ → ℤ) (start len : ℕ) := ∑ j ∈ range len, x (start+j)

theorem translate (x : ℕ → ℤ) (s a b : ℕ) :
    score x s (a+b) = score x s a + score x (s+a) b := by
  simp only [score,sum_range_add,add_assoc]

theorem find_prefix (x : ℕ → ℤ) (s a len : ℕ) {F : ℤ}
    (high : 4*F ≤ score x (s+a) len) :
    ∃ b ≤ a+len, 2*F ≤ |score x s b| := by
  have eq := translate x s a len
  by_cases h : 2*F ≤ |score x s a|
  · exact ⟨a,by omega,h⟩
  refine ⟨a+len, le_rfl, ?_⟩
  have neg := neg_le_abs (score x s a)
  have pos := le_abs_self (score x s (a+len))
  omega

theorem shift (x : ℕ → ℤ) (s l b : ℕ) :
    score x (s+b) l = score x s l - score x s b + score x (s+l) b := by
  have e := translate x s b l
  rw [Nat.add_comm b l,translate x s l b] at e
  omega

theorem restore (x : ℕ → ℤ) (s l b : ℕ) {F : ℤ}
    (old : 2*F ≤ |score x s b|) (zero : score x s l = 0)
    (opp : ∀ i < b, x (s+l+i) = - x (s+i)) :
    4*F ≤ |score x (s+b) l| := by
  have late : score x (s+l) b = -score x s b := by
    unfold score
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun i hi => opp i (mem_range.mp hi)
  rw [shift,zero,late,show (0:ℤ) - score x s b + -score x s b =
    (-2)*score x s b by ring, abs_mul]
  norm_num
  omega

theorem common (x : ℕ → ℤ) (s a len l : ℕ) {F : ℤ}
    (old : 4*F ≤ score x (s+a) len)
    (zero : score x s l = 0)
    (opp : ∀ i < a+len, x (s+l+i) = - x (s+i)) :
    ∃ b ≤ a+len, 4*F ≤ |score x (s+b) l| := by
  obtain ⟨b,hb,h⟩ := find_prefix x s a len old
  exact ⟨b,hb, restore x s l b h zero fun i hi => opp i (hi.trans_le hb)⟩

#print axioms translate
#print axioms find_prefix
#print axioms shift
#print axioms restore
#print axioms common
end SameLength
