import Mathlib.Tactic

/-! Exact finite steps in passing to allowed pairs.
The extrema identities are inputs from the range argument. -/
namespace SpacerWords
open Finset

theorem sums_agree {left right x y : ℤ} (h : left = x+right)
    (g : left = y+right) : x = y := by omega

theorem same_residue (r A d : ℤ) : (r-(A+d)) % d = (r-A)%d := by
  rw [← sub_sub, Int.sub_emod_right]

theorem odd_extra {a b x y : ℤ} (h : a = x+b) (g : a = y+b)
    (ne : y = x+1 ∨ y = x-1) : False := by omega

theorem count_one (A r d : ℕ) (hd : 0 < d) :
    (A+d+d-1-r)/d = (A+d-1-r)/d + 1 ∨ A+d-1 < r := by
  by_cases h : A+d-1 < r
  · exact Or.inr h
  · left
    have id : A+d+d-1-r = A+d-1-r+d := by omega
    rw [id, Nat.add_div_right _ hd]

theorem parity_mismatch {a b x y : ℤ} {p : ℕ}
    (h : a = x+b) (g : a = y+b)
    (hx : (x-p)%2 = 0) (hy : (y-(p+1))%2 = 0) : False := by omega

theorem one_per_residue {a d i j : ℕ} (hi : i < d) (hj : j < d)
    (h : (a+i)%d = (a+j)%d) : i = j := by
  have t : (a : ZMod d) + i = (a : ZMod d) + j := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have q : (i:ZMod d) = (j:ZMod d) := add_left_cancel t
  have v := (ZMod.natCast_eq_natCast_iff _ _ _).mp q
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using v

theorem join (u p v g q : List ℤ) :
    (u ++ g ++ p) ++ (v ++ q) = u ++ g ++ (p ++ v) ++ q := by simp

theorem shift_gap (P Q R U V W : List ℤ) (h : W = Q ++ R ++ P) :
    (U ++ V) ++ W = (U ++ V ++ Q) ++ R ++ P := by simp [h]

theorem rank_bound {s pairs verts : ℕ} (h : s ≤ 2)
    (h1 : pairs ≤ s*s) (h2 : s ≤ verts) :
    pairs+1 ≤ verts+3 := by
  interval_cases s <;> simp_all <;> omega

#print axioms sums_agree
#print axioms same_residue
#print axioms odd_extra
#print axioms count_one
#print axioms parity_mismatch
#print axioms one_per_residue
#print axioms join
#print axioms shift_gap
#print axioms rank_bound
end SpacerWords
