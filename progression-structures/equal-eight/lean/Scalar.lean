import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-! Finite steps in the proof for aligned disagreements. -/
namespace Scalar

/-- A column of two images agreeing after the identification of B and C. -/
inductive Pair
  | AA | BB | CC | BC | CB

section Masks
variable {R : Type} [CommRing R]

/-- The common phase multiplying the tail after a pair of letters. -/
def phase (x y : R) : Pair → R
  | .AA => x
  | _ => y

def first (a b c : R) : Pair → R
  | .AA => a
  | .BB | .BC => b
  | .CC | .CB => c

def second (a b c : R) : Pair → R
  | .AA => a
  | .BB | .CB => b
  | .CC | .BC => c

def delta : Pair → R
  | .BC => 1
  | .CB => -1
  | _ => 0

/-- Concatenation with letter values f and multiplicative phases x and y. -/
def evaluate (x y : R) (f : Pair → R) : List Pair → R
  | [] => 0
  | p :: tail => f p + phase x y p * evaluate x y f tail

theorem mask (x y a b c : R) (word : List Pair) :
    evaluate x y (first a b c) word - evaluate x y (second a b c) word =
        evaluate x y delta word * (b-c) := by
  induction word with
  | nil => simp [evaluate]
  | cons p tail ih =>
    have localStep : first a b c p - second a b c p = delta p * (b-c) := by
      cases p <;> simp [first, second, delta]
    simp only [evaluate]
    calc
      _ = first a b c p - second a b c p + phase x y p *
          (evaluate x y (first a b c) tail - evaluate x y (second a b c) tail) := by ring
      _ = _ := by rw [ih, localStep]; ring

end Masks

/-- Two distinct positive odd numerators cannot address the same point
of the small-displacement list. -/
theorem odd_unique {h g j k : ℕ} (hh : h % 2 = 1) (hg : g % 2 = 1)
    (eq : h * 2^k = g * 2^j) : h = g ∧ j = k := by
  have aux (a b m l : ℕ) (ha : a % 2 = 1)
      (lt : m < l) (e : a * 2^m = b * 2^l) : False := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ l from lt)
    have rearrange : 2^l = 2 * 2^r * 2^m := by rw [hr,pow_add,pow_succ]; ring
    rw [rearrange, ← mul_assoc] at e
    have ee := Nat.eq_of_mul_eq_mul_right (by exact Nat.pow_pos (by decide : 0 < 2)) e
    have even : 2 ∣ a := by rw [ee]; exact dvd_mul_of_dvd_right (dvd_mul_right 2 _) _
    have := Nat.mod_eq_zero_of_dvd even
    omega
  rcases lt_trichotomy k j with lt|same|gt
  · exact (aux _ _ _ _ hh lt eq).elim
  · subst k
    exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) eq,rfl⟩
  · exact (aux _ _ _ _ hg gt eq.symm).elim

/-- At a fixed k, write r for the rate times k. The denominator exponent
of the perturbation is n-r. -/
theorem trial_unique {h g n m r : ℕ} (hh : h % 2 = 1) (hg : g % 2 = 1)
    (hn : r < n) (hm : r < m)
    (e : h * 2^(m-r) = g * 2^(n-r)) : (n,h) = (m,g) := by
  obtain ⟨a,b⟩ := odd_unique hh hg e
  have : n = m := by omega
  exact Prod.ext this a

/-- The two field towers cannot give the same degree for a curve that
projects nontrivially onto both factors. -/
theorem towers {a b m d u v : ℕ} (hab : b < a) (hm : 0 < m)
    (hu : 0 < u) (hv : 0 < v) (firstEq : d*u = 2^(a*m)*u)
    (secondEq : d*v = 2^(b*m)*v) : False := by
  have e1 := Nat.eq_of_mul_eq_mul_right hu firstEq
  have e2 := Nat.eq_of_mul_eq_mul_right hv secondEq
  have lt : (2:ℕ)^(b*m) < 2^(a*m) :=
    Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right hab hm)
  omega

#print axioms mask
#print axioms odd_unique
#print axioms trial_unique
#print axioms towers
end Scalar
