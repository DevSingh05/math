import Std
noncomputable section
/-!
Finite algebra in the block argument. Scores are real in the analytic
argument; this checks the integer-scaled version for arbitrary finite
lists of row contributions. No Fourier estimate is assumed implicitly.
-/
namespace Steps.Refine

def linear : List Nat → Nat
  | [] => 0
  | x::xs => x + linear xs

def energy : List Nat → Nat
  | [] => 0
  | x::xs => x*x + energy xs

theorem twice_product (x y : Nat) : x*y + y*x ≤ x*x + y*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.mul_add, Nat.add_mul]
    omega

theorem row (a : Nat) (xs : List Nat) :
    a * linear xs + linear xs * a ≤ xs.length * (a*a) + energy xs := by
  induction xs with
  | nil => simp [linear,energy]
  | cons b bs ih =>
    have h := twice_product a b
    simp only [linear, energy, List.length_cons, Nat.succ_mul, Nat.mul_add, Nat.add_mul]
    omega

theorem cauchy (xs : List Nat) :
    linear xs * linear xs ≤ xs.length * energy xs := by
  induction xs with
  | nil => simp [linear,energy]
  | cons a as ih =>
    have h := row a as
    simp only [linear, energy, List.length_cons, Nat.succ_mul, Nat.mul_add, Nat.add_mul]
    omega

theorem absorb {t A B u : Nat} (h : t ≤ A + u) (hu : u*u ≤ t*B) :
    t ≤ 2*A + 4*B := by
  by_cases hsmall : t ≤ 2*A
  · omega
  by_cases ht : t ≤ 4*B
  · omega
  have hpos : 0 < t := by omega
  have hle : t ≤ 2*u := by omega
  have h1 := Nat.mul_le_mul hle hle
  rw [Nat.mul_mul_mul_comm 2 u 2 u] at h1
  have h2 := Nat.mul_le_mul_left 4 hu
  rw [← Nat.mul_assoc 4 t B, Nat.mul_comm 4 t, Nat.mul_assoc] at h2
  have h3 := Nat.mul_lt_mul_of_pos_left (show 4*B < t by omega) hpos
  omega

theorem diameter (xs : List Nat) (A B : Nat)
    (h : xs.length ≤ A + linear xs) (hV : energy xs ≤ B) :
    xs.length ≤ 2*A + 4*B :=
  absorb h (Nat.le_trans (cauchy xs) (Nat.mul_le_mul_left xs.length hV))

-- Scale logarithmic exponents by four. The integer r is the
-- exponent of the sampling cost, beta the current diameter exponent.
theorem balance (beta : Nat) (h : 4 ≤ beta) :
    let alpha := beta - 3
    let r := 2
    4 + alpha = beta + 1 ∧ 2*beta - alpha - r = beta + 1 := by
  dsimp
  omega

#print axioms cauchy
#print axioms absorb
#print axioms diameter
#print axioms balance
end Steps.Refine
end
