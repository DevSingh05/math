import Std
noncomputable section
/-!
Biased §4, after the pigeonhole step. A j is the mass of indices
2^(j-1)<h<=2^j, with A 0 the contribution at h=1. The weights of
the dyadic comparison are cleared by multiplication by 4^n.
-/
namespace Steps.Dyadic

def prefixMass (A : Nat → Nat) : Nat → Nat
  | 0 => A 0
  | n+1 => prefixMass A n + A (n+1)

def weighted (A : Nat → Nat) : Nat → Nat
  | 0 => A 0
  | n+1 => 4 * weighted A n + A (n+1)

theorem lower (A : Nat → Nat) (n : Nat)
    (h : ∀ j, j ≤ n → 4^j ≤ prefixMass A j) :
    3*(n+1)*4^n + prefixMass A n ≤ 4 * weighted A n := by
  induction n with
  | zero =>
    have hh := h 0 (by omega)
    simp [prefixMass] at hh
    simp [prefixMass,weighted]
    <;> omega
  | succ n ih =>
    have hi := ih (fun j hj => h j (by omega))
    have hn := h (n+1) (by omega)
    have eq : 3*(n+1+1)*4^(n+1) =
        4*(3*(n+1)*4^n) + 3*4^(n+1) := by
      rw [Nat.mul_add 3 (n+1) 1, Nat.mul_one, Nat.add_mul]
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 4]
    rw [eq,weighted]
    rw [prefixMass] at hn ⊢
    omega

theorem growth (A : Nat → Nat) (n B : Nat)
    (h : ∀ j, j ≤ n → 4^j ≤ prefixMass A j)
    (hB : weighted A n ≤ B*4^n) :
    3*(n+1)+1 ≤ 4*B := by
  have hu := lower A n h
  have hn := h n (by omega)
  have cmp : (3*(n+1)+1)*4^n ≤ (4*B)*4^n := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 4 B]
    omega
  by_cases hb : 3*(n+1)+1 ≤ 4*B
  · exact hb
  · have hf := Nat.mul_lt_mul_of_pos_right (show 4*B < 3*(n+1)+1 by omega)
        (Nat.pow_pos (show 0 < 4 by omega) (n := n))
    omega

#print axioms lower
#print axioms growth
end Steps.Dyadic
end
