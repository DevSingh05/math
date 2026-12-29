import Mathlib.Tactic

/-! Finite calculations for the obstruction from the two cyclic factors. -/
namespace Collision
open Finset

/-- The return of the exponent does not require the base to be odd. -/
theorem exponent {m Q : ℕ} (h : m.Coprime Q) (a d : ℕ) :
    m^(a + Nat.totient Q * d) ≡ m^a [MOD Q] := by
  have h₁ := (((Nat.ModEq.pow_totient h).pow d).mul_left (m^a))
  simpa only [one_pow, mul_one, ← pow_mul, ← pow_add] using h₁

/-- The multiplier p need not be invertible in the phase ring. -/
theorem component {R : Type*} [CommRing R] (c u v p : R)
    (hp : p = c*u) (hu : u*v = 1) : p*v = c := by
  rw [hp, mul_assoc, hu, mul_one]

theorem wrap {R : Type*} [CommRing R] (c v p t : R)
    (hp : p*v = c) : p*(t+v) = (c-1+p*t)+1 := by
  rw [mul_add,hp]
  ring

/-- Equal heights before and after a single possible mismatch. -/
theorem mismatch {a b c d x y : ℤ} (hab : a = b) (hcd : c = d)
    (h₁ : c = a+2*x) (h₂ : d = b+2*y) : x = y := by omega

/-- Count any list encoded by a bounded cofactor and bounded exponents. -/
theorem count {X B K r : ℕ} (S : Finset (Fin X))
    (enc : Fin X → Fin B × (Fin r → Fin K))
    (hinj : Set.InjOn enc S) :
    S.card ≤ B*K^r := by
  rw [← card_image_of_injOn hinj]
  exact (card_le_univ _).trans (by simp)

/-- In the two-tile example, each cycle has length one or two in tile units. -/
theorem no_odd_part {Q m j : ℕ} (hm : 2 ∣ m) (hq : Q.Coprime m)
    (hd : Q ∣ m^j ∨ Q ∣ 2*m^j) : Q = 1 := by
  have h : Q ∣ m^(j+1) := by
    rw [pow_succ, mul_comm]
    rcases hd with h|h
    · exact dvd_mul_of_dvd_right h m
    · exact h.trans (mul_dvd_mul_right hm _)
  exact (hq.pow_right (j+1)).eq_one_of_dvd h

/-- The carry test at a purported period q. -/
theorem trailing {q m k a : ℕ} (ha : a < k)
    (hx : m^a ∣ q) (hy : ¬m^(a+1) ∣ q) :
    m^a ∣ m^k+q ∧ ¬m^(a+1) ∣ m^k+q := by
  exact ⟨dvd_add (pow_dvd_pow m ha.le) hx, fun h =>
    hy ((Nat.dvd_add_right (pow_dvd_pow m (show a + 1 ≤ k from ha))).mp h)⟩

end Collision
#print axioms Collision.exponent
#print axioms Collision.component
#print axioms Collision.wrap
#print axioms Collision.mismatch
#print axioms Collision.count
#print axioms Collision.no_odd_part
#print axioms Collision.trailing
