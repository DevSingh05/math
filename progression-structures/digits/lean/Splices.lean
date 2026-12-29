import Mathlib.Tactic

/-! Finite arithmetic of sign splices. The hypotheses on the two
heights are furnished by the continuous transfer functions. -/
namespace SignSplice

def Step (d : ℤ) (x h : ℤ → ℤ) : Prop := ∀ a, h (a+d) = h a + x a
def Signs (x : ℤ → ℤ) : Prop := ∀ a, x a = 1 ∨ x a = -1

/-- An anti-period for the parity of the centered transfer. -/
theorem flip {d : ℤ} {x h : ℤ → ℤ} (sx : Signs x) (hx : Step d x h) (a : ℤ) :
    h (a+d) % 2 = 1 - h a % 2 := by
  have := hx a
  rcases sx a with hs|hs <;> omega

/-- Agreement on the left moves the equality of the two heights
right up to the last incoming edge. -/
theorem from_left {d b : ℤ} {x y h g : ℤ → ℤ}
    (hx : Step d x h) (hy : Step d y g) (hd : 0 < d)
    (same : ∀ i, i < b → x i = y i) (a : ℤ) (ha : a < b+d) (k : ℕ)
    (far : h (a-(k:ℤ)*d) = g (a-(k:ℤ)*d)) : h a = g a := by
  induction k generalizing a with
  | zero => simpa using far
  | succ k ih =>
    have hh : h (a-d) = g (a-d) := by
      apply ih (a-d) (by omega)
      rwa [show a-d-(k:ℤ)*d = a-((k+1:ℕ):ℤ)*d by push_cast; ring]
    have h₁ := hx (a-d)
    have h₂ := hy (a-d)
    have hs := same (a-d) (by omega)
    rw [sub_add_cancel] at h₁ h₂
    omega

/-- The negated right side gives opposite heights. -/
theorem from_right {d e : ℤ} {x y h g : ℤ → ℤ}
    (hx : Step d x h) (hy : Step d y g) (hd : 0 < d)
    (opp : ∀ i, e ≤ i → x i = -y i) (a : ℤ) (ha : e ≤ a) (k : ℕ)
    (far : h (a+(k:ℤ)*d) = -g (a+(k:ℤ)*d)) : h a = -g a := by
  induction k generalizing a with
  | zero => simpa using far
  | succ k ih =>
    have hh : h (a+d) = -g (a+d) := by
      apply ih (a+d) (by omega)
      rwa [show a+d+(k:ℤ)*d = a+((k+1:ℕ):ℤ)*d by push_cast; ring]
    have h₁ := hx a
    have h₂ := hy a
    have hs := opp a ha
    omega

/-- The parity at a position recovers the product of the two signs. -/
theorem read_pair {d a : ℤ} {x y h g : ℤ → ℤ}
    (sx : Signs x) (sy : Signs y) (hx : Step d x h) (hy : Step d y g)
    (hl : h a = g a) (hr : h (a+d) = -g (a+d)) :
    x a * y a = 2 * (h a % 2) - 1 := by
  have h₁ := hx a
  have h₂ := hy a
  rcases sx a with ex|ex <;> rcases sy a with ey|ey <;>
    rw [ex,ey] <;> omega

/-- Moving a long interval of zero parities by at most a half-turn
forces the displacement to be no longer than the missing part. -/
theorem small_shift {d L s : ℤ} {h g : ℤ → ℤ}
    (hs : s ≤ d) (hz : ∀ i, L ≤ i → i < d → h i % 2 = 0)
    (gz : ∀ i, L ≤ i → i < d → g i % 2 = 0)
    (ht : ∀ i, g i % 2 = h (i+s) % 2)
    (hf : ∀ i, h (i+d) % 2 = 1 - h i % 2) : s ≤ L := by
  by_contra! hlarge
  have hv := gz (d-1) (by omega) (by omega)
  rw [ht, show d-1+s = (s-1)+d by omega, hf, hz (s-1) (by omega) (by omega)] at hv
  omega

/-- An isolated finite difference cannot occur. -/
theorem same_pair {d a : ℤ} {x y h g : ℤ → ℤ}
    (hx : Step d x h) (hy : Step d y g)
    (hl : h a = g a) (hr : h (a+d) = g (a+d)) : x a = y a := by
  have h₁ := hx a
  have h₂ := hy a
  omega

end SignSplice
#print axioms SignSplice.flip
#print axioms SignSplice.from_left
#print axioms SignSplice.from_right
#print axioms SignSplice.read_pair
#print axioms SignSplice.small_shift
#print axioms SignSplice.same_pair
