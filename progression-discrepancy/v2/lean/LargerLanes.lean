import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.ModEq

/-!
A residue error is multiplied by the lane count q.
The full packet at one level and its later correction exactly cancel.
-/
namespace LargerLanes

def lane (q r i : ℕ) (a : ℤ) : ℤ := if i % q = r then a else 0

theorem cancel {q Q r i j : ℕ} (hd : q ∣ Q) (he : i ≡ j [MOD Q]) (a : ℤ) :
    lane q r i a + lane q r j (-a) = 0 := by
  have h : i % q = j % q := he.of_dvd hd
  simp only [lane, h]
  split <;> omega

theorem correctedPair {q Q P r i j i' j' : ℕ}
    (hd : q ∣ Q) (hd' : q ∣ P)
    (he : i ≡ j [MOD Q]) (hi : i ≡ i' [MOD P]) (hj : j ≡ j' [MOD P]) (a : ℤ) :
    lane q r i' (-a) + lane q r j' a = 0 ∧
    lane q r i a + lane q r j (-a) + lane q r i' (-a) + lane q r j' a = 0 := by
  have h₁ := cancel (r:=r) hd he a
  have h₂ := cancel (r:=r) hd' hi a
  have h₃ := cancel (r:=r) hd' hj (-a)
  rw [neg_neg] at h₃
  omega

theorem correctedTotal {q P r i j i' j' : ℕ}
    (hd' : q ∣ P) (hi : i ≡ i' [MOD P]) (hj : j ≡ j' [MOD P]) (a : ℤ) :
    lane q r i a + lane q r j (-a) + lane q r i' (-a) + lane q r j' a = 0 := by
  have h₂ := cancel (r:=r) hd' hi a
  have h₃ := cancel (r:=r) hd' hj (-a)
  rw [neg_neg] at h₃
  omega

/-- Correcting the changed signs in a constant run. -/
theorem oneRun {q r m n z h A : ℤ} (hq : 1 ≤ q)
    (count : |q*r-m| ≤ q) (hw : |n| ≤ A) (hh : |h| ≤ 2)
    (hs : z = 1 ∨ z = -1) :
    |q*(z*r-n) - (z*m-h)| ≤ (A+3)*q := by
  rw [abs_le] at count hw hh ⊢
  have hw' := mul_le_mul_of_nonneg_left hw.1 (show 0 ≤ q by omega)
  have hw'' := mul_le_mul_of_nonneg_left hw.2 (show 0 ≤ q by omega)
  rcases hs with rfl | rfl <;> constructor <;> nlinarith

/-- Adding one further run, including a negative copy. -/
theorem addRun {q u v t w X Y : ℤ}
    (ha : |q*u-v| ≤ X) (hb : |q*t-w| ≤ Y) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    |q*(u+s*t)-(v+s*w)| ≤ X+Y := by
  rw [abs_le] at ha hb ⊢
  rcases hs with rfl | rfl <;> constructor <;> nlinarith

/-- Complete initial and terminal pieces can have unrelated lane errors. -/
theorem fromCuts {q R K U V u v A : ℤ}
    (hu : -K ≤ U ∧ U ≤ R+K) (hv : -K ≤ V ∧ V ≤ R+K)
    (ha : |q*u-U| ≤ A) (hb : |q*v-V| ≤ A) :
    q*|v-u| ≤ R+2*K+2*A := by
  rw [abs_le] at ha hb
  by_cases h : 0 ≤ v-u
  · rw [abs_of_nonneg h]; nlinarith [hu.1,hv.2]
  · rw [abs_of_neg (by omega : v-u < 0)]; nlinarith [hu.2,hv.1]

/-- Inverting the recorded changes on a pair of equal even runs. -/
theorem payRange {m r p t : ℤ}
    (hr : 0 ≤ r ∧ r ≤ m) (hp : 0 ≤ p ∧ p ≤ m)
    (ht : t = r ∨ t = m-p) : 0 ≤ t ∧ t ≤ m := by omega

/-- Old packets above their recorded threshold cost one extra unit of the
    chosen error scale at each cut. -/
theorem oldPackets {q c f w t : ℤ} (hq : 1 ≤ q)
    (hc : 0 ≤ c) (hw : |w| ≤ c) (ht : |t| ≤ c) (hf : c ≤ f) :
    |q*w-t| ≤ 2*q*f := by
  rw [abs_le] at hw ht ⊢
  have hw' := mul_le_mul_of_nonneg_left hw.1 (show 0 ≤ q by omega)
  have hw'' := mul_le_mul_of_nonneg_left hw.2 (show 0 ≤ q by omega)
  have hf' := mul_le_mul_of_nonneg_left hf (show 0 ≤ q by omega)
  constructor <;> nlinarith

end LargerLanes
