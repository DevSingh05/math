import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Occupied increments of one label -/

open Set
namespace MovingHit

def V (r : ℕ → ℚ) (active : ℕ → Prop) : Set ℝ :=
  ⋃ i, ⋃ (_ : active i), Ico (r i : ℝ) (r (i+1))

def gain (r : ℕ → ℚ) (active : ℕ → Prop) [DecidablePred active] (i : ℕ) : ℚ :=
  if active i then r (i+1) - r i else 0

end MovingHit
