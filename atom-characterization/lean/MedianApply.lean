import MedianCode
import Criterion

/-! # Atom from bounded search and interval coding on the paired table bits -/

open MeasureTheory PiNat Set Filter Topology Realization TableForecast TightTables
open TableBounds Realize
open scoped ENNReal
noncomputable section
namespace MedianCode

variable {μ fairCoin : Measure Tape} [IsProbabilityMeasure μ] [IsProbabilityMeasure fairCoin]

/-- The table law fixes the same stage presentation as the forecasts.
Machine coverage is required for finite certificate searches at any
fixed tolerance, since the interval code supplies that tolerance. -/
theorem atom (K : ℕ → ℕ) (h : Table)
    (x b : Tape) (F : ℕ → Machine)
    (k : Word → ℕ) (e : ℕ) (C : ℝ)
    (hword : ∀ n, (∑ w ∈ Narrow.words n, ((2 : ℝ)^k w)⁻¹) ≤ C * ((2 : ℝ)^K n)⁻¹)
    (htriv : ∀ n, k (stem x n) ≤ K n + e)
    (hs : ∀ c, Criterion.search k K row c e b F)
    (a : ℕ → Tape) (ha : Tendsto a atTop (𝓝 b))
    (u v : ℕ → ℕ) (β : ℝ) (hb : β ≤ 1)
    (r : ℕ → ℝ) (h0 : r 0 = 0) (hmon : Monotone r) (hbelow : ∀ n, r n < β)
    (ht : Tendsto r atTop (𝓝 β)) (hlaw : ErrorRatio μ β r (labels h))
    (hdy : ∀ j, increment r j = (u j : ℝ) * (1/2:ℝ)^(v j))
    (hirr : ∀ t : ℚ, (t : ℝ) ≠ β)
    (htrue : ∀ n, ∀ᶠ s in atTop, seen (h s n) (K n) = true)
    (hk : ∀ s, (∑' n, weight (h s n)) ≤ 1)
    (hrandom : (∀ j, IsOpen (bad (stages u v) h j) ∧
      volume (bad (stages u v) h j) ≤ dyad j) → β ∉ ⋂ j, bad (stages u v) h j)
    (hcode : Codes K (stages u v) h β)
    (hf : CylinderSplit.Fair fairCoin)
    (hx : ∀ i, x ∉ ⋂ t, test fairCoin (data (F i) a (labels h) u v) t)
    (σ : ℕ → ℕ → Measure Tape) [∀ i t, IsFiniteMeasure (σ i t)] (ρ : Measure Tape)
    (hr : ∀ i t l, Tendsto (ratio fairCoin (data (F i) a (labels h) u v) β t (cylinder x l))
      atTop (𝓝 ((σ i t).real (cylinder x l))))
    (habs : ∀ i t, σ i t ≪ ρ) :
    (∃ i j, 0 < σ i j {x}) ∧ 0 < ρ {x} := by
  obtain ⟨hm,hv,c,hmed⟩ := inputs h0 hmon hbelow ht hb hdy hirr hlaw row_clopen
    (row_labels h) htrue hk hrandom hcode
  exact Criterion.atom_of_trivial K row hm hv c hmed x b F k e C hword htriv (hs c)
    a (labels h) ha u v β hb r h0 hmon hbelow ht hlaw hdy hf hx σ ρ hr habs

end MedianCode
end
#print axioms MedianCode.atom
