import Scan
import ForecastList

/-!
# Certifying each bit from lists of almost certain predictions

The randomness premise is avoidance of the specified open sequence
if its sum of lengths is finite. The estimates here prove those bounds.
Recover.decodes gives a single set of three finite parameters and a
positive certificate predicate for the two possible answers at each bit.
-/

open MeasureTheory Set Filter Topology PiNat TableForecast
open scoped ENNReal
noncomputable section
namespace Pure

abbrev Lists := ℕ → ℕ → Finset Word
abbrev Clocks := ℕ → ℕ → ℚ

def failure (r : Clocks) (L : Lists) (ε : ℕ → ℚ) (k n : ℕ) :=
  Scan.bad (r n) (L n) (ε n) n k

def readings (r : Clocks) (L : Lists) (ε : ℕ → ℚ) (α : ℕ → ℝ) (n : ℕ) :=
  Scan.trace (r n) (L n) (ε n) n (α n)

variable {r : Clocks} {L : Lists} {ε : ℕ → ℚ} {k : ℕ}
    {α : ℕ → ℝ} {x : Tape}

theorem test_sum
    (hr : ∀ n, Monotone (r n)) (hlo : ∀ n i, 0 ≤ r n i) (hhi : ∀ n i, r n i ≤ 1)
    (he0 : ∀ n, 0 < ε n) (he : ∀ n, ε n ≤ 1/2)
    (hsm : Summable fun n => (ε n : ℝ))
    (hc : ∀ n s, (L n s).card ≤ k) :
    (∀ n, IsOpen (failure r L ε k n)) ∧
    (∑' n, volume (failure r L ε k n)) ≠ ∞ := by
  have hb (n : ℕ) := Scan.bound (hr n) (hlo n) (hhi n) (he0 n) (he n) (hc n) n
  refine ⟨fun n => (hb n).1, ne_of_lt ?_⟩
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n => (hb n).2)) ?_
  have hn (n : ℕ) : 0 ≤ 2 * (ε n : ℝ) := by
    have h : 0 < (ε n : ℝ) := Rat.cast_pos.mpr (he0 n)
    positivity
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hn (hsm.mul_left 2)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

theorem recover (hr : ∀ n, Monotone (r n)) (hlo : ∀ n i, 0 ≤ r n i)
    (hhi : ∀ n i, r n i ≤ 1) (he : ∀ n, ε n ≤ 1/2)
    (hα : ∀ n, ∀ p : ℚ, (p : ℝ) ≠ α n) (hb : ∀ n i, (r n i : ℝ) < α n)
    (ha : ∀ᶠ n in atTop, α n ∉ failure r L ε k n)
    (hh : ∀ᶠ n in atTop, ∃ j,
       (1-(ε n : ℝ)) * (α n - (r n j : ℝ)) <
       Scan.mass (r n) (fun i => stem x n ∈ L n i) j) :
    Recover.decodes (readings r L ε α) x := by
  apply Recover.bounded (k := k)
  · exact ha.mono fun _ h => Scan.width h
  · filter_upwards [hh] with n hn
    obtain ⟨j,hj⟩ := hn
    exact Scan.member (hr n) (hlo n) (hhi n) (he n) (hα n) (hb n) hj

def avoids (a : ℝ) (G : ℕ → Set ℝ) : Prop :=
  (∀ n, IsOpen (G n)) → (∑' n, volume (G n)) ≠ ∞ → ∀ᶠ n in atTop, a ∉ G n

variable {t : ℕ → ℚ} {z : ℝ}

/-- Only one strict tail inequality is required at each sufficiently large n. -/
theorem single_clock
    (ht : Monotone t) (hlo : ∀ i, 0 ≤ t i) (hhi : ∀ i, t i ≤ 1)
    (he0 : ∀ n, 0 < ε n) (he : ∀ n, ε n ≤ 1/2)
    (hsm : Summable fun n => (ε n : ℝ)) (hc : ∀ n s, (L n s).card ≤ k)
    (hz : ∀ p : ℚ, (p : ℝ) ≠ z) (hb : ∀ i, (t i : ℝ) < z)
    (ha : avoids z (failure (fun _ => t) L ε k))
    (hh : ∀ᶠ n in atTop, ∃ j,
       (1-(ε n : ℝ)) * (z - (t j : ℝ)) <
       Scan.mass t (fun i => stem x n ∈ L n i) j) :
    Recover.decodes (readings (fun _ => t) L ε (fun _ => z)) x := by
  obtain ⟨ho,hs⟩ := test_sum (fun _ => ht) (fun _ => hlo) (fun _ => hhi) he0 he hsm hc
  exact recover (fun _ => ht) (fun _ => hlo) (fun _ => hhi) he (fun _ => hz)
    (fun _ => hb) (ha ho hs) hh

/-- A finite list of machines can vary with the precision. -/
theorem machines {μ : Measure Tape} [IsProbabilityMeasure μ]
    (F : ℕ → Fin k → Machine) (b x : Tape)
    {a Y : ℕ → Tape} (ha : Tendsto a atTop (𝓝 b))
    (ht : Monotone t) (h0 : t 0 = 0) (hb : ∀ i, (t i : ℝ) < z)
    (htop : z ≤ 1) (hz : ∀ p : ℚ, (p : ℝ) ≠ z)
    (hlim : Tendsto (fun i => (t i : ℝ)) atTop (𝓝 z))
    (hlaw : ErrorRatio μ z (fun i => (t i : ℝ)) Y)
    (he0 : ∀ n, 0 < ε n) (he : ∀ n, ε n ≤ 1/2)
    (hsm : Summable fun n => (ε n : ℝ))
    (havoid : avoids z (failure (fun _ => t)
      (fun n => ForecastList.guesses (F n) a Y n) ε k))
    (hcover : ∀ᶠ n in atTop,
      1 - (ε n : ℝ) < μ.real (⋃ i, success (F n i) b x)) :
    Recover.decodes (readings (fun _ => t)
      (fun n => ForecastList.guesses (F n) a Y n) ε (fun _ => z)) x := by
  have hlo (i : ℕ) : 0 ≤ t i := h0 ▸ ht (Nat.zero_le i)
  have hhi (i : ℕ) : t i ≤ 1 := by exact_mod_cast (hb i).le.trans htop
  apply single_clock ht hlo hhi he0 he hsm (fun n => ForecastList.card (F n) a Y n)
    hz hb havoid
  filter_upwards [hcover] with n hn
  have hm : Monotone (fun i => (t i : ℝ)) := fun _ _ h => Rat.cast_le.mpr (ht h)
  exact (ForecastList.transfer (F n) b x hn ha (by simp [h0]) hm hb hlim hlaw n).exists

#print axioms test_sum
#print axioms recover
#print axioms single_clock
#print axioms machines
end Pure
