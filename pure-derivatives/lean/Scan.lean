import Recover
import MovingHit
import HeavyList

/-!
# From a single large tail at each precision to a bounded trace

At precision n there are finitely many labels, the words of length n.
Each label has its own moving interval scan. A bad input is one hit by
more than k distinct scans. The estimated cost does not grow with the
number of labels.
-/

open MeasureTheory Filter Set Topology TableForecast
open scoped ENNReal
noncomputable section
namespace Scan

abbrev Slot (n : ℕ) := ↥(Narrow.words n)

def restrictWords (n : ℕ) (L : ℕ → Finset Word) (s : ℕ) : Finset (Slot n) :=
  Finset.univ.filter fun u => u.val ∈ L s

theorem mem_restrict {n : ℕ} {L : ℕ → Finset Word} {s : ℕ} {u : Slot n} :
    u ∈ restrictWords n L s ↔ u.val ∈ L s := by
  simp [restrictWords]

theorem restrict_width (n : ℕ) (L : ℕ → Finset Word) (s : ℕ) :
    (restrictWords n L s).card ≤ (L s).card :=
  Finset.card_le_card_of_injOn Subtype.val (fun _ hu => mem_restrict.mp hu)
    (fun _ _ _ _ he => Subtype.ext he)

def windows (r : ℕ → ℚ) (L : ℕ → Finset Word) (ε : ℚ) (n : ℕ) (u : Slot n) : Set ℝ :=
  MovingHit.E r (fun i => u ∈ restrictWords n L i) ε

def bad (r : ℕ → ℚ) (L : ℕ → Finset Word) (ε : ℚ) (n k : ℕ) : Set ℝ :=
  HeavyList.excess (windows r L ε n) k

def trace (r : ℕ → ℚ) (L : ℕ → Finset Word) (ε : ℚ) (n : ℕ) (z : ℝ) : Finset Word :=
  (HeavyList.labels (windows r L ε n) z).image Subtype.val

variable {r : ℕ → ℚ} {L : ℕ → Finset Word} {ε : ℚ} {n k : ℕ} {α : ℝ}

theorem bound (hr : Monotone r) (hlo : ∀ i, 0 ≤ r i) (hhi : ∀ i, r i ≤ 1)
    (he0 : 0 < ε) (he : ε ≤ 1/2) (hc : ∀ s, (L s).card ≤ k) (n : ℕ) :
    IsOpen (bad r L ε n k) ∧
      volume (bad r L ε n k) ≤ ENNReal.ofReal (2*(ε:ℝ)) * k := by
  have hw (s : ℕ) := (restrict_width n L s).trans (hc s)
  obtain ⟨h1,h2⟩ := HeavyList.list_bound hr hlo hhi hw
  exact HeavyList.excess_bound (E := windows r L ε n) (ε := (ε:ℝ))
    (fun _ => MovingHit.open_E _ _ _)
    (fun _ => MovingHit.excess hr hlo hhi he0 he (HeavyList.volume_V hr hlo hhi)) h1 h2

theorem width (ha : α ∉ bad r L ε n k) : (trace r L ε n α).card ≤ k :=
  Finset.card_image_le.trans (le_of_not_gt ha)

def mass (r : ℕ → ℚ) (P : ℕ → Prop) (j : ℕ) : ℝ :=
  ∑' i, part (increment (fun t => (r t : ℝ))) P j i

theorem gain_sum {P : ℕ → Prop} [DecidablePred P] (hr : Monotone r)
    (hlo : ∀ i, 0 ≤ r i) (hhi : ∀ i, r i ≤ 1) (j : ℕ) :
    HasSum (fun i => (MovingHit.gain r P (i+j) : ℝ)) (mass r P j) := by
  have h := (HeavyList.volume_V (active := P) hr hlo hhi).summable
  have hd := (summable_nat_add_iff j).mpr h
  have hp : Summable (part (increment (fun t => (r t : ℝ))) P j) := by
    apply (summable_nat_add_iff j).mp
    refine hd.congr ?_
    intro i
    by_cases hi : P (i+j) <;> simp [MovingHit.gain,part,increment,hi]
  have hz : (∑ i ∈ Finset.range j, part (increment (fun t => (r t : ℝ))) P j i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [part, not_le.mpr (Finset.mem_range.mp hi)]
  unfold mass
  rw [← hp.sum_add_tsum_nat_add j,hz,zero_add]
  convert hd.hasSum using 1
  apply tsum_congr
  intro i
  by_cases hi : P (i+j) <;> simp [MovingHit.gain,part,increment,hi]

theorem member (hr : Monotone r) (hlo : ∀ i, 0 ≤ r i) (hhi : ∀ i, r i ≤ 1)
    (he : ε ≤ 1/2) (hα : ∀ v : ℚ, (v : ℝ) ≠ α) (hb : ∀ i, (r i : ℝ) < α)
    {x : Tape} {j : ℕ}
    (hw : (1-(ε : ℝ)) * (α - (r j : ℝ)) < mass r (fun i => stem x n ∈ L i) j) :
    stem x n ∈ trace r L ε n α := by
  let u : Slot n := ⟨stem x n,Narrow.mem_words.mpr List.length_ofFn⟩
  refine Finset.mem_image.mpr ⟨u,HeavyList.mem_labels.mpr ?_,rfl⟩
  have ht : (1-(ε : ℝ)) * (α - (r j : ℝ)) <
      mass r (fun i => u ∈ restrictWords n L i) j := by
    simpa only [mem_restrict] using hw
  exact MovingHit.hit hlo hhi he hα hb (gain_sum hr hlo hhi j) ht

#print axioms mem_restrict
#print axioms restrict_width
#print axioms bound
#print axioms width
#print axioms gain_sum
#print axioms member
end Scan
