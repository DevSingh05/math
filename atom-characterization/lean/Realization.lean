import Dyadic
import Prefix
import Disjoint

/-!
# From dyadic increments and a convergent stream to a point mass

All events and all open sets are specified by the input data. The construction
does not receive the limit point. The last two results state precisely where a
point must avoid this test and where an external transfer inequality is used.
-/

open MeasureTheory Set Filter Topology PiNat
open scoped ENNReal Function

noncomputable section
namespace Realization

abbrev Bits := ℕ → Bool

structure Data where
  steps : ℕ → Bits
  num : ℕ → ℕ
  exp : ℕ → ℕ

def Data.d (s : Data) (j : ℕ) := (s.num j : ℝ) * (1 / 2 : ℝ) ^ s.exp j

def scale (k : ℕ) := (1 / 2 : ℝ) ^ (k + 1)

def stream (μ : Measure Bits) (s : Data) (k : ℕ) : ℕ → Set Bits :=
  Prefix.events μ (fun j => scale k * s.d j) s.steps
    (fun j => CylinderSplit.takeMass (s.num j) (k + 1 + s.exp j))

def test (μ : Measure Bits) (s : Data) (k : ℕ) := Prefix.bad μ (stream μ s k)

def ratio (μ : Measure Bits) (s : Data) (β : ℝ) (k : ℕ) (I : Set Bits) (n : ℕ) :=
  μ.real ((⋃ i ≥ n, stream μ s k i) ∩ I) / (β - ∑ i ∈ Finset.range n, s.d i)

variable {μ : Measure Bits} [IsProbabilityMeasure μ] {s : Data} {β : ℝ}
  {x : Bits}

theorem stream_spec (hf : CylinderSplit.Fair μ) (hd : HasSum s.d β) (hb : β ≤ 1)
    (k j : ℕ) :
    IsClopen (stream μ s k j) ∧
    stream μ s k j ⊆ Prefix.free μ (stream μ s k) (fun i => scale k * s.d i) s.steps j ∧
    μ.real (stream μ s k j) = scale k * s.d j := by
  have sc : 0 < scale k := by unfold scale; positivity
  have hi : scale k * β ≤ 1 / 2 := by
    refine (mul_le_of_le_one_right sc.le hb).trans ?_
    unfold scale
    rw [pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hn : ∀ i, 0 ≤ scale k * s.d i := by
    intro i
    unfold Data.d
    positivity
  refine Prefix.events_spec (hd.mul_left (scale k)) hi hn s.steps
    (fun i => CylinderSplit.takeMass (s.num i) (k + 1 + s.exp i)) ?_ j
  intro i S hS h
  have eq : scale k * s.d i = (s.num i : ℝ) * (1 / 2 : ℝ) ^ (k + 1 + s.exp i) := by
    unfold Data.d scale
    rw [pow_add]
    ring
  rw [eq] at h ⊢
  exact CylinderSplit.split hf hS _ _ h

theorem test_spec (hf : CylinderSplit.Fair μ) (hd : HasSum s.d β) (hb : β ≤ 1)
    (k : ℕ) :
    IsOpen (test μ s k) ∧ μ.real (test μ s k) ≤ (1 / 2 : ℝ) ^ k ∧
    Pairwise (Disjoint on stream μ s k) := by
  have H := stream_spec hf hd hb k
  refine ⟨Prefix.isOpen_bad _ _, Prefix.test_bound (hd.mul_left (scale k))
    (mul_le_of_le_one_right ?_ hb) (fun j => (H j).2.2),
    Prefix.disjoint_of_free (fun j => (H j).2.1)⟩
  unfold scale
  positivity

/-- Outside the intersection of the test, one disjoint stream has the
exact point-mass ratios on every cylinder about the limit. -/
theorem eventual_ratio (hf : CylinderSplit.Fair μ) (hd : HasSum s.d β) (hb : β ≤ 1)
    (hp : ∀ n, 0 < β - ∑ i ∈ Finset.range n, s.d i)
    (ha : Tendsto s.steps atTop (𝓝 x)) (hx : x ∉ ⋂ k, test μ s k) :
    ∃ k, ∀ l, ∀ᶠ n in atTop, ratio μ s β k (cylinder x l) n = scale k := by
  obtain ⟨k,hk⟩ := not_forall.mp (mt mem_iInter.mpr hx)
  have H := stream_spec hf hd hb k
  have hpos (l : ℕ) : 0 < μ.real (cylinder x l) := by rw [hf]; positivity
  have hcap := Prefix.capture (hd.mul_left (scale k)) ha hpos hk
    (fun i _ hy => ((H i).2.1 hy).1)
  exact ⟨k, LateAtoms.cylinder_ratio_of_disjoint_tails
    (fun j => (H j).1.isOpen.measurableSet) (test_spec hf hd hb k).2.2
    (fun j => (H j).2.2) hd hp hcap⟩

/-- If the derivative limits define finite measures and each one is
dominated up to its own positive factor, the target law has an atom.
The effective test avoidance and the transfer are external inputs. -/
theorem point_mass (hf : CylinderSplit.Fair μ) (hd : HasSum s.d β) (hb : β ≤ 1)
    (hp : ∀ n, 0 < β - ∑ i ∈ Finset.range n, s.d i)
    (ha : Tendsto s.steps atTop (𝓝 x)) (hx : x ∉ ⋂ k, test μ s k)
    (σ : ℕ → Measure Bits) [∀ k, IsFiniteMeasure (σ k)] (ν : Measure Bits)
    (hs : ∀ k l, Tendsto (ratio μ s β k (cylinder x l)) atTop
      (𝓝 ((σ k).real (cylinder x l))))
    (hc : ∀ k, ∃ t : ℝ≥0∞, 0 < t ∧ t • σ k ≤ ν) :
    ∃ k, σ k = ENNReal.ofReal (scale k) • Measure.dirac x ∧ 0 < ν {x} := by
  obtain ⟨k,hk⟩ := not_forall.mp (mt mem_iInter.mpr hx)
  have H := stream_spec hf hd hb k
  have hpos (l : ℕ) : 0 < μ.real (cylinder x l) := by rw [hf]; positivity
  have hcap := Prefix.capture (hd.mul_left (scale k)) ha hpos hk
    (fun i _ hy => ((H i).2.1 hy).1)
  exact ⟨k, (LateAtoms.atom_of_disjoint_tails
    (fun j => (H j).1.isOpen.measurableSet) (test_spec hf hd hb k).2.2
    (fun j => (H j).2.2) hd hp hcap (hs k) (by unfold scale; positivity) (hc k)).2⟩

#print axioms stream_spec
#print axioms test_spec
#print axioms eventual_ratio
#print axioms point_mass

end Realization
