import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A deterministic dyadic split on the Cantor space

Find the first depth resolving the clopen input, refine as far as
the denominator requires, and take the first words in lexicographic order.
-/

open MeasureTheory Set Filter Topology PiNat
noncomputable section
namespace CylinderSplit
abbrev Bits := ℕ → Bool
abbrev Word (n : ℕ) := Fin n → Bool

def extend {n : ℕ} (w : Word n) : Bits :=
  fun i => if h : i < n then w ⟨i,h⟩ else false

def cell {n : ℕ} (w : Word n) := cylinder (extend w) n

private theorem cell_mem {n : ℕ} (w : Word n) (x : Bits) :
    x ∈ cell w ↔ ∀ i : Fin n, x i.val = w i := by
  constructor
  · intro hx i
    simpa [extend, i.isLt] using mem_cylinder_iff.mp hx i.val i.isLt
  · intro hx
    apply mem_cylinder_iff.mpr
    intro i hi
    simpa [extend, hi] using hx ⟨i,hi⟩

private theorem cell_clopen {n : ℕ} (w : Word n) : IsClopen (cell w) := by
  refine ⟨?_, isOpen_cylinder _ _ _⟩
  rw [cell, cylinder_eq_pi]
  exact isClosed_set_pi (fun _ _ => isClosed_singleton)

/-- The depth n cells refine S at each of its points. -/
def Fine (S : Set Bits) (n : ℕ) := ∀ x ∈ S, cylinder x n ⊆ S

private theorem depth_exists {S : Set Bits} (hS : IsClopen S) : ∃ n, Fine S n := by
  classical
  have cover : ∀ x : S, ∃ n, cylinder x.val n ⊆ S := by
    intro x
    obtain ⟨U, ⟨y,n,rfl⟩, hx, h⟩ :=
      (isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open x.property hS.isOpen
    exact ⟨n, (mem_cylinder_iff_eq.mp hx).symm ▸ h⟩
  choose N hN using cover
  obtain ⟨t, ht⟩ := hS.isClosed.isCompact.elim_finite_subcover
    (fun x : S => cylinder x.val (N x)) (fun _ => isOpen_cylinder _ _ _)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,self_mem_cylinder _ _⟩)
  refine ⟨t.sup N, ?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
  have e : cylinder x (N y) = cylinder y.val (N y) := mem_cylinder_iff_eq.mp hxy
  exact (cylinder_anti x (Finset.le_sup (f := N) hy)).trans (e.symm ▸ hN y)

def depth (S : Set Bits) : ℕ := by
  classical
  exact if h : ∃ n, Fine S n then Nat.find h else 0

private theorem depth_fine {S : Set Bits} (hS : IsClopen S) {n : ℕ} (hn : depth S ≤ n) :
    Fine S n := by
  classical
  have hd : Fine S (depth S) := by
    unfold depth
    rw [dite_eq_left (depth_exists hS)]
    exact Nat.find_spec (depth_exists hS)
  exact fun x hx => (cylinder_anti x hn).trans (hd x hx)

def inside (S : Set Bits) (n : ℕ) : Finset (Word n) := by
  classical
  exact Finset.univ.filter fun w => cell w ⊆ S

def region {n : ℕ} (s : Finset (Word n)) : Set Bits := ⋃ w ∈ s, cell w

private theorem region_subset {S : Set Bits} {n : ℕ} {s : Finset (Word n)}
    (hs : s ⊆ inside S n) : region s ⊆ S := by
  classical
  intro x hx
  obtain ⟨w,hw,hxw⟩ := mem_iUnion₂.mp hx
  exact (Finset.mem_filter.mp (hs hw)).2 hxw

private theorem resolve {S : Set Bits} {n : ℕ} (h : Fine S n) :
    region (inside S n) = S := by
  classical
  refine Set.Subset.antisymm (region_subset (Finset.Subset.refl _)) ?_
  intro x hx
  let w : Word n := fun i => x i.val
  have hw : x ∈ cell w := (cell_mem w x).mpr (fun _ => rfl)
  have he : cylinder x n = cell w := mem_cylinder_iff_eq.mp hw
  exact mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, he ▸ h x hx⟩, hw⟩

def Fair (μ : Measure Bits) := ∀ x n, μ.real (cylinder x n) = (1 / 2 : ℝ) ^ n

private theorem region_mass {μ : Measure Bits} [IsFiniteMeasure μ] (hf : Fair μ)
    {n : ℕ} (s : Finset (Word n)) :
    μ.real (region s) = (s.card : ℝ) * (1 / 2 : ℝ) ^ n := by
  have dis : (↑s : Set (Word n)).PairwiseDisjoint cell := by
    intro i _ j _ h
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact h (funext fun k => ((cell_mem i x).mp hx k).symm.trans ((cell_mem j x).mp hy k))
  rw [region, measureReal_biUnion_finset dis (fun w _ => (cell_clopen w).isOpen.measurableSet)]
  simp [cell, hf _ _, nsmul_eq_mul]

private def orderedPart {α : Type} [LinearOrder α] (s : Finset α) (k : ℕ) : Finset α :=
  ((s.sort (· ≤ ·)).take k).toFinset

private theorem part_spec {α : Type} [LinearOrder α] (s : Finset α) (k : ℕ)
    (hk : k ≤ s.card) : orderedPart s k ⊆ s ∧ (orderedPart s k).card = k := by
  constructor
  · intro w hw
    unfold orderedPart at hw
    exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hw))
  · unfold orderedPart
    rw [List.toFinset_card_of_nodup ((Finset.sort_nodup s _).sublist (List.take_sublist _ _)),
      List.length_take, Finset.length_sort, min_eq_left hk]

abbrev wordOrder (n : ℕ) : LinearOrder (Word n) :=
  LinearOrder.lift' List.ofFn List.ofFn_injective

def first {n : ℕ} (s : Finset (Word n)) (k : ℕ) : Finset (Word n) :=
  @orderedPart _ (wordOrder n) s k

private theorem first_spec {n : ℕ} (s : Finset (Word n)) (k : ℕ) (hk : k ≤ s.card) :
    first s k ⊆ s ∧ (first s k).card = k :=
  @part_spec _ (wordOrder n) s k hk

/-- Take a clopen piece of mass k / 2^e when it fits. -/
def takeMass (k e : ℕ) (S : Set Bits) :=
  let n := depth S + e
  region (first (inside S n) (k * 2 ^ depth S))

theorem split {μ : Measure Bits} [IsFiniteMeasure μ] (hf : Fair μ)
    {S : Set Bits} (hS : IsClopen S) (k e : ℕ)
    (h : (k : ℝ) * (1 / 2 : ℝ) ^ e ≤ μ.real S) :
    IsClopen (takeMass k e S) ∧ takeMass k e S ⊆ S ∧
    μ.real (takeMass k e S) = (k : ℝ) * (1 / 2 : ℝ) ^ e := by
  let n := depth S + e
  let s := inside S n
  let l := k * 2 ^ depth S
  have hr : region s = S := resolve (depth_fine hS (Nat.le_add_right _ _))
  have he : (l : ℝ) * (1 / 2 : ℝ) ^ n = (k : ℝ) * (1 / 2 : ℝ) ^ e := by
    dsimp [l, n]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    have hpow : (2:ℝ) ^ depth S * (1 / 2 : ℝ) ^ depth S = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ = (k : ℝ) * ((2 : ℝ) ^ depth S * (1/2 : ℝ) ^ depth S) * (1/2 : ℝ) ^ e := by ring
      _ = _ := by rw [hpow]; ring
  have hl : l ≤ s.card := by
    have hpos : 0 < (1 / 2 : ℝ) ^ n := by positivity
    rw [← Nat.cast_le (α := ℝ)]
    apply (mul_le_mul_iff_left₀ hpos).mp
    rw [he, ← region_mass hf s, hr]
    exact h
  obtain ⟨ha,hb⟩ := first_spec s l hl
  refine ⟨isClopen_biUnion_finset (fun w _ => cell_clopen w), region_subset ha, ?_⟩
  change μ.real (region (first s l)) = _
  rw [region_mass hf, hb, he]

#print axioms cell_mem
#print axioms cell_clopen
#print axioms depth_exists
#print axioms depth_fine
#print axioms region_subset
#print axioms resolve
#print axioms region_mass
#print axioms part_spec
#print axioms first_spec
#print axioms split

end CylinderSplit
