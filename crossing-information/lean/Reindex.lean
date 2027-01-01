import Uniform

section ReindexPart

/-!
# Reindexing the two Gaussian streams as one scalar sequence

The primary stream occupies row zero and auxiliary row i occupies row
i+1. The natural-number pairing function enumerates the entries of these
rows. Both changes of index preserve product topology and product law.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory
open Tidal (Record)
noncomputable section
namespace Split

def joinRows (z : sample) : Aux
  | 0 => z.1
  | i+1 => z.2 i

def rowsEquiv : sample ≃ₜ Aux where
  toFun := joinRows
  invFun a := (a 0,fun i => a (i+1))
  left_inv _ := rfl
  right_inv a := by
    funext i
    cases i <;> rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    cases i with
    | zero => exact continuous_fst
    | succ j => exact (continuous_apply j).comp continuous_snd
  continuous_invFun :=
    (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply (i+1))

/-- Finite sets of rows split into the optional first row and a set of
auxiliary indices. This identity includes the empty set of rows. -/
theorem rows_law : noise.map rowsEquiv = Typical.Γ := by
  unfold noise Typical.Γ
  apply Measure.eq_infinitePi
  intro S t ht
  let R := (S.erase 0).preimage Nat.succ Nat.succ_injective.injOn
  have hR (j : ℕ) : j ∈ R ↔ j+1 ∈ S := by
    simp [R]
  let B := if 0 ∈ S then t 0 else univ
  have hB (x : Record) : x ∈ B ↔ (0 ∈ S → x ∈ t 0) := by
    by_cases h : 0 ∈ S <;> simp [B,h]
  have he : rowsEquiv ⁻¹' ((S : Set ℕ).pi t) =
      B ×ˢ ((R : Set ℕ).pi fun j => t (j+1)) := by
    ext z
    rw [mem_preimage, Set.mem_pi, mem_prod, hB, Set.mem_pi]
    constructor
    · intro h
      exact ⟨fun hz => h 0 hz,fun j hj => h (j+1) ((hR j).mp hj)⟩
    · rintro ⟨h0,hr⟩ i hi
      cases i with
      | zero => exact h0 hi
      | succ j => exact hr j ((hR j).mpr hi)
  have hp : (∏ j ∈ R, Typical.γ (t (j+1))) =
      ∏ i ∈ S.erase 0, Typical.γ (t i) := by
    apply Finset.prod_preimage Nat.succ (S.erase 0) Nat.succ_injective.injOn
      (fun i => Typical.γ (t i))
    intro i hi hn
    cases i with
    | zero => exact ((Finset.mem_erase.mp hi).1 rfl).elim
    | succ j => exact (hn ⟨j,rfl⟩).elim
  rw [Measure.map_apply rowsEquiv.measurable (.pi S.countable_toSet (fun i _ => ht i)),
    he, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht (i+1)), hp]
  by_cases h : 0 ∈ S
  · rw [show B = t 0 from ite_eq_left h]
    exact Finset.mul_prod_erase S (fun i => Typical.γ (t i)) h
  · rw [show B = univ from ite_eq_right h, measure_univ, one_mul, Finset.erase_eq_of_notMem h]

def pairRows : Aux ≃ₜ Record where
  toFun a n := a (Nat.unpair n).1 (Nat.unpair n).2
  invFun z i j := z (Nat.pair i j)
  left_inv a := by
    funext i j
    change a (Nat.unpair (Nat.pair i j)).1 (Nat.unpair (Nat.pair i j)).2 = a i j
    rw [Nat.unpair_pair]
  right_inv z := by
    funext n
    exact congrArg z (Nat.pair_unpair n)
  continuous_toFun := continuous_pi fun n =>
    (continuous_apply (Nat.unpair n).2).comp (continuous_apply (Nat.unpair n).1)
  continuous_invFun :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply (Nat.pair i j)

theorem pair_law_rows : Typical.Γ.map pairRows = standard := by
  let f := (MeasurableEquiv.curry ℕ ℕ ℝ).symm
  let g := MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) Nat.pairEquiv
  have he : (pairRows : Aux → Record) = g ∘ f := by
    funext a n
    change a (Nat.unpair n).1 (Nat.unpair n).2 = _
    simp [f,g,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,Nat.pairEquiv]
    rfl
  rw [he, ← Measure.map_map g.measurable f.measurable]
  unfold f g Typical.Γ Typical.γ standard GaussianNoise.centered
  rw [Measure.infinitePi_map_curry_symm (fun _ : ℕ => fun _ : ℕ => gaussianReal 0 1),
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => gaussianReal 0 1) Nat.pairEquiv]

def reindex : sample ≃ₜ Record := rowsEquiv.trans pairRows

theorem reindex_pair (z : sample) (i j : ℕ) :
    reindex z (Nat.pair i j) = joinRows z i j := by
  change joinRows z (Nat.unpair (Nat.pair i j)).1 (Nat.unpair (Nat.pair i j)).2 = _
  rw [Nat.unpair_pair]

theorem reindex_primary (z : sample) (i : ℕ) : reindex z (Nat.pair 0 i) = z.1 i :=
  reindex_pair z 0 i

theorem reindex_aux (z : sample) (i j : ℕ) :
    reindex z (Nat.pair (i+1) j) = z.2 i j :=
  reindex_pair z (i+1) j

theorem reindex_add (x z : sample) : reindex (x + z) = reindex x + reindex z := by
  funext n
  obtain ⟨⟨i,j⟩,rfl⟩ := Nat.pairEquiv.surjective n
  change reindex (x+z) (Nat.pair i j) = reindex x (Nat.pair i j) + reindex z (Nat.pair i j)
  rw [reindex_pair, reindex_pair, reindex_pair]
  cases i <;> rfl

theorem reindex_smul (A : ℝ) (x : sample) : reindex (A • x) = A • reindex x := by
  funext n
  obtain ⟨⟨i,j⟩,rfl⟩ := Nat.pairEquiv.surjective n
  change reindex (A • x) (Nat.pair i j) = A * reindex x (Nat.pair i j)
  rw [reindex_pair, reindex_pair]
  cases i <;> rfl

theorem reindex_observation (A : ℝ) (x z : sample) :
    reindex (A • x + z) = fun i => A * reindex x i + reindex z i := by
  rw [reindex_add, reindex_smul]
  rfl

theorem reindex_noise : noise.map reindex = GaussianNoise.centered (fun _ => 1) := by
  change noise.map (pairRows ∘ rowsEquiv) = _
  rw [← Measure.map_map pairRows.measurable rowsEquiv.measurable, rows_law, pair_law_rows]

theorem reindex_ae_iff {p : Record → Prop} :
    (∀ᵐ y ∂standard, p y) ↔ ∀ᵐ z ∂noise, p (reindex z) := by
  rw [show standard = noise.map reindex from reindex_noise.symm]
  exact reindex.toMeasurableEquiv.measurableEmbedding.ae_map_iff

#print axioms rowsEquiv
#print axioms rows_law
#print axioms pairRows
#print axioms pair_law_rows
#print axioms reindex
#print axioms reindex_pair
#print axioms reindex_primary
#print axioms reindex_aux
#print axioms reindex_add
#print axioms reindex_smul
#print axioms reindex_observation
#print axioms reindex_noise
#print axioms reindex_ae_iff
end Split
end

end ReindexPart
