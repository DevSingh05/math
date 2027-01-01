import Prefix
import KTail
import Mathlib.Data.Set.Card

/-!
# Recovering individual paths from complete lists of bounded width

The effectiveness of the enumeration of lists is separate. We show
that one fixed isolating prefix works at every precision. A finite
number of complete lists then forces the desired output prefix.
-/
open Filter Set Topology KTail PiNat
noncomputable section
namespace Narrow

def pass (n : ℕ) (L : Finset Word) : Set Tape := {y | stem y n ∈ L}

theorem same {x y : Tape} {n : ℕ} (h : stem y n = stem x n) :
    y ∈ cylinder x n := by
  have he : (fun i : Fin n => y i.val) = (fun i : Fin n => x i.val) :=
    List.ofFn_injective h
  exact fun i hi => congrFun he ⟨i,hi⟩

theorem pass_closed (n : ℕ) (L : Finset Word) : IsClosed (pass n L) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨cylinder x n, ?_, isOpen_cylinder _ x n, self_mem_cylinder _ _⟩
  intro y hy hmem
  have he : stem y n = stem x n := congrArg List.ofFn
    (funext fun i : Fin n => hy i.val i.isLt)
  exact hx (show stem x n ∈ L from he ▸ (show stem y n ∈ L from hmem))

/-- All paths meeting every list form a finite set. -/
theorem finite_paths {N : ℕ → ℕ} {L : ℕ → Finset Word} {d : ℕ}
    (hN : Tendsto N atTop atTop) (hL : ∀ i, (L i).card ≤ d) :
    (⋂ i, pass (N i) (L i)).Finite := by
  classical
  by_contra h
  obtain ⟨T,hT,hc⟩ := (show (⋂ i, pass (N i) (L i)).Infinite from h).exists_subset_card_eq (d+1)
  have sep : ∀ x : Tape, ∃ k, Disjoint ((↑T : Set Tape) \ {x}) (cylinder x k) :=
    fun x => exists_disjoint_cylinder (T.finite_toSet.sdiff.isClosed) (by simp)
  choose k hk using sep
  obtain ⟨i, hi⟩ := (hN.eventually (eventually_ge_atTop (T.sup k))).exists
  have hb : T.card ≤ (L i).card := by
    apply Finset.card_le_card_of_injOn (fun x => stem x (N i))
    · intro x hx
      exact mem_iInter.mp (hT hx) i
    · intro x hx y hy he
      by_contra hne
      have hf : k y ≤ N i := (Finset.le_sup (f := k) hy).trans hi
      exact disjoint_left.mp (hk y) ⟨hx,hne⟩ (cylinder_anti y hf (same he))
  rw [hc] at hb
  exact (Nat.not_succ_le_self d) (hb.trans (hL i))

theorem finite_recovery {N : ℕ → ℕ} {L : ℕ → Finset Word} {d : ℕ}
    (hN : Tendsto N atTop atTop) (hL : ∀ i, (L i).card ≤ d) (x : Tape)
    (hx : ∀ i, stem x (N i) ∈ L i) :
    ∃ l, ∀ m, ∃ u : Finset ℕ, (∀ i ∈ u, stem x (N i) ∈ L i) ∧ ∀ y ∈ cylinder x l,
      (∀ i ∈ u, stem y (N i) ∈ L i) → y ∈ cylinder x m := by
  let P := ⋂ i, pass (N i) (L i)
  have hf : P.Finite := finite_paths hN hL
  obtain ⟨l,hl⟩ := exists_disjoint_cylinder
    (show IsClosed (P \ {x}) from hf.sdiff.isClosed) (by simp : x ∉ P \ {x})
  refine ⟨l,fun m => ?_⟩
  have hd : Disjoint (cylinder x l \ cylinder x m) P := by
    apply disjoint_left.mpr
    intro y hy hp
    have hne : y ≠ x := by rintro rfl; exact hy.2 (self_mem_cylinder _ _)
    exact disjoint_left.mp hl ⟨hp,hne⟩ hy.1
  have compact := ((Prefix.clopen_cylinder x l).isClosed.sdiff
    (isOpen_cylinder _ x m)).isCompact
  obtain ⟨u, hu⟩ := compact.elim_finite_subfamily_closed
    (fun i => pass (N i) (L i)) (fun _ => pass_closed _ _) hd
  refine ⟨u,fun i _ => hx i,fun y hy hw => ?_⟩
  by_contra hno
  exact disjoint_left.mp hu ⟨hy,hno⟩ (mem_iInter₂.mpr hw)

#print axioms same
#print axioms pass_closed
#print axioms finite_paths
#print axioms finite_recovery
end Narrow
