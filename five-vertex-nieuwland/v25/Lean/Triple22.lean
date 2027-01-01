import Passage21
import Mathlib.Analysis.Convex.Radon
/-! For fixed orthonormal frames a separate translation for each
triple of moving points suffices. The host uses its entire shadow. -/
noncomputable section
namespace Five.Triple22
open Tetra FourVertex Tetra.Expansion Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 4700000
set_option maxRecDepth 28000
variable {K : Set Plane} {V : Vertex → Plane} {s : ℝ}

def fit (K : Set Plane) (V : Vertex → Plane) (s : ℝ) :=
  ∃ t : Plane, ∀ i, s • V i+t∈K

def ten (K : Set Plane) (V : Vertex → Plane) (s : ℝ) :=
  ∀ I : Finset Vertex, I.card=3 → ∃ t : Plane, ∀ i∈I, s • V i+t∈K

theorem three (cv : Convex ℝ K) : fit K V s ↔ ten K V s := by
  constructor
  · rintro ⟨t,g⟩ I _
    exact ⟨t,fun i _ => g i⟩
  intro g
  let F (i : Vertex) : Set Plane := {t | s • V i+t∈K}
  have dim : Module.finrank ℝ Plane=2 := by rw [Module.finrank_prod];simp
  have c (i : Vertex) (_ : i∈Finset.univ) : Convex ℝ (F i) := by
    intro x hx y hy a b ha hb ab
    have h := cv (show s • V i+x∈K from hx) (show s • V i+y∈K from hy) ha hb ab
    have e : a • (s • V i+x)+b • (s • V i+y)=s • V i+(a • x+b • y) := by
      rw [smul_add,smul_add,add_add_add_comm,←add_smul,ab,one_smul]
    rw [e] at h;exact h
  have e : (⋂ i ∈ (Finset.univ : Finset Vertex), F i).Nonempty := by
    apply Convex.helly_theorem (by rw [dim];decide) c
    intro I _ n
    rw [dim] at n
    obtain ⟨t,v⟩ := g I n
    exact ⟨t,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun h => v i h⟩
  obtain ⟨t,h⟩ := e
  exact ⟨t,fun i => Set.mem_iInter.mp (Set.mem_iInter.mp h i) (Finset.mem_univ i)⟩

def full_test (P : Solid) (s : ℝ) :=
  ∃ a b c d : Space, Ortho2 a b ∧ Ortho2 c d ∧
    ten (panel P a b) (fun i => shot c d (P i)) s

theorem exact_test (P : Solid) : Witness P s ↔ full_test P s := by
  constructor
  · rintro ⟨a,b,c,d,t,o,p,g⟩
    exact ⟨a,b,c,d,o,p,(three (convex_convexHull ℝ _)).mp ⟨t,g⟩⟩
  rintro ⟨a,b,c,d,o,p,g⟩
  obtain ⟨t,f⟩ := (three (convex_convexHull ℝ _)).mpr g
  exact ⟨a,b,c,d,t,o,p,f⟩

theorem bound {P : Solid} (u : Meter.Full P) (ps : 0<s) :
    s ≤ number (hull P) ↔ full_test P s := by
  rw [Lift20.exact_scale u ps,←Lift20.equivalence,exact_test]
#print axioms three
#print axioms bound
end Five.Triple22
