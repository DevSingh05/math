import AxisFree20
import Mathlib.Analysis.Convex.Caratheodory
/-! Each point of a fitted shadow admits a lift involving at most
three vertices, including when the two pole images are distinct. -/
noncomputable section
namespace Five.Lift20
open Tetra FourVertex Tetra.Expansion Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 38000
variable {P W : Solid} {w : Radon5.Data} {s : ℝ} {A B : Space} {t : Plane}

def small (P : Solid) (Y : Space) :=
  ∃ I : Finset Vertex, I.card≤3 ∧ Y∈convexHull ℝ (P '' (↑I : Set Vertex))

lemma member {Y : Space} (e : small P Y) : Y∈hull P := by
  obtain ⟨I,_,g⟩ := e
  exact convexHull_mono (Set.image_subset_range _ _) g

theorem choose_three (h : t∈panel P A B) : ∃ Y, small P Y ∧ shot A B Y=t := by
  classical
  obtain ⟨ι,fin,z,b,sub,ind,pos,u,m⟩ := eq_pos_convex_span_of_mem_convexHull h
  choose i f using fun j => sub (Set.mem_range_self j)
  have k := ind.card_le_finrank_succ
  have l := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
  have dim : Module.finrank ℝ Plane=2 := by rw [Module.finrank_prod];simp
  rw [dim] at l
  let I := Finset.univ.image i
  let Y := ∑ j,b j • P (i j)
  refine ⟨Y,⟨I,Finset.card_image_le.trans (by rw [Finset.card_univ];exact k.trans (Nat.add_le_add_right l 1)),?_⟩,?_⟩
  · exact (convex_convexHull ℝ _) |>.sum_mem (fun j _ => (pos j).le) u
      (fun j _ => subset_convexHull ℝ _ ⟨i j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩)
  let L : Space →ₗ[ℝ] Plane := (innerₗ Space A).prod (innerₗ Space B)
  change L Y=t
  rw [show Y=∑ j,b j • P (i j) from rfl,map_sum,←m]
  exact Finset.sum_congr rfl (fun j _ => by rw [map_smul,show L (P (i j))=z j from f j])

def sparse (P : Solid) (w : Radon5.Data) (s : ℝ) :=
  ∃ W, (∀ i,small P (W i)) ∧ Valid P W s (result w W)

def triangles (P : Solid) (s : ℝ) :=
  ∃ W n, (∀ i,small P (W i)) ∧ Valid P W s n

theorem triangular : Witness P s ↔ triangles P s := by
  constructor
  · rintro ⟨a,b,c,d,t,u,v,f⟩
    obtain ⟨E,x,y⟩ := Tetra.Expansion.extend u
    have k : E 2≠0 := by
      intro z
      have l : ⟪E 2,E 2⟫=1 := by simp
      rw [z] at l;simp at l
    choose W w m using fun i => choose_three (f i)
    refine ⟨W,E 2,w,fun i => member (w i),k,pack (P:=P) (W:=W) (s:=s) (v:=t) m u v ?_ ?_⟩
    · rw [←x];simp [E.inner_eq_ite]
    rw [←y];simp [E.inner_eq_ite]
  rintro ⟨W,n,_,g⟩
  exact equivalence.mpr ⟨W,n,g⟩
#print axioms choose_three
#print axioms triangular
end Five.Lift20
