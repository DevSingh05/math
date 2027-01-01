import Check27
/-! The whole active parent, with all equatorial crossing points
and every positive split of the vertical height. -/
noncomputable section
namespace Five.Record27
open Tetra FourVertex Real Box7 Lens27
open Bulk20 (atEnd contains)
open Prism26 (roots)
open Oblique14 (family)
set_option maxHeartbeats 5700000
set_option maxRecDepth 33000

def parent : Bulk20.Box :=
  ⟨59/512,233/512,176/512,240/512,88/512,1/512,16/512,8/512⟩

lemma matching (i : Fin 3) (j : Fin 4) :
    Map27.b (roots i j)=(B i j:ℝ) ∧ Map27.c (roots i j)=(C i j:ℝ) ∧
    Map27.r (roots i j)=(R i j:ℝ) ∧ (1-C i j)*B i j=B i j := by
  fin_cases i <;>fin_cases j <;> norm_num [B,C,R,Map27.b,Map27.c,Map27.r,roots,Prism26.h,
    Prism26.A,Prism26.B,Prism26.C,Prism26.d]

lemma ends {a b : ℚ} {x : ℝ} (g : atEnd ((a:ℝ)/512) ((b:ℝ)/512) x) :
    ∃ i : Bool, x=(side a b i:ℝ) := by
  rcases g with rfl|rfl
  · exact ⟨false,by simp [side];ring⟩
  exact ⟨true,by simp [side];ring⟩

lemma loss (i) : Box23.loss parent (cut (lens i) (allowed i))=(tax (lens i):ℝ) := by
  simp [Box23.loss,parent,cut,view,tax,transQ]

theorem verified : Prism27.covers parent := by
  intro i
  refine ⟨view (lens i) (allowed i),0,fun j => ⟨cut (lens i) (allowed i),rfl,rfl,?_⟩⟩
  obtain ⟨f,g,u,z⟩ := matching i j
  dsimp only
  rw [f,g,u]
  intro a h d e t l m n p q x y w
  norm_num [parent] at l m n p q
  obtain ⟨a0,rfl⟩ := ends (a:=59) (b:=1) (x:=a) (by norm_num;exact l)
  obtain ⟨h0,rfl⟩ := ends (a:=233) (b:=1) (x:=h) (by norm_num;exact m)
  obtain ⟨d0,rfl⟩ := ends (a:=176) (b:=16) (x:=d) (by norm_num;exact n)
  obtain ⟨e0,rfl⟩ := ends (a:=240) (b:=16) (x:=e) (by norm_num;exact p)
  obtain ⟨t0,rfl⟩ := ends (a:=88) (b:=8) (x:=t) (by norm_num;exact q)

  rw [loss]
  exact charge (allowed i) z (complete i j a0 h0 d0 e0 t0) x y w

theorem all_crossings {a h x y u p q v : ℝ} (m : Chord15.Cross a h x y u p q v)
    (loc : contains parent a h (p-x) (q-y) (u+v)) :
    Grid16.trial ≤ number (hull (family a h x y u p q v)) :=
  Prism27.lower m loc verified
#print axioms verified
#print axioms all_crossings
end Five.Record27
