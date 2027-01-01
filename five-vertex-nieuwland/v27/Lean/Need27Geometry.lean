import Passage26
/-! A tetrahedron of admissible crossings and height splits. The
coordinates are (x,y/h,r), where h is both altitude and pole length. -/
noncomputable section
namespace Five.Need27
open Tetra FourVertex Tetra.Expansion Real Oblique14
open Prism26 (V Tet)
open scoped RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000

def verts : Tet :=
  ![![13/32,95/512,1/32], ![13/32,97/512,1/32],
    ![1/8,3/16,47/512], ![1/8,3/16,49/512]]
def center : V := ![17/64,3/16,1/16]
def solid (p : V) : Solid :=
  Need26.point (433/500) (p 0,p 1*(433/500)) (p 2)
def A : Space := !₂[1,0,0]
def B : Space := !₂[0,0,1]
def C : Space := !₂[76/229,213/229,36/229]
def D : Space := !₂[132/229,-76/229,171/229]
def offset : Plane := (1/1000,1/2000)

theorem frames : Ortho2 A B ∧ Ortho2 C D := by
  constructor
  · norm_num only [Ortho2,A,B,Five.triple];norm_num
  · norm_num only [Ortho2,C,D,Five.triple];norm_num

theorem independent (w : Fin 4 → ℝ) (s : ∑ i,w i=0)
    (g : ∀ j,(∑ i,w i*verts i j)=0) : ∀ i,w i=0 := by
  have a := g 0
  have b := g 1
  have c := g 2
  norm_num [Fin.sum_univ_four,verts] at s a b c
  intro i; fin_cases i <;> simp <;> linarith only [a,b,c,s]

theorem average (j : Fin 3) : ∑ i, (1/4:ℝ)*verts i j=center j := by
  fin_cases j <;> norm_num [verts,center,Fin.sum_univ_four]

theorem member : center ∈ convexHull ℝ (Set.range verts) :=
  Prism26.combine (fun _ => 1/4) (by intro;norm_num) (by norm_num) average

theorem genuine {p : V} (m : p∈convexHull ℝ (Set.range verts)) :
    Need26.sample (solid p) := by
  obtain ⟨w,b,s,g⟩ := Prism26.weights m
  have u := g 0
  have v := g 1
  have d := g 2
  norm_num [Fin.sum_univ_four,verts] at s u v d
  apply Need26.same
  all_goals norm_num [Need26.inside]
  all_goals split_ands <;> linarith only [b 0,b 1,b 2,b 3,s,u,v,d]

def n : Plane := (1299/1600,47/64)

theorem cap {s : ℝ} (k : Need26.fits (solid center) A B C D s) :
    s ≤ 99157000/99647157 := by
  have v (i : Vertex) : 0 ≤ ⟪Need26.axis A B n,solid center i⟫ ∧
      ⟪Need26.axis A B n,solid center i⟫ ≤ 1299/1600 := by
    fin_cases i <;> norm_num [Need26.axis,A,B,n,solid,center,Need26.point,family,Shadow9.dot]
  have j := Need26.test k n (R:=1299/1600) (by
    intro i j; linarith only [(v i).2,(v j).1]) 4 0
  norm_num [Need26.axis,C,D,n,solid,center,Need26.point,family,Shadow9.dot] at j
  linarith only [j]
#print axioms frames
#print axioms independent
#print axioms average
#print axioms member
#print axioms genuine
#print axioms cap
end Five.Need27
