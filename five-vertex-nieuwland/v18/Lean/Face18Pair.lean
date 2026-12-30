import Face18Align
import Tilt18Metric
/-! The two directed offsets at each end of a side. -/
noncomputable section
namespace Five.Face18
open Tetra FourVertex Real Chord15 Oblique14
open Tilt18 (data pole)
open Tri16 (size cross)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000
set_option maxRecDepth 34000
variable {a h x y u p q v d e t : ℝ}

def left (a _h : ℝ) (i : Fin 3) : ℝ := ![a,a,1-a] i
def right (a h : ℝ) (i : Fin 3) : ℝ := ![1-a,a*(a-1)+h^2,a*(a-1)+h^2] i

lemma triangle (i : Fin 3) :
    let j := data a h d e t i
    Host (family a h x y u p q v) j.len (left a h i) h ∧
    j.len - left a h i = right a h i := by
  dsimp only
  fin_cases i
  · refine ⟨⟨0,1,2,?_,?_,?_⟩,?_⟩
    all_goals simp only [cross,size,Shadow9.dot];simp [data,family,left,right]
    ring
  · refine ⟨⟨0,2,1,?_,?_,?_⟩,?_⟩
    all_goals simp only [cross,size,Shadow9.dot];simp [data,family,left,right]
    all_goals ring
  refine ⟨⟨1,2,0,?_,?_,?_⟩,?_⟩
  all_goals simp only [cross,size,Shadow9.dot];simp [data,family,left,right]
  all_goals ring

def accepts (a h d e t s : ℝ) (i j : Fin 3) : Prop :=
  let m := data a h d e t i
  let l := (data a h d e t j).len
  let D := √(Grid16.length2 d e t)
  0<l ∧ 0<m.M ∧ (Pay l (left a h j) m.M m.B t D s ∨ Pay l (right a h j) m.M m.B t D s)

theorem score {s : ℝ} (c : Cross a h x y u p q v) (ps : 0<s) {i j : Fin 3}
    (ok : accepts a h (p-x) (q-y) (u+v) s i j) :
    s ≤ number (hull (family a h x y u p q v)) := by
  obtain ⟨pl,pm,obj⟩ := ok
  obtain ⟨g,eq⟩ := triangle (a:=a) (h:=h) (x:=x) (y:=y) (u:=u) (p:=p) (q:=q) (v:=v)
    (d:=p-x) (e:=q-y) (t:=u+v) j
  have f := (Tilt18.moving c i).1
  have ax := Tilt18.pole_eq a h x y u p q v
  have pt := add_pos c.pu c.pv
  have pos : 0<Grid16.length2 (p-x) (q-y) (u+v) := by unfold Grid16.length2;positivity
  have z := (Tilt18.sq (p-x) (q-y) (u+v)).trans (sq_sqrt pos.le).symm
  apply Five.lower (Oblique14.full c.ph c.pu) ps
  rcases obj with l|r
  · exact use_view c.meet ax f g (sqrt_pos.mpr pos) c.ph pt ps pl pm z l
  have k := flip g
  rw [eq] at k
  exact use_view c.meet ax f k (sqrt_pos.mpr pos) c.ph pt ps pl pm z r
#print axioms score
end Five.Face18
