import Passage26
/-! Three affine pieces for an arbitrary equator and arbitrary
pole displacement. -/
noncomputable section
namespace Five.Map27
open Tetra FourVertex Real
open Oblique14 (family)
open Grid16 (point unit crossing)
open Prism26 (V roots)
set_option maxHeartbeats 4300000
set_option maxRecDepth 31000

def b (z : V) := z 0-z 1/(2*Prism26.h)
def c (z : V) := z 1/Prism26.h
def r (z : V) := z 2/Prism26.h

def pts (a h d e t : ℝ) (z : V) : Solid :=
  family a h (b z+a*c z-r z*d) (h*c z-r z*e) (r z*t)
    (b z+a*c z+(1-r z)*d) (h*c z+(1-r z)*e) ((1-r z)*t)

lemma corners (i : Fin 3) (j : Fin 4) :
    unit (c (roots i j)) ∧ (1-c (roots i j))*b (roots i j) = b (roots i j) := by
  fin_cases i <;> fin_cases j <;> norm_num [unit,b,c,Prism26.h,roots,
    Prism26.A,Prism26.B,Prism26.C,Prism26.d]

lemma endpoint (i : Fin 3) (j : Fin 4) (a h d e t : ℝ) :
    let z := roots i j
    pts a h d e t z=point a h d e t (b z) (c z) (r z) := by
  dsimp only [point,pts,crossing]
  rw [(corners i j).2,add_comm (b _)]

theorem domain {α β u : ℝ} (l : unit α) (m : unit β) (n : unit u) (a h d e t : ℝ) :
    ∃ i z, z∈convexHull ℝ (Set.range (roots i)) ∧
      pts a h d e t z=point a h d e t α β u := by
  obtain ⟨k,v,w,j⟩ := Tube26.feasible l m
  obtain ⟨i,q⟩ := Prism26.cover k v w j n.1 n.2
  refine ⟨i,_,q,?_⟩
  simp only [pts,point,b,c,r,Prism26.h,Tube26.base,crossing]
  norm_num
  congr 1 <;> ring

lemma combine {w : Fin 4 → ℝ} {i : Fin 3} {z : V} (a h d e t : ℝ)
    (s : ∑ j,w j=1) (u : ∀ k,(∑ j,w j*roots i j k)=z k) (l : Vertex) :
    ∑ j,w j • pts a h d e t (roots i j) l=pts a h d e t z l := by
  ext k
  have p := u 0
  have q := u 1
  have v := u 2
  simp only [Fin.sum_univ_four] at p q v s ⊢
  unfold pts b c r
  rw [←p,←q,←v]
  fin_cases l <;> fin_cases k <;>
    simp [family,Prism26.h] <;>
    first | ring1 | (linear_combination d*s) | linarith only [s,congrArg (a*·) s,congrArg (h*·) s,congrArg (d*·) s,congrArg (e*·) s,congrArg (t*·) s]
#print axioms domain
#print axioms combine
end Five.Map27
