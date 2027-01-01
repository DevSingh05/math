import Face18Pair
import Tilt18Box
/-! Two factorizations for each projected length and each offset. -/
noncomputable section
namespace Five.Face18
open Tetra FourVertex Real
open Tilt18 (data Span Data power add)
open Grid16 (Cell length2)
set_option maxHeartbeats 4600000
set_option maxRecDepth 32000

def det (a h d e : ℝ) (i : Fin 3) := ![e,a*e-h*d,(a-1)*e-h*d] i
def dotL (a h d e : ℝ) (i : Fin 3) :=
  ![a*d+h*e,d,-d] i
def dotR (a h d e : ℝ) (i : Fin 3) :=
  ![(1-a)*d-h*e,(a-1)*d+h*e,a*d+h*e] i
def leftI (c : Cell) (i : Fin 3) : Span :=
  ![c.A,c.A,(⟨1,1⟩:Span).sub c.A] i
def rightI (c : Cell) (i : Fin 3) : Span :=
  let u := add (c.A.prod c.A.left) (power c.H)
  ![(⟨1,1⟩:Span).sub c.A,u,u] i
def detI (c : Cell) (i : Fin 3) : Span :=
  ![c.Y,(c.A.prod c.Y).sub (c.H.prod c.X),(c.A.left.prod c.Y).sub (c.H.prod c.X)] i
def dotLI (c : Cell) (i : Fin 3) : Span :=
  ![add (c.A.prod c.X) (c.H.prod c.Y),c.X,(⟨0,0⟩:Span).sub c.X] i
def dotRI (c : Cell) (i : Fin 3) : Span :=
  let f := add (c.A.left.prod c.X) (c.H.prod c.Y)
  ![(⟨0,0⟩:Span).sub f,f,add (c.A.prod c.X) (c.H.prod c.Y)] i

variable {a h d e t : ℝ} {c : Cell}

lemma identities (a h d e t : ℝ) (i : Fin 3) :
    let m := data a h d e t i
    let s := length2 d e t
    m.M=m.len*s-m.g^2 ∧ m.M=m.len*t^2+(det a h d e i)^2 ∧
    m.B=left a h i*s-m.g*dotL a h d e i ∧
    m.C=right a h i*s-m.g*dotR a h d e i := by
  fin_cases i <;> norm_num [data,length2,left,right,det,dotL,dotR] <;> split_ands <;> ring

lemma intervals (b : c.contains a h d e t) (i : Fin 3) :
    (leftI c i).has (left a h i) ∧ (rightI c i).has (right a h i) ∧
    (detI c i).has (det a h d e i) ∧ (dotLI c i).has (dotL a h d e i) ∧
    (dotRI c i).has (dotR a h d e i) := by
  obtain ⟨a0,h0,x,y,_⟩ := b
  have ap := Grid16.I.shift a0
  have l := Grid16.I.minus (show (⟨1,1⟩:Span).has 1 from ⟨le_rfl,le_rfl⟩) a0
  have v := Tilt18.plus (Grid16.I.times a0 ap) (Tilt18.up h0)
  have w := Grid16.I.times h0 x
  have r := Tilt18.plus (Grid16.I.times a0 x) (Grid16.I.times h0 y)
  have q := Tilt18.plus (Grid16.I.times ap x) (Grid16.I.times h0 y)
  have zero : (⟨0,0⟩:Span).has 0 := ⟨le_rfl,le_rfl⟩
  fin_cases i
  · refine ⟨a0,l,y,r,?_⟩
    change ((⟨0,0⟩:Span).sub (add (c.A.left.prod c.X) (c.H.prod c.Y))).has ((1-a)*d-h*e)
    rw [show (1-a)*d-h*e = 0-((a-1)*d+h*e) by ring]
    exact Grid16.I.minus zero q
  · exact ⟨a0,v,Grid16.I.minus (Grid16.I.times a0 y) w,x,q⟩
  refine ⟨l,v,Grid16.I.minus (Grid16.I.times ap y) w,?_,r⟩
  have z := Grid16.I.minus zero x
  rw [zero_sub] at z
  exact z
#print axioms identities
#print axioms intervals
end Five.Face18
