import Passage21
/-! A signed horizontal displacement and a fixed pole coefficient.
The losses from the two horizontal pole coordinates combine by the unit
row identity. The two equatorial variables contribute no loss. -/
noncomputable section
namespace Five.Metric22
open Tetra FourVertex Real
open Gram18 (Tri good)
open Bulk20 (Box Lin eval contains corners swing)
set_option maxHeartbeats 10600000
set_option maxRecDepth 36000

def cost (U F X Y M k r l a h d e t : ℝ) :=
  (U+F*(r*d+l*e))^2+(F*t)^2-k*((X+a*Y-M*d)^2+(h*Y-M*e)^2+(M*t)^2)

def loss (b : Box) (F : ℝ) := (b.s^2+b.w^2)*F^2

theorem interpolate {b : Box} {U F X Y M k r l a h d e t : ℝ}
    (unit : r^2+l^2=1) (hk : 0≤k) (inbox : contains b a h d e t)
    (test : corners b (fun a h d e t => loss b F < cost U F X Y M k r l a h d e t)) :
    0 < cost U F X Y M k r l a h d e t := by
  obtain ⟨pa,ph,pd,pe,pt⟩ := inbox
  refine swing (A:=0) (B:=U+F*(r*d+l*e)) (X:=Y) (Y:=X-M*d)
    (f:=(F*t)^2-k*((h*Y-M*e)^2+(M*t)^2))
    (g:=fun z => cost U F X Y M k r l z h d e t) hk (by intro;unfold cost;ring) pa ?_
  intro a1 ha
  refine swing (A:=0) (B:=U+F*(r*d+l*e)) (X:=Y) (Y:=-M*e)
    (f:=(F*t)^2-k*((X+a1*Y-M*d)^2+(M*t)^2))
    (g:=fun z => cost U F X Y M k r l a1 z d e t) hk (by intro;unfold cost;ring) ph ?_
  intro h1 hh
  refine swing (A:=F*r) (B:=U+F*l*e) (X:=-M) (Y:=X+a1*Y)
    (f:=(F*t)^2-k*((h1*Y-M*e)^2+(M*t)^2))
    (g:=fun z => cost U F X Y M k r l a1 h1 z e t) hk (by intro;unfold cost;ring) pd ?_
  intro d1 hd
  refine swing (A:=F*l) (B:=U+F*r*d1) (X:=-M) (Y:=h1*Y)
    (f:=(F*t)^2-k*((X+a1*Y-M*d1)^2+(M*t)^2))
    (g:=fun z => cost U F X Y M k r l a1 h1 d1 z t) hk (by intro;unfold cost;ring) pe ?_
  intro e1 he
  refine swing (A:=F) (B:=0) (X:=M) (Y:=0)
    (f:=(U+F*(r*d1+l*e1))^2-k*((X+a1*Y-M*d1)^2+(h1*Y-M*e1)^2))
    (g:=fun z => cost U F X Y M k r l a1 h1 d1 e1 z) hk (by intro;unfold cost;ring) pt ?_
  intro t1 ht
  have g := test a1 h1 d1 e1 t1 ha hh hd he ht
  unfold loss at g
  linarith only [g,congrArg (fun z => F^2*b.s^2*z) unit]

def correct (b : Box) (A F M : Lin) (k r l a h d e t x y : ℝ) :=
    cost (eval A x y) (eval F x y) x y (eval M x y) k r l a h d e t -
    loss b (eval F x y)

def readings (b : Box) (A F M : Lin) (k r l a h d e t : ℝ) : Tri :=
  let q := correct b A F M k r l a h d e t
  ![q (-1) 1, q 0 1, q 1 0]

lemma identity (b : Box) (A F M : Lin) (k r l a h d e t x y : ℝ) :
    Lift19.poly (readings b A F M k r l a h d e t) x y =
    correct b A F M k r l a h d e t x y := by
  let q := correct b A F M k r l a h d e t
  change q 1 0*x^2+(q 1 0+q 0 1-q (-1) 1)*x*y+q 0 1*y^2=q x y
  unfold q correct cost loss eval
  ring

def certificate (b : Box) (A F M : Lin) (k r l : ℝ) :=
  corners b (fun a h d e t => good (readings b A F M k r l a h d e t))

theorem sound {b : Box} {A F M : Lin} {k r l a h d e t : ℝ}
    (unit : r^2+l^2=1) (pk : 0≤k) (loc : contains b a h d e t)
    (pass : certificate b A F M k r l) {x y : ℝ} (ne : x≠0 ∨ y≠0) :
    0 < cost (eval A x y) (eval F x y) x y (eval M x y) k r l a h d e t := by
  apply interpolate unit pk loc
  intro a0 h0 d0 e0 t0 pa ph pd pe pt
  have v := Gram18.positive (pass a0 h0 d0 e0 t0 pa ph pd pe pt) ne
  have u : 0 < Lift19.poly (readings b A F M k r l a0 h0 d0 e0 t0) x y := v
  rw [identity,correct] at u
  exact sub_pos.mp u
#print axioms interpolate
#print axioms identity
#print axioms sound
end Five.Metric22
