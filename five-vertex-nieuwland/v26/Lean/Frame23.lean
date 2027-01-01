import Segment23
/-! Rational host frames with a nonsingular horizontal restriction.
The moving projection sends the entire first coordinate axis to zero. -/
noncomputable section
namespace Five.Frame23
open Tetra FourVertex Real Tetra.Expansion
open Segment23 (View onPlane flatten)
open Grid16 (trial)
open scoped RealInnerProductSpace
set_option maxHeartbeats 6900000
set_option maxRecDepth 33000

def g (x y : ℝ) := 1-x^2-y^2
def den (x y : ℝ) := 1+x^2+y^2
def a (x y : ℝ) : Space :=
  !₂[(1+x^2-y^2)/den x y,2*x*y/den x y,2*y/den x y]
def b (x y : ℝ) : Space :=
  !₂[2*x*y/den x y,(1-x^2+y^2)/den x y,-2*x/den x y]
def U (x y : ℝ) : Plane := (2*y/g x y,-2*x/g x y)
def pull (x y l m : ℝ) : Plane :=
  (trial/g x y*((1-x^2+y^2)*l-2*x*y*m),
   trial/g x y*((1+x^2-y^2)*m-2*x*y*l))
def movingX (c s f : ℝ) : Space := !₂[0,c,-s*f]
def movingY (c s f : ℝ) : Space := !₂[0,s,c*f]

variable {x y c s f : ℝ}
lemma pos (x y : ℝ) : 0<den x y := by unfold den;positivity

theorem host (x y : ℝ) : Ortho2 (a x y) (b x y) := by
  have dn := (pos x y).ne'
  simp only [Ortho2,Five.triple,a,b]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> unfold den <;> ring

theorem plug (cs : c^2+s^2=1) (ff : f^2=1) :
    Ortho2 (movingX c s f) (movingY c s f) := by
  simp only [Ortho2,Five.triple,movingX,movingY]
  norm_num
  split_ands <;> linarith only [cs,congrArg (fun z => c^2*z) ff,congrArg (fun z => s^2*z) ff,
    congrArg (fun z => c*s*z) ff]

theorem determinant (x y : ℝ) :
    a x y 0*b x y 1-a x y 1*b x y 0=g x y/den x y := by
  have dn := (pos x y).ne'
  simp [a,b]
  field_simp
  unfold den g
  ring

theorem project (hg : 0<1-x^2-y^2) (Z : Space) :
    shot (a x y) (b x y) Z=shot (a x y) (b x y) (onPlane (flatten (U x y) Z)) := by
  have gn : g x y≠0 := hg.ne'
  have dn := (pos x y).ne'
  ext <;> simp [shot,Shadow9.dot,onPlane,flatten,U,a,b] <;> field_simp <;> unfold g <;> ring

theorem recover (hg : 0<1-x^2-y^2) (l m : ℝ) :
    shot (a x y) (b x y) (onPlane (pull x y l m))=(trial*l,trial*m) := by
  have gn : g x y≠0 := hg.ne'
  have dn := (pos x y).ne'
  ext <;> simp [shot,Shadow9.dot,onPlane,pull,a,b] <;> field_simp <;> unfold den g <;> ring

lemma times (A B : Space) (X : Plane) (r : ℝ) :
    shot A B (onPlane (r • X))=r • shot A B (onPlane X) := by
  ext <;> simp [shot,Shadow9.dot,onPlane] <;> ring

theorem moving (hg : 0<1-x^2-y^2) (c s f : ℝ) (Z : Space) :
    trial • shot (movingX c s f) (movingY c s f) Z =
      shot (a x y) (b x y) (onPlane (Z 0 • (0:Plane)+Z 1 • pull x y c s+
        Z 2 • pull x y (-s*f) (c*f))) := by
  rw [smul_zero,zero_add,Segment23.linear,times,times,recover hg,recover hg]
  ext <;> simp [shot,movingX,movingY,Shadow9.dot] <;> ring

def make (x y c s f : ℝ) (hg : 0<1-x^2-y^2) (cs : c^2+s^2=1) (ff : f^2=1) : View where
  a := a x y
  b := b x y
  c := movingX c s f
  d := movingY c s f
  U := U x y
  X := 0
  p := pull x y c s
  q := pull x y (-s*f) (c*f)
  host := host x y
  plug := plug cs ff
  project := project hg
  moving := moving hg c s f

theorem independent (hg : 0<1-x^2-y^2) (cs : c^2+s^2=1) (ff : f^2=1) :
    let V := make x y c s f hg cs ff
    0<V.a 0*V.b 1-V.a 1*V.b 0 := by
  intro V
  change 0<a x y 0*b x y 1-a x y 1*b x y 0
  rw [determinant]
  exact div_pos hg (pos x y)

theorem entries (hg : 0<1-x^2-y^2) (cs : c^2+s^2=1) (ff : f^2=1) :
    let V := make x y c s f hg cs ff
    V.a=a x y ∧ V.b=b x y ∧ V.c=movingX c s f ∧ V.d=movingY c s f ∧
    V.U=U x y ∧ V.X=0 ∧ V.p=pull x y c s ∧ V.q=pull x y (-s*f) (c*f) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem distinct (x y : ℝ) : a x y ≠ 0 ∧ b x y ≠ 0 := by
  have h := host x y
  constructor
  · intro e
    have u := h.1
    rw [e] at u;simp at u
  intro e
  have u := h.2.1
  rw [e] at u;simp at u

theorem tilted (x y : ℝ) : (a x y 2 ≠ 0 ↔ y ≠ 0) ∧ (b x y 2 ≠ 0 ↔ x ≠ 0) := by
  have d := (pos x y).ne'
  simp [a,b,d]

lemma inject {A B : Space} (det : 0<A 0*B 1-A 1*B 0) :
    Function.Injective (fun z => shot A B (onPlane z)) := by
  intro u v eq
  have e := congrArg Prod.fst eq
  have d := congrArg Prod.snd eq
  simp [shot,Shadow9.dot,onPlane] at e d
  ext
  · apply mul_left_cancel₀ det.ne'
    linarith only [congrArg (fun z => B 1*z) e,congrArg (fun z => A 1*z) d]
  apply mul_left_cancel₀ det.ne'
  linarith only [congrArg (fun z => B 0*z) e,congrArg (fun z => A 0*z) d]

theorem horizontal (hg : 0<1-x^2-y^2) (cs : c^2+s^2=1) (ff : f^2=1) :
    let V := make x y c s f hg cs ff
    Function.Injective (fun z => shot V.a V.b (onPlane z)) :=
  inject (independent hg cs ff)

theorem flatten_exact (hg : 0<1-x^2-y^2) (cs : c^2+s^2=1) (ff : f^2=1) (Z W : Space) :
    let V := make x y c s f hg cs ff
    shot V.a V.b Z=shot V.a V.b W ↔ flatten V.U Z=flatten V.U W := by
  intro V
  rw [V.project Z,V.project W]
  exact (horizontal hg cs ff).eq_iff

theorem orientation (hg : 0<1-x^2-y^2) (cs : c^2+s^2=1) (ff : f^2=1) :
    let V := make x y c s f hg cs ff
    V.p.1*V.q.2-V.p.2*V.q.1=trial^2*f*den x y/g x y := by
  intro V
  have gn : g x y≠0 := hg.ne'
  have id : (1-x^2+y^2)*(1+x^2-y^2)-(2*x*y)^2=den x y*g x y := by
    unfold den g;ring
  simp only [V,make,pull]
  field_simp
  linear_combination trial^2*f*(c^2+s^2)*id + trial^2*f*den x y*g x y*cs
#print axioms horizontal
#print axioms orientation
#print axioms make
#print axioms independent
end Five.Frame23
