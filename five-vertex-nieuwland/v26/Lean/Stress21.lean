import Tests21
/-! Failure of a fixed-frame equatorial certificate strictly inside
the box, with a nondegenerate height split and interior crossing. -/
noncomputable section
namespace Five.Stress21
open Tetra FourVertex Real Chord15 Box7 Bulk20 Rat21 Tests21 Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 4600000
set_option maxRecDepth 32000

def r : ℝ := 1/1000000
def a : ℝ := 57/512
def h : ℝ := (86+r)/512
def d : ℝ := (128+r)/512
def e : ℝ := (-64+r)/512
def t : ℝ := (32-r)/512
def x : ℝ := (1+a)*r-r*d
def y : ℝ := h*r-r*e
def u : ℝ := r*t
def p : ℝ := x+d
def q : ℝ := y+e
def v : ℝ := t-u
def P := family a h x y u p q v
def c := embed fragile.c
def f := embed fragile.f

lemma genuine : Cross a h x y u p q v := by
  constructor
  · norm_num [h,r]
  · norm_num [u,t,r]
  · norm_num [v,t,u,r]
  · norm_num [a]
  · norm_num [a,h,r]
  · norm_num [a,h,r]
  apply meeting
  all_goals norm_num [reach,a,h,x,y,p,q,u,v,t,d,e,r]

lemma interior :
    |a-(box fragile).a|<(box fragile).r ∧ |h-(box fragile).h|<(box fragile).r ∧
    |p-x-(box fragile).d|<(box fragile).s ∧ |q-y-(box fragile).e|<(box fragile).s ∧
    |u+v-(box fragile).t|<(box fragile).w :=
  by norm_num [box,fragile,abs_lt,a,h,p,q,x,y,u,v,t,d,e,r]

lemma obstruction :
    h/Tilt21.scale <
    -⟪f,P 1⟫ + (a*⟪f,P 2⟫-h*⟪c,P 2⟫) + ((1-a)*⟪f,P 4⟫+h*⟪c,P 4⟫) := by
  norm_num [P,family,f,c,embed,fragile,Shadow9.dot,a,h,p,q,x,y,u,v,t,d,e,r,Tilt21.scale]

theorem failure : ¬Panel21.pays P a h c f (h/Tilt21.scale) := by
  rintro ⟨l,m,n,k,g⟩
  exact obstruction.not_ge ((add_le_add (add_le_add (g 1).1 (g 2).2.1) (g 4).2.2).trans k)

theorem no_translation : ¬∃ X Y : ℝ, ∀ i,
    reach a h (Tilt21.scale*⟪c,P i⟫+X) (Tilt21.scale*⟪f,P i⟫+Y) := by
  rintro ⟨X,Y,g⟩
  have b := (g 1).1
  have l := (g 2).2.2.1
  have w := (g 4).2.2.2
  have j := (div_lt_iff₀ Tilt21.pos).mp obstruction
  linarith only [j,b,l,w]

theorem raw_insufficient :
    corners (box fragile) (fun A H D E T =>
      Tilt21.scale*Tilt21.value c f A H D E T ≤ H) ∧
    contains (box fragile) a h (p-x) (q-y) (u+v) ∧
    h < Tilt21.scale*Tilt21.value c f a h (p-x) (q-y) (u+v) := by
  obtain ⟨i,j,l,n,w⟩ := interior
  refine ⟨raw,⟨i.le,j.le,l.le,n.le,w.le⟩,?_⟩
  by_contra! ok
  obtain ⟨α,β,z,j,k,l,w,E⟩ := Grid16.product genuine
  have g := Support21.sufficient (D:=!₂[p-x,q-y,u+v]) (Tilt21.balance c f a h) (le_refl _)
    _ (Tilt21.mem a h j k) z l.le w.le
  rw [Tilt21.position,E] at g
  obtain ⟨L,M,N,K,z0⟩ := g
  refine failure ⟨L,M,N,?_,?_⟩
  · rw [le_div_iff₀ Tilt21.pos,mul_comm]
    exact (mul_le_mul_of_nonneg_left K Tilt21.pos.le).trans ok
  intro i
  simpa only [P,Tilt21.first,Tilt21.second,inner_neg_left,inner_sub_left,inner_add_left,
    real_inner_smul_left] using z0 i
#print axioms genuine
#print axioms no_translation
#print axioms raw_insufficient
end Five.Stress21
