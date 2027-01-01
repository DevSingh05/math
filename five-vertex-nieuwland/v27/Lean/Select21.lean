import Track21
/-! Any unit horizontal row gives a possible view. The two row signs
may vary with the crossing point and the split between the poles. -/
noncomputable section
namespace Five.Select21
open Tetra FourVertex Tetra.Expansion Real Oblique14 Chord15
open Grid16 (unit point crossing)
open Track21 (Trace)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5800000
set_option maxRecDepth 38000
variable {a h x y u p q v d e T s r t α β z L B G C : ℝ}

def width (a h r t : ℝ) := max |r| (max |a*r+h*t| |(a-1)*r+h*t|)
def row (r t : ℝ) : Space := !₂[r,t,0]
def up : Space := !₂[0,0,1]
def center (a h α β r t : ℝ) := h*(crossing a α β*r+h*β*t)

def rule (a h d e T s r t B G C : ℝ) :=
  r^2+t^2=1 ∧ h*width a h r t≤B ∧ |h*(d*r+e*t)|≤G ∧
  Fee21.Plan B (a*T) ((1-a)*T) T G C ∧ s*C≤h

lemma span (ph : 0<h) (b : h*width a h r t≤B) :
    ∃ L : ℝ, (L≤0 ∧ 0≤L+B) ∧ (L≤h*r ∧ h*r≤L+B) ∧
      L≤h*(a*r+h*t) ∧ h*(a*r+h*t)≤L+B := by
  rw [width,mul_max_of_nonneg _ _ ph.le,mul_max_of_nonneg _ _ ph.le,
    ←abs_of_pos ph,←abs_mul,←abs_mul,←abs_mul] at b
  simp only [abs_of_pos ph,max_le_iff,abs_le] at b
  refine ⟨min 0 (min (h*r) (h*(a*r+h*t))),?_⟩
  have n : 0≤B := by linarith only [b]
  simp only [min_add,le_min_iff,min_le_iff]
  grind

lemma in_span (j : unit α) (k : unit β)
    (l : (L≤0 ∧ 0≤L+B) ∧ (L≤h*r ∧ h*r≤L+B) ∧
      L≤h*(a*r+h*t) ∧ h*(a*r+h*t)≤L+B) :
    L≤center a h α β r t ∧ center a h α β r t≤L+B := by
  have middle : L≤α*(h*r) ∧ α*(h*r)≤L+B := by
    constructor <;> linarith only [mul_le_mul_of_nonneg_left l.2.1.1 j.1,
      mul_le_mul_of_nonneg_left l.2.1.2 j.1,mul_nonpos_of_nonpos_of_nonneg l.1.1 (sub_nonneg.mpr j.2),
      mul_nonneg l.1.2 (sub_nonneg.mpr j.2)]
  unfold center crossing
  constructor <;> linarith only [mul_le_mul_of_nonneg_left middle.1 (sub_nonneg.mpr k.2),
    mul_le_mul_of_nonneg_left middle.2 (sub_nonneg.mpr k.2),
    mul_le_mul_of_nonneg_left l.2.2.1 k.1,mul_le_mul_of_nonneg_left l.2.2.2 k.1]

lemma oriented (ph : 0<h) (pt : 0<T) (j : unit α) (k : unit β) (pz : 0<z) (hz : z<1)
    (f : rule a h d e T s r t B G C) :
    let P := point a h d e T α β z
    ∃ c D, Ortho2 c D ∧ Panel21.pays P a h c D C ∧ T^2≤Add18.sq c D (P 4-P 3) := by
  intro P
  obtain ⟨o,span0,u,m,_⟩ := f
  obtain ⟨L,l⟩ := span ph span0
  have zl := in_span j k l
  let Z := center a h α β r t-L
  let g := h*(d*r+e*t)
  have lo : 0≤Z := sub_nonneg.mpr zl.1
  have hi : Z≤B := by unfold Z;linarith only [zl.2]
  have ortho : Ortho2 (row r t) up := by
    simp only [Ortho2,row,up,Five.triple];norm_num;linarith only [o]
  have edge (i) (hi : i∈base) : L≤h*⟪row r t,P i⟫ ∧ h*⟪row r t,P i⟫≤L+B ∧ ⟪up,P i⟫=0 := by
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [P,point,family,row,up,Shadow9.dot] <;>
      split_ands <;> linarith only [l]
  have pos : Trace P h (row r t) up 3 4 L B g T z Z := by
    refine ⟨.inl ⟨rfl,rfl⟩,ortho,edge,?_,?_,?_,?_⟩
    all_goals simp [P,point,family,row,up,Shadow9.dot,g,Z,center]
    all_goals ring
  rcases le_total z (1/2) with z0|z0
  · obtain ⟨c,o,e,h⟩ := Track21.choice pos m u lo hi pz.le z0 pt.le
    exact ⟨c,up,o,e,h⟩
  have neg : Trace P h (row r t) (-up) 4 3 L B (-g) T (1-z) Z := by
    refine ⟨.inr ⟨rfl,rfl⟩,?_,?_,?_,?_,?_,?_⟩
    · simpa only [Ortho2,inner_neg_left,inner_neg_right,neg_neg,neg_eq_zero] using ortho
    · intro i j;simpa only [inner_neg_left,neg_eq_zero] using edge i j
    · linarith only [pos.ux]
    · rw [inner_neg_left,pos.uy];ring
    · linarith only [pos.dx]
    rw [inner_neg_left,pos.dy];ring
  have n : |-g|≤G := by rw [abs_neg];exact u
  obtain ⟨c,o,e,h⟩ := Track21.choice neg m n lo hi (by linarith) (by linarith) pt.le
  exact ⟨c,-up,o,e,h⟩

theorem separated (m : Cross a h x y u p q v) (ps : 0<s)
    (f : rule a h (p-x) (q-y) (u+v) s r t B G C) :
    Panel21.separate (family a h x y u p q v) s (u+v) := by
  obtain ⟨α,β,z,j,k,l,w,eq⟩ := Grid16.product m
  have e := oriented m.ph (add_pos m.pu m.pv) j k l w f
  dsimp only at e
  rw [eq] at e
  obtain ⟨c,D,o,b,n⟩ := e
  exact ⟨c,D,Panel21.pose m o ps b f.2.2.2.2,n⟩
#print axioms separated
end Five.Select21
