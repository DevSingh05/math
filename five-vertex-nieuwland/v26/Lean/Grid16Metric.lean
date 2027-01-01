import Passage15
/-! Exact squared projected lengths with no division. -/
noncomputable section
namespace Five.Grid16
open Tetra FourVertex Real Chord15 Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 5300000
set_option maxRecDepth 31000
variable {a h x y u p q v d e t L Z : ℝ} {i j : Vertex} {n c w : Space}

def edge (r z d e t : ℝ) := (r^2+z^2)*t^2+(r*e-z*d)^2
def m2 (a h d e t : ℝ) :=
  max (t^2+e^2) (max (edge a h d e t) (edge (a-1) h d e t))

def length2 (d e t : ℝ) := d^2+e^2+t^2
lemma sq (x y u p q v : ℝ) :
    chord x y u p q v ^ 2 = length2 (p-x) (q-y) (u+v) := sq_sqrt (by positivity)

lemma identity {D : ℝ} (un : ⟪n,n⟫=1)
    (g : (!₂[d,e,t] : Space) = D • n) (r z : ℝ) :
    edge r z d e t = D^2 * ‖perp n (!₂[r,z,0]:Space)‖^2 := by
  let A : Space := !₂[r,z,0]
  let B : Space := !₂[d,e,t]
  have price : edge r z d e t = ⟪B,B⟫*⟪A,A⟫-⟪B,A⟫^2 := by
    rw [Shadow9.dot,Shadow9.dot,Shadow9.dot]
    simp [A,B,edge];ring
  have orth : ⟪A,n⟫=⟪n,A⟫ := real_inner_comm _ _
  rw [price,show B = D • n from g,←real_inner_self_eq_norm_sq]
  change ⟪D • n,D • n⟫*⟪A,A⟫-⟪D • n,A⟫^2 =
    D^2*⟪perp n A,perp n A⟫
  simp only [perp,inner_sub_right,inner_sub_left,real_inner_smul_left,
    real_inner_smul_right,orth,un]
  ring

lemma under {P : Solid} {D : ℝ} (f : Frame P n c w i j L Z)
    (g : (!₂[d,e,t] : Space) = D • n)
    {k l : Vertex} (hk : k ∈ base) (hl : l ∈ base)
    {r z : ℝ} (b : P l-P k= !₂[r,z,0]) :
    edge r z d e t ≤ D^2 * L^2 := by
  rw [identity f.cn.2.1 g,←b]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (f.major _ hk _ hl) 2) (sq_nonneg _)

lemma metric {D : ℝ} (f : Frame (family a h x y u p q v) n c w i j L Z)
    (ax : family a h x y u p q v 4-family a h x y u p q v 3 = D • n) :
    m2 a h (p-x) (q-y) (u+v) ≤ D^2*L^2 := by
  have g : (!₂[p-x,q-y,u+v] : Space)=D • n := by
    rw [←ax];ext i;fin_cases i <;> simp [family,add_comm]
  rw [m2,max_le_iff,max_le_iff]
  refine ⟨?_,?_,?_⟩
  · rw [show (u+v)^2 + (q-y)^2 = edge 1 0 (p-x) (q-y) (u+v) by simp [edge]]
    apply under f g (k:=0) (l:=1) (by decide) (by decide)
    ext i;fin_cases i <;> simp [family]
  · apply under f g (k:=0) (l:=2) (by decide) (by decide)
    ext i;fin_cases i <;> simp [family]
  apply under f g (k:=1) (l:=2) (by decide) (by decide)
  ext i;fin_cases i <;> simp [family]
#print axioms metric
end Five.Grid16
