import Grid16Ray
/-! A bounded product chart. There are five coordinates in the projected
test. Two more mark a crossing in the closed equator, and one splits the
total height. The top edge of the crossing square maps to the apex. -/
noncomputable section
namespace Five.Grid16
open Tetra FourVertex Real Chord15 Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 6200000
set_option maxRecDepth 32000
variable {a h x y u p q v d e t α β r : ℝ}

def unit (x : ℝ) := 0≤x ∧ x≤1
def crossing (a α β : ℝ) := a*β+(1-β)*α
def point (a h d e t α β r : ℝ) :=
  family a h (crossing a α β-r*d) (h*β-r*e) (r*t)
    (crossing a α β+(1-r)*d) (h*β+(1-r)*e) ((1-r)*t)

lemma centered (m : Cross a h x y u p q v) :
    reach a h ((v*x+u*p)/(u+v)) ((v*y+u*q)/(u+v)) := by
  let Q := family a h x y u p q v
  let A : Space := !₂[h,-a,0]
  let B : Space := !₂[h,1-a,0]
  have g (i : Vertex) (hi : i∈base) :
      (0≤⟪A,Q i⟫ ∧ ⟪A,Q i⟫≤h) ∧ (0≤⟪B,Q i⟫ ∧ ⟪B,Q i⟫≤h) ∧
      (0≤⟪Y,Q i⟫ ∧ ⟪Y,Q i⟫≤h) := by
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> norm_num [A,B,Y,Q,family,Shadow9.dot] <;>
      repeat' first | apply And.intro | linarith only [m.ph]
  have l := (Radon15.convex_coordinate m A h (fun i j => (g i j).1)).1
  have z := (Radon15.convex_coordinate m B h (fun i j => (g i j).2.1)).2
  have c := Radon15.convex_coordinate m Y h (fun i j => (g i j).2.2)
  simp [Shadow9.dot,family,A,B,Y] at l z c
  have pt := add_pos m.pu m.pv
  unfold reach
  split_ands <;> field_simp <;> linarith only [l,z,c.1,c.2]

lemma square (ph : 0<h) (w : reach a h x y) :
    ∃ α β, unit α ∧ unit β ∧ crossing a α β=x ∧ h*β=y := by
  let b := y/h
  have e : h*b=y := mul_div_cancel₀ y ph.ne'
  have bl : unit b := ⟨div_nonneg w.1 ph.le,(div_le_one ph).mpr w.2.1⟩
  have l : a*b≤x := by
    apply le_of_mul_le_mul_left _ ph
    linarith only [w.2.2.1,congrArg (fun z => a*z) e]
  have r : x≤1-(1-a)*b := by
    apply le_of_mul_le_mul_left _ ph
    linarith only [w.2.2.2,congrArg (fun z => (1-a)*z) e]
  rcases bl.2.eq_or_lt with eq|lt
  · refine ⟨0,b,⟨le_rfl,zero_le_one⟩,bl,?_,e⟩
    rw [eq] at l r ⊢
    unfold crossing;linarith
  have pn := sub_pos.mpr lt
  refine ⟨(x-a*b)/(1-b),b,⟨div_nonneg (sub_nonneg.mpr l) pn.le,
    (div_le_one pn).mpr (by linarith only [r])⟩,bl,?_,e⟩
  rw [crossing,mul_div_cancel₀ _ pn.ne'];ring

theorem product (m : Cross a h x y u p q v) :
    ∃ α β r, unit α ∧ unit β ∧ 0<r ∧ r<1 ∧
      point a h (p-x) (q-y) (u+v) α β r = family a h x y u p q v := by
  obtain ⟨a0,b0,l,k,z,w⟩ := square m.ph (centered m)
  have pt := add_pos m.pu m.pv
  refine ⟨a0,b0,u/(u+v),l,k,div_pos m.pu pt,(div_lt_one pt).mpr (by linarith only [m.pv]),?_⟩
  rw [point,z,w]
  congr 1 <;> field_simp <;> ring

structure Domain (a h d e t : ℝ) : Prop where
  pos : unit a
  altitude : 0<h ∧ h≤1
  l : a^2+h^2 ≤ 1
  b : (1-a)^2+h^2 ≤ 1
  dx : -8≤d ∧ d≤8
  dy : -8≤e ∧ e≤8
  total : 0<t ∧ t≤8

lemma insert (m : Domain a h d e t) (u : unit α) (v : unit β) (pr : 0<r) (hr : r<1) :
    Cross a h (crossing a α β-r*d) (h*β-r*e) (r*t)
      (crossing a α β+(1-r)*d) (h*β+(1-r)*e) ((1-r)*t) := by
  have g := m.altitude.1
  have pt := m.total.1
  have eq : r*t+(1-r)*t=t := by ring
  refine ⟨g,mul_pos pr pt,mul_pos (sub_pos.mpr hr) pt,m.pos,m.l,m.b,
    meeting g (by rw [eq];exact pt) ?_⟩
  rw [eq]
  have col (z w : ℝ) : ((1-r)*t*(z-r*w)+r*t*(z+(1-r)*w))/t=z := by
    field_simp;ring
  rw [col,col]
  unfold reach crossing
  have j := mul_nonneg g.le (sub_nonneg.mpr v.2)
  exact ⟨mul_nonneg g.le v.1,by linarith only [j],
    by linarith only [mul_nonneg j u.1],
    by linarith only [mul_nonneg j (sub_nonneg.mpr u.2)]⟩

#print axioms product
#print axioms insert
end Five.Grid16
