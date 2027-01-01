import Radon15Base
/-! With two positive coefficients on the poles, their open segment
intersects the closed equator. Its boundary is allowed. -/
noncomputable section
namespace Five.Radon15
open Tetra FourVertex Meter Chord15 Radon5 Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 4800000
set_option maxRecDepth 30000
variable {P : Solid} {r : Radon5.Data} {a h : ℝ}

lemma pierce (g : Mark P r) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ P 3+t • (P 4-P 3) ∈ convexHull ℝ (P '' (↑base : Set Vertex)) := by
  let d := r 3 + r 4
  have pd : 0<d := add_pos g.first g.last
  have eq := g.mass
  have pt := g.disp
  rw [Fin.sum_univ_five] at eq pt
  refine ⟨r 4/d,div_pos g.last pd,(div_lt_one pd).mpr (by unfold d;linarith only [g.first]),?_⟩
  let z : Fin 3 → Space := ![P 0,P 1,P 2]
  let w : Fin 3 → ℝ := ![-r 0/d,-r 1/d,-r 2/d]
  have nn : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact div_nonneg (neg_nonneg.mpr (g.rest 0 (by decide) (by decide))) pd.le
    · exact div_nonneg (neg_nonneg.mpr (g.rest 1 (by decide) (by decide))) pd.le
    · exact div_nonneg (neg_nonneg.mpr (g.rest 2 (by decide) (by decide))) pd.le
  have total : ∑ i, w i=1 := by
    simp [w,Fin.sum_univ_three]
    field_simp
    unfold d;linarith only [eq]
  have ident : P 3+(r 4/d) • (P 4-P 3) = ∑ i,w i • z i := by
    ext i
    have t := congrArg (fun v : Space => v i) pt
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PiLp.zero_apply] at t
    simp [w,z,Fin.sum_univ_three]
    field_simp
    unfold d;linarith only [t]
  rw [ident]
  apply (convex_convexHull ℝ _).sum_mem nn total
  intro i _
  apply subset_convexHull
  fin_cases i
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩

lemma meets (g : Mark P r) : Meets P := by
  obtain ⟨t,_,_,e⟩ := pierce g
  exact ⟨t,e⟩

lemma opposed (g : Mark P r) (f : Full P) (o : P 0=O) (b : P 1=A)
    (c : P 2= !₂[a,h,0]) :
    (P 3 2 < 0 ∧ 0<P 4 2) ∨ (P 4 2 < 0 ∧ 0<P 3 2) := by
  have eq := g.disp
  rw [Fin.sum_univ_five] at eq
  have t := congrArg (fun v : Space => v 2) eq
  simp [o,b,c,O,A] at t
  have z : P 3 2 ≠ 0 := by
    intro k
    have l : P 4 2=0 := by
      rw [k,mul_zero,zero_add] at t
      exact (mul_eq_zero.mp t).resolve_left g.last.ne'
    let u : Space := !₂[0,0,1]
    have e (i : Vertex) : ⟪u,P i⟫=0 := by
      fin_cases i <;> simp [o,b,c,O,A,k,l,u,Shadow9.dot]
    exact nonflat f (show ⟪u,u⟫=1 by rw [Shadow9.dot];norm_num [u]) (by intro i j;rw [e,e];norm_num)
  rcases lt_or_gt_of_ne z with n|p
  · left;refine ⟨n,?_⟩
    by_contra! m
    linarith only [t,mul_neg_of_pos_of_neg g.first n,mul_nonpos_of_nonneg_of_nonpos g.last.le m]
  right;refine ⟨?_,p⟩
  by_contra! m
  linarith only [t,mul_pos g.first p,mul_nonneg g.last.le m]

lemma positive (g : Mark P r) (f : Full P) (o : P 0=O) (b : P 1=A)
    (c : P 2= !₂[a,h,0]) (p : 0≤h) : 0<h := by
  have t := opposed g f o b c
  have ne : P 4≠P 3 := by intro z;rw [z] at t;rcases t with k|k <;> linarith
  obtain ⟨n,w,ax⟩ := Chord15.axis (dist_pos.mpr ne)
  obtain ⟨s,v,_,q⟩ := Broad13.turn n w
  by_contra! fail
  have y := le_antisymm fail p
  apply nonflat f q.1
  apply lift_span (meets g) ax q.2.2
  have e (i : Vertex) (hi : i ∈ base) : ⟪(!₂[0,s,v]:Space),P i⟫=0 := by
    simp only [base,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [o,b,c,O,A,y,Shadow9.dot]
  intro i hi j hj
  rw [e i hi,e j hj];norm_num
#print axioms positive
#print axioms pierce
end Five.Radon15
