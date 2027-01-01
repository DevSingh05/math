import Radon15Cross
import Strip15
/-! Every five-vertex exception has this triangle-and-poles form.
The two pole feet need not belong to the triangle. -/
noncomputable section
namespace Five.Radon15
open Tetra FourVertex Meter Chord15 Radon5 Real Oblique14 Polar
open scoped RealInnerProductSpace
set_option maxHeartbeats 5300000
set_option maxRecDepth 33000
variable {P : Solid} {r : Radon5.Data} {a h : ℝ}

lemma display (g : Mark P r) (o : P 0=O) (b : P 1=A)
    (c : P 2= !₂[a,h,0]) (p : 0<h) (l : a^2+h^2≤1) (z : (1-a)^2+h^2≤1)
    (d : P 3 2<0 ∧ 0<P 4 2) :
    ∃ x y u v w t, Cross a h x y u v w t ∧ family a h x y u v w t=P := by
  let Q := family a h (P 3 0) (P 3 1) (-(P 3 2)) (P 4 0) (P 4 1) (P 4 2)
  have e : Q=P := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [Q,family,o,b,c,O,A]
  have ca : 0≤a ∧ a≤1 := by
    constructor <;> nlinarith only [l,z,sq_nonneg h,sq_nonneg a,sq_nonneg (a-1)]
  exact ⟨_,_,_,_,_,_,⟨p,neg_pos.mpr d.1,d.2,ca,l,z,
    show Meets Q by rw [e];exact meets g⟩,e⟩

theorem normal_form (f : Full P) (e : Passage5.Extreme P) :
    ∃ a h x y u p q v, Cross a h x y u p q v ∧
      number (hull (family a h x y u p q v))=number (hull P) := by
  obtain ⟨W,s,b,t,o,k,l,r,eq⟩ := marked_base f e
  let h := √(rad (W 2))
  let a := W 2 0
  have y : h^2=rad (W 2) := sq_sqrt (by unfold rad;positivity)
  let C : Space := !₂[a,h,0]
  have g : rad C=rad (W 2) := by
    change h^2+(0:ℝ)^2=_
    rw [y];ring
  have co : dist (W 2) O=dist C O := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [d0,d0,g];rfl
  have ca : dist (W 2) A=dist C A := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [d1,d1,g];rfl
  have l1 : a^2+h^2≤1 := by
    have n := pow_le_pow_left₀ dist_nonneg l 2
    rw [d0,one_pow,←y] at n;exact n
  have l2 : (1-a)^2+h^2≤1 := by
    have n := pow_le_pow_left₀ dist_nonneg r 2
    rw [d1,one_pow,←y] at n;unfold a;linarith only [n]
  obtain ⟨F,z,j,k2⟩ := carry O A (W 2) O A C rfl co ca
  let Q : Solid := fun i => F (W i)
  have fQ : Full Q := by simpa [Q] using full_move t F zero_lt_one
  have gQ : Mark Q s := by simpa [Q] using move b F 1
  have eQ : number (hull Q)=number (hull P) := by
    simpa [Q] using (Move.rebase F (by norm_num : (1:ℝ)≠0) W).trans eq
  have oo : Q 0=O := by unfold Q;rw [o,z]
  have aa : Q 1=A := by unfold Q;rw [k,j]
  have cc : Q 2= !₂[a,h,0] := k2
  have ph := positive gQ fQ oo aa cc (sqrt_nonneg _)
  rcases opposed gQ fQ oo aa cc with d|d
  · obtain ⟨x,y,u,v,w,t,m,E⟩ := display gQ oo aa cc ph l1 l2 d
    exact ⟨_,_,_,_,_,_,_,_,m,by rw [E,eQ]⟩
  let V : Solid := fun i => Zone.flipZ (Q i)
  have gV : Mark V s := by simpa [V] using move gQ Zone.flipZ 1
  have eV : number (hull V)=number (hull P) := by
    simpa [V] using (Move.rebase Zone.flipZ (by norm_num : (1:ℝ)≠0) Q).trans eQ
  have oV : V 0=O := by simp [V,oo,Zone.flipZ_at,O]
  have aV : V 1=A := by simp [V,aa,Zone.flipZ_at,A]
  have cV : V 2= !₂[a,h,0] := by simp [V,cc,Zone.flipZ_at]
  have dV : V 3 2<0 ∧ 0<V 4 2 := by simp [V,Zone.flipZ_at,d.1,d.2]
  obtain ⟨x,y,u,v,w,t,m,E⟩ := display gV oV aV cV ph l1 l2 dV
  exact ⟨_,_,_,_,_,_,_,_,m,by rw [E,eV]⟩
#print axioms normal_form
end Five.Radon15
