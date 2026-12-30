import Passage18
/-! Compare the triangle seen down the pole line with any three
points of the original hull. The target points need not be vertices. -/
noncomputable section
namespace Five.Lift19
open Tetra FourVertex Tetra.Expansion Real Chord15 Oblique14
open Gram18 (Tri Order edge dot image lengths basepoint axis ray project send good)
open Grid16 (length2)
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000
set_option maxRecDepth 36000

abbrev Target := Fin 3 → Space
def sides (W : Target) := lengths (W 1-W 0) (W 2-W 0)
def source (a h d e t : ℝ) := image (edge a h) (dot a h d e) (length2 d e t)
def difference (a h d e t k : ℝ) (Y : Tri) : Tri :=
  fun i => length2 d e t * Y i - k*source a h d e t i

def opens (P : Solid) (s : ℝ) := ∃ (r : ℝ) (c f : Space), s<r ∧
    Add18.fits P r c f ∧ ⟪c,P 4-P 3⟫=0 ∧ ⟪f,P 4-P 3⟫=0

variable {a h d e t k s x y u p q v : ℝ}

lemma source_eq (a h d e : ℝ) (pt : 0<t) (i : Fin 3) :
    source a h d e t i = length2 d e t *
      lengths (project d e t F) (project d e t (ray a h)) i := by
  have b := Gram18.marked (a:=a) (h:=h) (d:=d) (e:=e) pt
  fin_cases i
  · exact b.2.2.symm
  · exact b.2.1.symm
  exact b.1.symm

def poly (z : Tri) (x y : ℝ) := z 2*x^2 + (z 2+z 1-z 0)*x*y+z 1*y^2
lemma evaluate (W : Target) (pt : 0<t) (x y : ℝ) :
    poly (difference a h d e t k (sides W)) x y =
    length2 d e t*(‖x • (W 1-W 0)+y • (W 2-W 0)‖^2-
      k*‖x • project d e t F+y • project d e t (ray a h)‖^2) := by
  unfold poly difference sides
  rw [source_eq a h d e pt,source_eq a h d e pt,source_eq a h d e pt,
    Gram18.span,Gram18.span]
  norm_num [Gram18.lengths]
  ring

lemma inside (m : Cross a h x y u p q v) {W : Target}
    (w : ∀ i, W i ∈ hull (family a h x y u p q v)) :
    let P := family a h x y u p q v
    let M := send a h (p-x) (q-y) (u+v) (W 1-W 0) (W 2-W 0)
    ∀ i, M (P i)+W 0 ∈ hull P := by
  intro P M
  apply Gram18.extend_map m.meet
  · have z : P 4-P 3=axis (p-x) (q-y) (u+v) := Tilt18.pole_eq _ _ _ _ _ _ _ _
    rw [z];exact Gram18.kernel _ _ _ _ (add_pos m.pu m.pv) _ _
  intro i hi
  simp only [base,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · have o : P 0=0 := by ext j;fin_cases j <;> rfl
    change M (P 0)+W 0 ∈ hull P
    rw [o,map_zero,zero_add];exact w 0
  · change M F+W 0 ∈ hull P
    rw [show M F=W 1-W 0 from Gram18.mark _ _ _ _ _ _ _,sub_add_cancel];exact w 1
  change M (ray a h)+W 0 ∈ hull P
  rw [show M (ray a h)=W 2-W 0 from Gram18.last _ _ _ _ m.ph _ _,sub_add_cancel];exact w 2

theorem expand (m : Cross a h x y u p q v) {W : Target} (ps : 0<s)
    (w : ∀ i, W i ∈ hull (family a h x y u p q v))
    (g : good (difference a h (p-x) (q-y) (u+v) (s^2) (sides W))) :
    opens (family a h x y u p q v) s := by
  let P := family a h x y u p q v
  let X := project (p-x) (q-y) (u+v) F
  let Y := project (p-x) (q-y) (u+v) (ray a h)
  let M := send a h (p-x) (q-y) (u+v) (W 1-W 0) (W 2-W 0)
  have pt := add_pos m.pu m.pv
  have z : M (axis (p-x) (q-y) (u+v))=0 := Gram18.kernel _ _ _ _ pt _ _
  have dip (i j : ℝ) (ne : i≠0 ∨ j≠0) : s^2*‖i • X+j • Y‖^2<‖M (i • X+j • Y)‖^2 := by
    have p1 : M X=W 1-W 0 := (Gram18.projection M z _).trans (Gram18.mark _ _ _ _ _ _ _)
    have p2 : M Y=W 2-W 0 := (Gram18.projection M z _).trans (Gram18.last _ _ _ _ m.ph _ _)
    have zeta : 0 < poly (difference a h (p-x) (q-y) (u+v) (s^2) (sides W)) i j :=
      Gram18.positive g ne
    rw [evaluate W pt] at zeta
    rw [map_add,map_smul,map_smul,p1,p2]
    exact sub_pos.mp (pos_of_mul_pos_right zeta (by unfold length2;positivity))
  obtain ⟨r,A,B,C,D,t0,hA,hC,eq1,eq2⟩ := frames M X Y _ (sq_pos_of_pos ps) dip
  rw [Real.sqrt_sq ps.le] at t0
  have e : M (P 4-P 3)=0 := by
    rw [show P 4-P 3 = axis (p-x) (q-y) (u+v) from Tilt18.pole_eq _ _ _ _ _ _ _ _]
    exact z
  have o : 0<r := ps.trans t0
  refine ⟨r,C,D,t0,⟨hC,A,B,shot A B (W 0),hA,?_⟩,?_,?_⟩
  · intro i
    have f : r • shot C D (P i)+shot A B (W 0)=shot A B (M (P i)+W 0) := by
      ext <;> simp only [shot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul,inner_add_right,eq1,eq2]
    rw [f];exact Swivel.shot_hull P A B _ (inside m w i)
  · have f := eq1 (P 4-P 3)
    rw [e,inner_zero_right] at f
    exact (mul_eq_zero.mp f).resolve_left o.ne'
  have f := eq2 (P 4-P 3)
  rw [e,inner_zero_right] at f
  exact (mul_eq_zero.mp f).resolve_left o.ne'

theorem lower {P : Solid} (m : Meter.Full P) (ps : 0<s) (w : opens P s) :
    s < number (hull P) := by
  obtain ⟨r,c,d,z,⟨h,a,b,t,p,f⟩,_,_⟩ := w
  exact z.trans_le (Five.lower m (ps.trans z) ⟨a,b,c,d,t,p,h,f⟩)
#print axioms expand
#print axioms lower
end Five.Lift19
