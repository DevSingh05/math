import Chord15Blend
/-! Project the two exterior poles parallel to their displacement in the
normal plane of the unit edge. The terms remaining after projection are
linear in each vertex, including on either transverse side of the triangle. -/
noncomputable section
namespace Five.Hunt15
open Tetra FourVertex Tetra.Expansion Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 4600000
set_option maxRecDepth 24000

def width (w : ℝ) (f : Vertex → ℝ) := ∀ i j, f i - f j ≤ w
def axis (d t l : ℝ) : Space := !₂[0,d/l,t/l]
def sweep (d t : ℝ) (P : Space) := t*P 1 - d*P 2
lemma gram {d t l : ℝ} (p : 0 < l) (e : d^2+t^2=l^2) :
    Ortho2 (axis d t l) F := by
  simp only [Ortho2,axis,F,Five.triple]
  refine ⟨?_,by norm_num,by ring⟩
  field_simp
  linarith only [e]

lemma coord {d t l : ℝ} (p : 0 < l) (P : Space) :
    l * ⟪axis t (-d) l, P⟫ = sweep d t P := by
  simp [axis,sweep,Shadow9.dot]
  field_simp
  ring

variable {a h x y u p q v l s w m : ℝ}

lemma use_pair (pos : 0<l) (sq : (q-y)^2+(u+v)^2=l^2) (ps : 0<s)
    (xwidth : width w (fun i => family a h x y u p q v i 0))
    (turn : width m (fun i =>
      sweep (q-y) (u+v) (family a h x y u p q v i) - (p-x)*family a h x y u p q v i 0))
    (room : s*(w+m) ≤ l) : Witness (family a h x y u p q v) s := by
  let Q := family a h x y u p q v
  let c := axis (q-y) (u+v) l
  let b := axis (u+v) (-(q-y)) l
  have host : Ortho2 c F := gram pos sq
  have move : Ortho2 F b := by
    have r : Ortho2 b F := gram pos (by rw [neg_sq,add_comm,sq])
    exact ⟨r.2.1,r.1,by rw [real_inner_comm,r.2.2]⟩
  have ab : shot c F (Q 4) - shot c F (Q 3) = (l,p-x) := by
    ext <;> simp [Q,c,F,axis,shot,family,Shadow9.dot]
    field_simp
    linarith only [sq]
  have de : shot c F (Q 1)-shot c F (Q 0) = (0,1) := by
    have zero : Q 0 = 0 := by ext i;fin_cases i <;> simp [Q,family]
    rw [show Q 1 = F from rfl,zero]
    simp only [shot,host.2.1,host.2.2,inner_zero_right,Prod.mk_sub_mk,sub_zero]
  refine Chord15.budget host move 3 4 0 1 pos (by norm_num : (0:ℝ)<1) ps ab de
    (r:=s*w/l) ?_ ?_
  · intro i j
    rw [div_mul_cancel₀ _ pos.ne']
    simpa [F,Shadow9.dot,Q] using mul_le_mul_of_nonneg_left (xwidth i j) ps.le
  intro i j
  rw [mul_one,sub_mul (1:ℝ),one_mul,div_mul_cancel₀ _ pos.ne']
  have f (k) : ⟪F,Q k⟫ = Q k 0 := by simp [F,Shadow9.dot]
  rw [f,f,show b=axis (u+v) (-(q-y)) l from rfl,coord pos,coord pos]
  apply (mul_le_mul_of_nonneg_left (turn i j) ps.le).trans
  linarith only [room]

lemma difference {z X Y W : ℝ} (x : X-Y≤W) (y : Y-X≤W) :
    z*X-z*Y ≤ |z| *W := by
  rcases le_total 0 z with e|e
  · rw [abs_of_nonneg e];linarith only [mul_le_mul_of_nonneg_left x e]
  rw [abs_of_nonpos e]
  linarith only [mul_le_mul_of_nonneg_left y (neg_nonneg.mpr e)]

theorem estimate (ph : 0<h) (pu : 0<u) (pv : 0<v) (ps : 0<s)
    (xwidth : width w (fun i => family a h x y u p q v i 0))
    (cross : 0 ≤ v*y+u*q ∧ v*y+u*q ≤ h*(u+v))
    (room : s*((1+|p-x|)*w+h*(u+v)) ≤ Real.sqrt ((q-y)^2+(u+v)^2)) :
    s ≤ number (hull (family a h x y u p q v)) := by
  let Q := family a h x y u p q v
  have z := add_pos pu pv
  have pos : 0 < Real.sqrt ((q-y)^2+(u+v)^2) := by positivity
  have sq := Real.sq_sqrt (show 0 ≤ (q-y)^2+(u+v)^2 by positivity)
  have band (i) : 0 ≤ sweep (q-y) (u+v) (Q i) ∧ sweep (q-y) (u+v) (Q i) ≤ h*(u+v) := by
    fin_cases i <;> norm_num [Q,family,sweep] <;>
      first | linarith only [cross,mul_pos ph z] | (constructor <;> linarith only [cross,mul_pos ph z])
  refine Five.lower (full ph pu) ps
    (use_pair pos sq.symm ps xwidth (m:=h*(u+v)+|p-x| *w) ?_ ?_)
  · intro i j
    have d := difference (z:=p-x) (xwidth j i) (xwidth i j)
    unfold Q at band
    linarith only [d,band i,band j]
  linarith only [room]
#print axioms estimate
end Five.Hunt15
