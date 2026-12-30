import Oblique14All
/-! Complementary fits for small or intermediate height sums,
with unrelated positions of the two feet. -/
noncomputable section
namespace Five.Oblique14
open Tetra Tetra.Expansion FourVertex Real EndView
open scoped RealInnerProductSpace
set_option maxHeartbeats 4500000
set_option maxRecDepth 31000
variable {a h x y u p q v : ℝ}
def Y : Space := !₂[0,1,0]

lemma price {a b m n : ℝ} {U V : Val}
    (pt : 0 ≤ a ∧ a ≤ 1) (pb : 0<b) (pm : 0<m) (pn : 0<n)
    (mx : ∀ i j, U i-U j ≤ m) (ny : ∀ i j, V i-V j ≤ n) :
    clears a b (1/(m+n/b)) U V := by
  intro i j k
  rw [one_div,inv_mul_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ pb.ne']
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left (mx j i) pb.le,
    mul_le_mul_of_nonneg_left (ny i k) pt.1,
    mul_le_mul_of_nonneg_left (ny j k) (sub_nonneg.mpr pt.2)]

lemma place_bounds {t z : ℝ} (l : 0 ≤ a ∧ a ≤ 1) (ph : 0<h) (g : reach a h t z) :
    0 ≤ t ∧ t ≤ 1 := by
  refine ⟨le_of_mul_le_mul_left ?_ ph,le_of_mul_le_mul_left ?_ ph⟩
  · rw [mul_zero];exact (mul_nonneg l.1 g.1).trans g.2.2.1
  rw [mul_one]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr l.2) g.1)) g.2.2.2

theorem spans (m : Admissible a h x y u p q v) :
    1/(h+(u+v)/h) ≤ number (hull (family a h x y u p q v)) ∧
    1/(u+v+h/max u v) ≤ number (hull (family a h x y u p q v)) := by
  let Q := family a h x y u p q v
  have f : Meter.Full Q := full m.altitude m.ph
  have ph := m.altitude
  have pz := add_pos m.ph m.pv
  have b : 0<max u v := lt_max_of_lt_left m.ph
  have r (i : Vertex) : (0 ≤ Q i 1 ∧ Q i 1 ≤ h) ∧ (-u ≤ Q i 2 ∧ Q i 2 ≤ v) := by
    fin_cases i <;> norm_num [Q,family] <;>
      repeat' first | apply And.intro | linarith only [m.altitude,m.ph,m.pv,m.lower.1,m.lower.2.1,m.upper.1,m.upper.2.1]
  have hy (i j : Vertex) : Q i 1-Q j 1 ≤ h := by linarith only [r i,r j]
  have hz (i j : Vertex) : Q i 2-Q j 2 ≤ u+v := by linarith only [r i,r j]
  have g : Ortho2 Y (G 1) := by simp only [Y,G,Ortho2,Five.triple];norm_num
  have gt : Ortho2 (G 1) Y := ⟨g.2.1,g.1,by rw [real_inner_comm,g.2.2]⟩
  have l (n : Space) (t : Ortho2 F n) : ((0,0):Plane) ∈ panel Q F n ∧
      ((1,0):Plane) ∈ panel Q F n := by
    have eq : Q 1=F := rfl
    have e : Q 0=0 := by ext i;fin_cases i <;> simp [Q,family]
    have k : ⟪n,F⟫=0 := by rw [real_inner_comm,t.2.2]
    exact ⟨by simpa [e,shot] using (Five.corner (P:=Q) (a:=F) (b:=n) 0),
      by simpa only [eq,shot,t.1,k] using (Five.corner (P:=Q) (a:=F) (b:=n) 1)⟩
  constructor
  · have t : Ortho2 F Y := by simp only [F,Y,Ortho2,Five.triple];norm_num
    have o : (a,h) ∈ panel Q F Y := by
      simpa [F,Y,shot,Q,family,Five.triple] using (Five.corner (P:=Q) (a:=F) (b:=Y) 2)
    refine Five.lower f (by positivity)
      (apply_shift t g (l Y t).1 (l Y t).2 o ph ?_ (price m.base ph ph pz hy hz))
    intro i;simp [shot,Y,G,Shadow9.dot]
  obtain ⟨e,z,se,w,s⟩ : ∃ e z : ℝ, e^2=1 ∧ (0≤z ∧ z≤1) ∧ (z,max u v) ∈ panel Q F (G e) := by
    rcases le_total u v with k|k
    · refine ⟨1,p,by norm_num,place_bounds m.base m.altitude m.upper,?_⟩
      simpa [Q,F,G,family,shot,Five.triple,max_eq_right k] using (Five.corner (P:=Q) (a:=F) (b:=G 1) 4)
    refine ⟨-1,x,by norm_num,place_bounds m.base m.altitude m.lower,?_⟩
    simpa [Q,F,G,family,shot,Five.triple,max_eq_left k] using (Five.corner (P:=Q) (a:=F) (b:=G (-1)) 3)
  have t : Ortho2 F (G e) := by simp only [F,G,Ortho2,Five.triple];norm_num [←sq,se]
  refine Five.lower f (by positivity)
    (apply_shift t gt (l _ t).1 (l _ t).2 s b ?_ (price w b pz ph hz hy))
  intro i;simp [shot,Y,G,Shadow9.dot]

theorem low (m : Admissible a h x y u p q v) (shallow : u+v ≤ h/8) :
    1.008 ≤ number (hull (family a h x y u p q v)) := by
  have b : h ≤ 0.8661 := by nlinarith only [m.left,m.right,sq_nonneg (a-1/2)]
  have ph := m.altitude
  have k : (u+v)/h ≤ 1/8 := (div_le_iff₀ ph).mpr (by linarith)
  have z := add_pos m.ph m.pv
  exact le_trans ((le_div_iff₀ (by positivity : 0<h+(u+v)/h)).mpr
    (by linarith only [k,b])) (spans m).1

theorem intermediate (m : Admissible a h x y u p q v) (ht : h ≤ 0.10)
    (l : 0.30 ≤ u+v) (k : u+v ≤ 0.70) :
    1.01 ≤ number (hull (family a h x y u p q v)) := by
  have b : 0<max u v := lt_max_of_lt_left m.ph
  have z : u+v ≤ 2*max u v := by linarith only [le_max_left u v,le_max_right u v]
  have r := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr k)
  have p : 0 ≤ 1-1.01*(u+v) := by linarith only [k]
  have t := mul_le_mul_of_nonneg_right z p
  have s := add_pos m.ph m.pv
  have ph := m.altitude
  apply le_trans _ (spans m).2
  rw [le_div_iff₀ (by positivity),mul_add,←mul_div_assoc]
  rw [←le_sub_iff_add_le',div_le_iff₀ b]
  linarith only [r,t,k,ht]

#print axioms low
#print axioms intermediate
#print axioms spans
end Five.Oblique14
