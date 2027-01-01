import Chord15Area
/-! The diameter of the projected equatorial triangle is at least
the smallest altitude of the original triangle. -/
noncomputable section
namespace Five.Chord15
open Tetra FourVertex Tetra.Expansion Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 27000
variable {a h r t x y p q u v L Z : ℝ} {n c w : Space} {i j : Vertex}

lemma acute (ph : 0<h) (pr : 0≤r) (pt : 0≤t) (pa : 0≤a)
    (disk : (1-a)^2+h^2≤1) (unit : r^2+t^2=1) (tiny : r<h) :
    h ≤ a*r+h*t := by
  have yy : 1-a≤t := by nlinarith only [disk,unit,pt,tiny,pr]
  have f : h*r ≤ a*(1+t) := by nlinarith only [tiny,ph,disk,mul_le_mul_of_nonneg_left yy pa]
  have e := mul_le_mul_of_nonneg_right f pr
  apply le_of_mul_le_mul_right _ (show 0<1+t by linarith)
  linarith only [e,congrArg (fun x => h*x) unit]

lemma any_angle (ph : 0<h) (ca : 0≤a ∧ a≤1)
    (l : a^2+h^2≤1) (b : (1-a)^2+h^2≤1)
    (unit : r^2+t^2=1) (edge : |r|≤L)
    (left : |a*r+h*t|≤L) (right : |(a-1)*r+h*t|≤L) : h≤L := by
  rcases le_or_gt h |r| with g|g
  · exact g.trans edge
  have m : |r|^2+|t|^2=1 := by rw [sq_abs,sq_abs,unit]
  have f := acute ph (abs_nonneg r) (abs_nonneg t) ca.1 b m g
  have z := acute ph (abs_nonneg r) (abs_nonneg t) (sub_nonneg.mpr ca.2)
    (by linarith only [l]) m g
  rcases le_total 0 r with rp|rn <;> rcases le_total 0 t with tp|tn
  · rw [abs_of_nonneg rp,abs_of_nonneg tp] at f
    linarith only [f,(abs_le.mp left).2]
  · rw [abs_of_nonneg rp,abs_of_nonpos tn] at z
    linarith only [z,(abs_le.mp right).1]
  · rw [abs_of_nonpos rn,abs_of_nonneg tp] at z
    linarith only [z,(abs_le.mp right).2]
  · rw [abs_of_nonpos rn,abs_of_nonpos tn] at f
    linarith only [f,(abs_le.mp left).1]

lemma along (n : Space) : ∃ r t : ℝ, r^2+t^2=1 ∧ ⟪(!₂[r,t,0]:Space),n⟫=0 := by
  by_cases h : n 0^2+n 1^2=0
  · refine ⟨1,0,by norm_num,?_⟩
    have g : n 0=0 := by nlinarith only [h,sq_nonneg (n 1)]
    simp [Shadow9.dot,g]
  let d := √(n 0^2+n 1^2)
  have hd : 0<d := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h))
  refine ⟨n 1/d,-n 0/d,?_,?_⟩
  · rw [div_pow,div_pow,neg_sq,←add_div,div_eq_iff (by positivity),one_mul]
    rw [show d^2=n 0^2+n 1^2 from Real.sq_sqrt (by positivity),add_comm]
  simp [Shadow9.dot]
  ring

theorem min_alt (f : Frame (family a h x y u p q v) n c w i j L Z)
    (ph : 0<h) (ca : 0≤a ∧ a≤1)
    (l : a^2+h^2≤1) (b : (1-a)^2+h^2≤1) : h ≤ L := by
  obtain ⟨r,t,un,ort⟩ := along n
  let d : Space := !₂[r,t,0]
  let Q := family a h x y u p q v
  have ud : ‖d‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←real_inner_self_eq_norm_sq,show d=_ from rfl,Five.triple];linarith only [un]
  have e (k : Vertex) (hk : k∈base) (m : Vertex) (hm : m∈base) :
      |⟪d,Q k-Q m⟫| ≤ L := by
    rw [←evaluate ort]
    exact (abs_real_inner_le_norm _ _).trans (by rw [ud,one_mul];exact f.major m hm k hk)
  apply any_angle ph ca l b un
  · simpa [d,Q,Shadow9.dot,family] using e 1 (by decide) 0 (by decide)
  · simpa [d,Q,Shadow9.dot,family,mul_comm] using e 2 (by decide) 0 (by decide)
  · simpa [d,Q,Shadow9.dot,family,mul_comm] using e 2 (by decide) 1 (by decide)
#print axioms min_alt
end Five.Chord15
