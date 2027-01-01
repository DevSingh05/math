import Mass24Width
/-! A more precise quadratic spread bound leaves a positive separation
at scale 1.007, including the boundary of the specified chamber. -/
noncomputable section
namespace Five.Mass24Limit
open Tetra FourVertex Real Oblique14 Tetra.Expansion Center24
open Center23 (unit normal projected)
open Panel13 (pay)
open scoped RealInnerProductSpace
set_option maxHeartbeats 8200000
set_option maxRecDepth 32000
variable {A B C D n : Space} {s : ℝ} {t : Plane} {W : Table}
variable {a h x y u p q v : ℝ}
lemma fine_regular {u v : ℝ} (a0 : |a-0.5|≤0.0001) (l : 0.86597≤h) (r : h≤0.86608) :
    0.74985*(u*u+v*v) ≤ Q 0 u (a*u+h*v) ∧
    Q 0 u (a*u+h*v) ≤ 0.75015*(u*u+v*v) := by
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) l 2) (sq_nonneg v)
  have hf := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0≤h) r 2) (sq_nonneg v)
  have hw := abs_le.mp a0
  have aa : (a-0.5)^2≤0.0001^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hw.1)]
  have mid := mul_le_mul_of_nonneg_right aa (sq_nonneg u)
  have width : |(a-0.5)*h|≤0.00008784 := by
    rw [abs_mul,abs_of_pos (by linarith : 0<h)]
    exact (mul_le_mul a0 r (by linarith) (by norm_num)).trans (by norm_num)
  have cross : |2*(a-0.5)*h*(u*v)|≤(0.0122*u)^2+(0.0072*v)^2 := by
    rw [show 2*(a-0.5)*h*(u*v)=(a-0.5)*h*(2*u*v) by ring,abs_mul]
    apply (mul_le_mul_of_nonneg_right width (abs_nonneg _)).trans
    rw [show (0.00008784 : ℝ)*|2*u*v|=|0.00008784*(2*u*v)| by
      rw [abs_mul (0.00008784:ℝ) (2*u*v),abs_of_pos (by norm_num : (0:ℝ)<0.00008784)]]
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (0.0122*u-0.0072*v),sq_nonneg (0.0122*u+0.0072*v)]
  unfold Q
  constructor <;> linarith only [he,hf,mid,abs_le.mp cross,sq_nonneg ((a-0.5)*u),
    sq_nonneg u,sq_nonneg v]

lemma fine_energy (m : Near a h x y u p q v) (nn : ⟪n,n⟫=1) (c : ℝ) :
    let f := dir (family a h x y u p q v) n c
    0.74985*(1-n 2*n 2) ≤ Q (f 0) (f 1) (f 2) ∧
    Q (f 0) (f 1) (f 2) ≤ 0.75015*(1-n 2*n 2) := by
  intro f
  have g := fine_regular (u:=n 0) (v:=n 1) m.axis m.low m.high
  rw [Shadow9.dot] at nn
  norm_num [f,dir,family,Shadow9.dot,Q]
  unfold Q at g
  constructor <;>linarith only [g,nn]

lemma fine_upper (m : Near a h x y u p q v) (ab : Ortho2 A B) {z : Plane} (q0 : unit z) :
    let f := score (family a h x y u p q v) A B z
    Q (f 0) (f 1) (f 2) ≤ 0.75015 := by
  have r := fine_energy m (normal ab q0) 0
  let Z := z.1 • A+z.2 • B
  simp only [dir,add_zero] at r
  simp only [score,Center23.linear]
  exact le_trans r.2 (by linarith only [sq_nonneg (Z 2)])

lemma fine_row (m : Near a h x y u p q v) (ab : Ortho2 A B) (cd : Ortho2 C D)
    (read : Reads W (family a h x y u p q v) A B C D s t)
    (large : 1.00693≤s) (k : Idx) : Row W k := by
  let P := family a h x y u p q v
  obtain ⟨z,l,b,q0,b0,u0,e⟩ := guide P A B k
  have size : b≤0.86612 := by
    have g := fine_upper m ab q0
    have g0 : b^2≤0.75015 := u0.symm.trans_le g
    nlinarith only [g0,sq_nonneg (b-0.86612)]
  have ps : 0<s := by linarith only [large]
  let H := b/s
  have pos : 0≤H := div_nonneg b0 ps.le
  have cap : H≤0.8602 := (div_le_iff₀ ps).mpr (by linarith only [large,size])
  let n := z.1 • C+z.2 • D
  let c := (pay z t-l)/s
  have id (i : Vertex) : dir P n c i=H*W.w i k := by
    have u := (read z i).trans (e W i)
    rw [Center23.linear] at u
    unfold dir c H n P
    field_simp
    linarith only [u]
  have band (i : Vertex) : 0≤dir P n c i ∧ dir P n c i≤0.8602 := by
    rw [id]
    exact ⟨mul_nonneg pos (W.pos _ _),(mul_le_mul_of_nonneg_left (ceiling W i k) pos).trans
      (by rw [mul_one];exact cap)⟩
  have n0 : ⟪n,n⟫=1 := normal cd q0
  obtain ⟨l1,l2⟩ := depth m n0 c band
  have g := (energy m n0 c).1
  refine ⟨H,n 2,pos,cap,l1,?_⟩
  dsimp only
  rw [←id 0,←id 1,←id 2]
  exact ⟨g,l2⟩
theorem triangle_bound (m : Near a h x y u p q v)
    (fit : projected (family a h x y u p q v) 0 1 2 s) : s<1.00693 := by
  by_contra! large
  obtain ⟨A,B,C,D,ab,cd,zfit⟩ := fit
  obtain ⟨t,W,read⟩ := table zfit
  obtain ⟨z,b,e⟩ := Center23.perp (C 2) (D 2)
  have y2 : (z.1 • C+z.2 • D) 2 = 0 := by simpa using e
  have lo := (fine_energy m (normal cd b) 0).1
  rw [y2] at lo
  simp only [dir,add_zero] at lo
  have eq : 0.74985≤Q (score (family a h x y u p q v) C D z 0)
      (score (family a h x y u p q v) C D z 1) (score (family a h x y u p q v) C D z 2) := by
    simpa only [score,Center23.linear,mul_zero,sub_zero,mul_one] using lo
  have cap := Center24.compare (fine_row m ab cd read large) read z
  have g := fine_upper m ab b
  have low := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.00693) large 2)
    eq (by norm_num) (sq_nonneg s)
  linarith only [low,cap,g]
#print axioms triangle_bound
end Five.Mass24Limit
