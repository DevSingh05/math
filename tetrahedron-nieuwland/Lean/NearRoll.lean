import NearTilt

noncomputable section
namespace NearGeom
open Real Tetra
set_option maxHeartbeats 2500000

/-- Algebraic choice on the upper semicircle. -/
theorem findroll {P Q K : ℝ}
    (hP : |P| ≤ 0.0484) (hQ : |P+Q| ≤ 0.0484) (hK : 0.322 ≤ K) :
    ∃ b c : ℝ, P+Q*c-K*b=0 ∧ b^2+c^2=1 ∧ 0.988 ≤ c ∧ |b| ≤ 0.151 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hP
  obtain ⟨hl',hu'⟩ := abs_le.mp hQ
  let L := K^2+Q^2
  have h0 : 0 < L := by unfold L; nlinarith only [hK,sq_nonneg Q]
  have h1 : 0 ≤ L-P^2 := by
    have hpp : P^2 ≤ 0.0484^2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hP
    unfold L
    nlinarith only [hpp,hK,sq_nonneg Q]
  let T := √(L-P^2)
  let b := (P*K+Q*T)/L
  let c := (K*T-P*Q)/L
  have bb : b*L=P*K+Q*T := div_mul_cancel₀ _ h0.ne'
  have cc : c*L=K*T-P*Q := div_mul_cancel₀ _ h0.ne'
  obtain ⟨bal,circ,hc,hb,hb'⟩ := Near.smallRoll P Q K T b c
    (by linarith only [hK]) (by linarith only [hl]) (by linarith only [hu])
    (by linarith only [hl']) (by linarith only [hu']) (Real.sqrt_nonneg _)
    (Real.sq_sqrt h1) bb cc
  exact ⟨b,c,bal,circ,by linarith only [hc],abs_le.mpr ⟨by linarith only [hb],by linarith only [hb']⟩⟩

theorem alignedDiff {P j B v : ℝ} (p : |P| ≤ 0.04127)
    (g : 0 ≤ j*P) (u : |j| ≤ 0.02)
    (hb : 0 < B) (hb' : B ≤ 1.23) (hv : 0 < v) (hv' : v ≤ 0.722) :
    |P-2*j*B*v| ≤ 0.04127 := by
  have h : |2*j*B*v| ≤ 0.04127 := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hb,abs_of_pos hv,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (2:ℝ)*0.02*1.23*0.722 := by gcongr
      _ ≤ _ := by norm_num
  have z : 0 ≤ P*(2*j*B*v) := by
    have f := mul_nonneg (mul_nonneg g hb.le) hv.le
    linarith only [f]
  rw [abs_le] at p h ⊢
  rcases mul_nonneg_iff.mp z with u|u <;> constructor <;> linarith only [p,h,u]

structure Roll (a j : ℝ) (x : Layout) (z B b c : ℝ) : Prop where
  circle : b^2+c^2 = 1
  low : 0.988 ≤ c
  small : |b| ≤ 0.151
  balance : (x.u+x.r)/a+(2*(z/a)*x.o-2*j*B*x.v)*c -
    (B*(x.w/2-2*j*x.o)-2*(z/a)*x.v)*b=0

theorem getRoll {a h j z R s B : ℝ} {x : Layout}
    (ha : 0.98 ≤ a) (hj : |j| ≤ 1-a) (hx : Uniform a x)
    (ht : Tilt a h x z R s B) (aligned : 0 ≤ j*(x.u+x.r)) :
    ∃ b c : ℝ, Roll a j x z B b c := by
  have a0 : 0 < a := by linarith
  have j0 : |j| ≤ 0.02 := by linarith only [hj,ha]
  have o0 : |x.o| ≤ 0.0206 := by linarith only [hx.o,ha]
  have z0 : 0 < z := by linarith only [ht.z0]
  have zb : 0 < z/a := div_pos z0 a0
  have v0 : 0 < x.v := by linarith only [hx.v0]
  have B0 : 0 < B := by linarith only [ht.B0]
  have hP : |(x.u+x.r)/a| ≤ 0.04127 := by
    rw [abs_div,abs_of_pos a0,div_le_iff₀ a0]
    linarith only [abs_add_le x.u x.r,hx.u,hx.r,ha]
  have hq : |2*(z/a)*x.o| ≤ 0.007087 := by
    rw [abs_mul,abs_of_pos (show 0 < 2*(z/a) by positivity)]
    calc
      _ ≤ (2:ℝ)*0.172*0.0206 := by have := ht.z1; gcongr
      _ ≤ _ := by norm_num
  have hjp : 0 ≤ j*((x.u+x.r)/a) := by
    rw [← mul_div_assoc]
    exact div_nonneg aligned a0.le
  have hd := alignedDiff hP hjp j0 B0 ht.B1 v0 hx.v1
  have Q : |(x.u+x.r)/a+(2*(z/a)*x.o-2*j*B*x.v)| ≤ 0.0484 := by
    rw [show (x.u+x.r)/a+(2*(z/a)*x.o-2*j*B*x.v) =
        ((x.u+x.r)/a-2*j*B*x.v)+2*(z/a)*x.o by ring]
    exact (abs_add_le _ _).trans (by linarith only [hq,hd])
  have ho : |j*x.o| ≤ 0.02*0.0206 := by rw [abs_mul]; gcongr
  have hk : 0.48817 ≤ x.w/2-2*j*x.o := by linarith only [hx.w0,abs_le.mp ho]
  have hkv : 2*(z/a)*x.v ≤ 2*0.172*0.722 := by
    have := ht.z1
    have := hx.v1
    gcongr
  have K : 0.322 ≤ B*(x.w/2-2*j*x.o)-2*(z/a)*x.v := by
    have h := mul_le_mul ht.B0 hk (by norm_num) B0.le
    linarith only [h,hkv]
  obtain ⟨b,c,e,circ,lo,sm⟩ := findroll (hP.trans (by norm_num)) Q K
  exact ⟨b,c,circ,lo,sm,e⟩

/-- Nonnegativity of the projected heights. -/
theorem high {a j z B b c : ℝ} {x : Layout} (ha : 0.98 ≤ a)
    (hx : Uniform a x) (hr : Roll a j x z B b c) :
    0 ≤ c*x.v-b*(x.o-x.w/2) ∧ 0 ≤ c*x.v-b*(x.o+x.w/2) := by
  have h0 := mul_le_mul hr.low hx.v0 (by norm_num) (show 0 ≤ c by linarith only [hr.low])
  have ho := abs_le.mp hx.o
  have upper : ∀ y : ℝ, |y| ≤ 0.521 → 0 ≤ c*x.v-b*y := by
    intro y hy
    have hb : |b*y| ≤ 0.151*0.521 := by rw [abs_mul]; exact mul_le_mul hr.small hy (abs_nonneg _) (by norm_num)
    linarith only [h0,abs_le.mp hb]
  constructor <;> apply upper <;> rw [abs_le] <;>
    constructor <;> linarith only [ho,hx.w0,hx.w1,ha]
end NearGeom
