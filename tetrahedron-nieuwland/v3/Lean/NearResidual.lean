import NearRoll
noncomputable section
namespace NearGeom
open Real Tetra
set_option maxHeartbeats 3000000

theorem side_sign {a h j z R s B b c : ℝ} {x : Layout}
    (ha : 0.98 ≤ a) (ha' : a ≤ 1) (hj : |j| ≤ 1-a)
    (hx : Uniform a x) (ht : Tilt a h x z R s B) (hr : Roll a j x z B b c)
    {A J : ℝ} (sum : A+J=B*x.w*b/2)
    (diff : a*(J-A)=z*x.w*c-(x.u-x.r)+j*a*B*x.w*b) :
    A+J ≤ J-A ∧ -(A+J) ≤ J-A := by
  have a0 : 0 < a := by linarith
  have w0 : 0 < x.w := by linarith only [hx.w0]
  have B0 : 0 < B := by linarith only [ht.B0]
  have z0 : 0 < z := by linarith only [ht.z0]
  have wc := mul_le_mul hx.w0 hr.low (by norm_num) w0.le
  have zv := mul_le_mul_of_nonneg_left wc z0.le
  have d0 : x.u-x.r ≤ 2.022*(1-a) := by linarith only [abs_le.mp hx.u,abs_le.mp hx.r]
  have g0 : 0.099 ≤ z*x.w*c-(x.u-x.r) := by
    linarith only [zv,d0,ha,ht.e,constants.1]
  have ab : |a*B*x.w*b| ≤ 1.23*0.151 := by
    rw [abs_mul,abs_of_pos (show 0<a*B*x.w by positivity)]
    have u : a*B*x.w ≤ 1.23 := by
      have h := mul_le_mul ha' ht.B1 B0.le (by norm_num)
      have h' := mul_le_mul h hx.w1 w0.le (by norm_num)
      linarith only [h']
    exact mul_le_mul u hr.small (abs_nonneg _) (by norm_num)
  have g1 : |j*a*B*x.w*b| ≤ 0.02*(1.23*0.151) := by
    rw [show j*a*B*x.w*b=j*(a*B*x.w*b) by ring,abs_mul]
    exact mul_le_mul (by linarith only [hj,ha]) ab (abs_nonneg _) (by norm_num)
  have aa := congrArg (fun r => a*r) sum
  constructor <;> apply le_of_mul_le_mul_left _ a0 <;>
    linarith only [aa,diff,g0,abs_le.mp ab,abs_le.mp g1]

theorem coeffs {a j h z R s B : ℝ} {x : Layout}
    (ha : 0.98 ≤ a) (ha' : a ≤ 1) (hj : |j| ≤ 1-a) (h0 : 0 < h)
    (h1 : 3/4-2*(1-a) ≤ h^2) (hx : Uniform a x) (ht : Tilt a h x z R s B) :
    0 ≤ z*x.w+a*B*x.v ∧
    4*(z*x.w+a*B*x.v) ≤ 4*(a+(x.u-x.r))-(1-a) ∧
    |a*B*(j*x.w-x.o)| ≤ 2.5*(1-a) := by
  have a0 : 0 < a := by linarith
  have w0 : 0 < x.w := by linarith only [hx.w0]
  have v0 : 0 < x.v := by linarith only [hx.v0]
  have B0 : 0 < B := by linarith only [ht.B0]
  have z0 : 0 < z := by linarith only [ht.z0]
  refine ⟨by positivity,?_,?_⟩
  · have hratio := ratio ha ha' h0 h1 v0.le hx.v2
    have prod : a*B*x.v ≤ (1-t)*(1+5*(1-a)/2) := by
      apply le_of_mul_le_mul_right _ h0
      have eq : a*B*x.v*h=R*x.v := by rw [← ht.sA,← ht.hb]; ring
      rw [eq]
      exact (mul_le_mul_of_nonneg_right ht.R1 v0.le).trans hratio
    have wz := mul_le_of_le_one_right z0.le hx.w1
    have tr := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr constants.1)
    linarith only [prod,wz,tr,ht.e,ha']
  · have u : |j*x.w| ≤ 1-a := by
      rw [abs_mul,abs_of_pos w0]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx.w1).trans hj
    have d : |j*x.w-x.o| ≤ 2.03*(1-a) := by
      rw [abs_sub_le_iff]
      constructor <;> linarith only [abs_le.mp u,abs_le.mp hx.o]
    have p : a*B ≤ 1.23 := (mul_le_of_le_one_left B0.le ha').trans ht.B1
    rw [abs_mul,abs_of_pos (show 0 < a*B by positivity)]
    exact (mul_le_mul p d (abs_nonneg _) (by norm_num)).trans (by linarith only [ha'])

/-- Horizontal coordinates and vertical fractions after projecting the upper vertices. -/
def X (a z b c v u k : ℝ) := (u+z*(b*v+c*k))/a
def H (B b c v k : ℝ) := B*(c*v-b*k)

theorem sides_ok {a j h z R s B b c : ℝ} {x : Layout}
    (ha : 0.98 ≤ a) (ha' : a ≤ 1) (hj : |j| ≤ 1-a) (h0 : 0 < h)
    (h1 : 3/4-2*(1-a) ≤ h^2) (hx : Uniform a x) (hsk : x.r ≤ x.u)
    (ht : Tilt a h x z R s B) (hr : Roll a j x z B b c) :
    let y := H B b c x.v (x.o-x.w/2)
    let v := H B b c x.v (x.o+x.w/2)
    let A := X a z b c x.v x.u (x.o-x.w/2)-j*y
    let J := X a z b c x.v x.r (x.o+x.w/2)-j*v;
    -2*A+y ≤ 1 ∧ 2*A+y ≤ 1 ∧ -2*J+v ≤ 1 ∧ 2*J+v ≤ 1 := by
  intro y v A J
  have a0 : 0 < a := by linarith
  have sum : A+J=B*x.w*b/2 := by
    have hb := hr.balance
    unfold A J y v X H
    field_simp at hb ⊢
    linarith only [hb]
  have diff : a*(J-A)=z*x.w*c-(x.u-x.r)+j*a*B*x.w*b := by
    unfold A J y v X H
    field_simp
    ring
  have equal : -2*A+y-1=2*J+v-1 := by
    have aux : y-v=B*x.w*b := by unfold y v H; ring
    linarith only [aux,sum]
  have side := side_sign ha ha' hj hx ht hr sum diff
  obtain ⟨cl,ch,bs⟩ := coeffs ha ha' hj h0 h1 hx ht
  have mean : a*(-2*A+y-1) =
      (z*x.w+a*B*x.v)*c+a*B*(j*x.w-x.o)*b-(a+(x.u-x.r)) := by
    have aux : y+v=2*B*(c*x.v-b*x.o) := by unfold y v H; ring
    have eqA := congrArg (fun m => a*m) equal
    have eqB := congrArg (fun m => a*m) aux
    linarith only [diff,eqA,eqB]
  exact Near.triangle (a+(x.u-x.r)) (z*x.w+a*B*x.v) (a*B*(j*x.w-x.o)) c b (1-a) a A J y v (by linarith only [ha,hsk])
    (by linarith only [ha']) (by linarith only [ha]) cl ch
    (by linarith only [abs_le.mp bs]) (by linarith only [abs_le.mp bs])
    (by linarith only [hr.circle]) a0 side.1 side.2 equal mean
end NearGeom
