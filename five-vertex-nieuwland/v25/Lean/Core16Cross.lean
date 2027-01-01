import Core16Pivot
import Core16Block
noncomputable section
namespace Five.Core16.Pivot
open Tetra FourVertex Real Oblique14
set_option maxHeartbeats 5500000
set_option maxRecDepth 32000
variable {a h x y u p q v k z : ℝ}

def Pole (x y u : ℝ) := 0.475≤x ∧ x≤0.56 ∧ 0.125≤y ∧ y≤0.30 ∧ 0<u ∧ u≤0.67

lemma step (al : 0.49≤a) (ah : a≤0.5) (hl : 0.84≤h) (hu : h≤0.8588)
    (fix : k*h=1-a^2-h^2) (pk : 0≤k) (max : k≤0.0647)
    (g : Pole x y u) (t : |z|≤u) : Inside a h k (D a h k) (E h k) x y z := by
  have bound : rate k ≤ 1.034 := by
    by_contra! n
    linarith only [(order pk (by norm_num : (0:ℝ)<1.034)).mp n.le,max]
  have base := rate_one pk
  have ph : 0<h := by linarith
  have ep : 0≤E h k := sqrt_nonneg _
  have eh : E h k≤0.352 := by
    apply sqrt_le_iff.mpr
    exact ⟨by norm_num,by linarith only [mul_le_mul_of_nonneg_right max (by linarith : 0≤rate k+h),bound,hu]⟩
  have dh : D a h k≤0.096 := by
    apply (div_le_iff₀ (by linarith only [base,hl] : 0<rate k+h)).mpr
    change a*E h k≤_
    linarith only [mul_le_mul ah eh ep (by norm_num),base,hl]
  have dp : 0≤D a h k := div_nonneg (mul_nonneg (by linarith : 0≤a) ep) (by linarith)
  obtain ⟨xl,xh,yl,yh,pu,ut⟩ := g
  have ez := abs_le.mp (show |E h k*z|≤0.236 by
    rw [abs_mul,abs_of_nonneg ep]
    linarith only [mul_le_mul eh (t.trans ut) (abs_nonneg _) (by norm_num)])
  have dz := abs_le.mp (show |D a h k*z|≤0.0644 by
    rw [abs_mul,abs_of_nonneg dp]
    linarith only [mul_le_mul dh (t.trans ut) (abs_nonneg _) (by norm_num)])
  have ab := mul_le_mul ah yh (by linarith) (by norm_num)
  have rb := mul_le_mul (by linarith : 1-a≤0.51) yh (by linarith) (by norm_num)
  have x0 := mul_le_mul hl xl (by norm_num) ph.le
  have x1 := mul_le_mul hl (by linarith : 0.44≤1-x) (by norm_num) ph.le
  have f := congrArg (fun w => w*y) fix
  have c := mul_le_mul_of_nonneg_left dz.1 ph.le
  have d := mul_le_mul_of_nonneg_left dz.2 ph.le
  have ae := mul_le_mul_of_nonneg_left ez.2 (by linarith : 0≤a)
  have ge := mul_le_mul_of_nonneg_left ez.2 (by linarith : 0≤1-a)
  unfold Inside;dsimp only
  refine ⟨by linarith only [x0,ab,ez],?_,?_⟩
  · have n : 0≤D a h k*z ∨ E h k*z≤0 := by
      rcases le_total 0 z with w|w
      · exact Or.inl (mul_nonneg dp w)
      exact Or.inr (mul_nonpos_of_nonneg_of_nonpos ep w)
    rcases n with w|w
    · linarith only [f,yl,ae,ah,mul_nonneg ph.le w]
    linarith only [f,yl,c,hu,mul_nonpos_of_nonneg_of_nonpos (show 0≤a by linarith) w]
  linarith only [f,x1,rb,d,hu,ge,al]

theorem box (al : 0.49≤a) (ah : a≤0.5) (hl : 0.84≤h) (hu : h≤0.8588)
    (g : Pole x y u) (j : Pole p q v) :
    1.007224 ≤ number (hull (family a h x y u p q v)) := by
  let k := (1-a^2-h^2)/h
  have ph : 0<h := by linarith
  have f : k*h=1-a^2-h^2 := div_mul_cancel₀ _ ph.ne'
  have lo : 0.014397≤k := by
    apply (le_div_iff₀ ph).mpr
    nlinarith only [al,ah,hl,hu]
  have hi : k≤0.0647 := by
    apply (div_le_iff₀ ph).mpr
    nlinarith only [al,hl]
  have pk : 0≤k := by linarith
  exact (threshold lo).trans (swap ph g.2.2.2.2.1 pk f
    (step al ah hl hu f pk hi g (by rw [abs_neg,abs_of_pos g.2.2.2.2.1]))
    (step al ah hl hu f pk hi j (by rw [abs_of_pos j.2.2.2.2.1])))

theorem contrast (al : 0.4997≤a) (ah : a≤0.5) (hl : 0.84≤h) (hu : h≤0.8588)
    (g : Pole x y u) (j : Pole p q v) (t : y≤0.43*u) (s : q≤0.43*v) :
    (∀ z, 1.00722≤z → ¬Pinned a h x y u p q v z) ∧
    1.007224 ≤ number (hull (family a h x y u p q v)) :=
  ⟨fun _ k => blocked al (by linarith) hl g.2.2.2.2.1 j.2.2.2.2.1 t s k,
    box (by linarith) ah hl hu g j⟩
#print axioms box
#print axioms contrast
end Five.Core16.Pivot
