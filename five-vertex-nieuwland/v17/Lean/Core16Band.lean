import Core16Involution
/-! A quantitative region with eight independently varying coordinates.
The proof pays for the two pole offsets separately. -/
noncomputable section
namespace Five.Core16
open Tetra FourVertex Real Oblique14
set_option maxHeartbeats 4600000
set_option maxRecDepth 28000
variable {a h x y u p q v k : ℝ}

def Window (x y u : ℝ) : Prop :=
    0.47≤x ∧ x≤0.61 ∧ 0.16≤y ∧ y≤0.315 ∧ 0<u ∧ u≤0.67

lemma rate_bounds (small : 0≤k) (top : k≤0.0494) :
    0≤rise k ∧ rise k≤0.226 ∧ 0≤run k ∧ run k≤rise k := by
  have p := rate_pos small
  have r : rate k ≤ 1.026 := by
    by_contra! n
    linarith only [(order small (by norm_num : (0:ℝ)<1.026)).mp n.le,top]
  have g : 0≤rise k := sqrt_nonneg _
  refine ⟨g,?_,div_nonneg g p.le,div_le_self g (rate_one small)⟩
  exact sqrt_le_iff.mpr ⟨by norm_num,by
    linarith only [mul_le_mul top r p.le (by norm_num)]⟩

theorem both (lo : 0.48≤a) (hi : a≤0.4933) (l : 0.81≤h) (r : h≤0.92)
    (low : Window x y u) (high : Window p q v) :
    1.007224 ≤ number (hull (family a h x y u p q v)) ∧
    rate ((1-2*a)/h) ≤ number (hull (family a h x y u p q v)) := by
  let k := (1-2*a)/h
  have ph : 0<h := by linarith
  have fk : k*h=1-2*a := div_mul_cancel₀ _ ph.ne'
  have kl : 0.014397≤k := (le_div_iff₀ ph).mpr (by linarith only [hi,r])
  have ku : k≤0.0494 := (div_le_iff₀ ph).mpr (by linarith only [lo,l])
  have pk : 0≤k := by linarith
  suffices g : rate k ≤ number (hull (family a h x y u p q v)) from ⟨(threshold kl).trans g,g⟩
  apply involution ph low.2.2.2.2.1 pk fk
  refine ⟨1,by norm_num,?_,?_⟩
  all_goals
    obtain ⟨ep,es,dp,ds⟩ := rate_bounds pk ku
    have hd := mul_le_mul r (ds.trans es) dp (by norm_num)
    have ad := mul_le_mul hi es ep (by norm_num)
    have hd0 := mul_nonneg ph.le dp
    have ae0 := mul_nonneg (by linarith : 0≤a) ep
    have t := mul_le_mul (show 1-a≤0.52 by linarith) es ep (by norm_num)
    have w := mul_nonneg (show 0≤1-a by linarith) ep
    have yb : h*run k-a*rise k ≤ 0.208 := by linarith
    have yz : -0.112 ≤ h*run k-a*rise k := by linarith
    have zz : h*run k+(1-a)*rise k ≤ 0.326 := by linarith
    have zp : 0≤h*run k+(1-a)*rise k := by linarith
    unfold Inside;dsimp only
  · obtain ⟨xl,xh,yl,yh,pu,us⟩ := low
    have j := mul_le_mul l (by linarith : 0.39≤1-x) (by linarith) ph.le
    have m := mul_le_mul l xl (by norm_num) ph.le
    have v := mul_le_mul (show 1-a≤0.52 by linarith) yh (by linarith) (by norm_num)
    have n := mul_le_mul hi yh (by linarith) (by norm_num)
    split_ands <;> linarith only [congrArg (fun z=>z*y) fk,mul_le_mul es us pu.le (by norm_num),
      j,m,v,n,yl,mul_le_mul_of_nonneg_right yb pu.le,mul_nonneg zp pu.le,us]
  obtain ⟨xl,xh,yl,yh,pv,vs⟩ := high
  have j := mul_le_mul l (by linarith : 0.39≤1-p) (by linarith) ph.le
  have m := mul_le_mul l xl (by norm_num) ph.le
  have b := mul_le_mul (show 1-a≤0.52 by linarith) yh (by linarith) (by norm_num)
  have n := mul_le_mul hi yh (by linarith) (by norm_num)
  split_ands <;> linarith only [congrArg (fun z=>z*q) fk,mul_nonneg ep pv.le,
    j,m,b,n,yl,mul_le_mul_of_nonneg_right yz pv.le,mul_le_mul_of_nonneg_right zz pv.le,vs]
#print axioms both
end Five.Core16
