import Shape12Width
/-! A rational pentagon bounding the possible improvement of the
uniform planar width constant, even with continuously varying angles. -/
noncomputable section
namespace Five.Shape12.Pentagon
open Tetra
set_option maxHeartbeats 4600000
set_option maxRecDepth 20000

def X : Coordinate := ![0,1,0.5,0.190983006,0.809016994]
def Y : Coordinate := ![0,0,0.363271263,-0.587785251,-0.587785251]

theorem diameter : X 0=0 ∧ X 1=1 ∧ Y 0=0 ∧ Y 1=0 ∧
    ∀ i j, (X i-X j)^2+(Y i-Y j)^2 ≤ 1 := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i j;fin_cases i <;> fin_cases j <;> norm_num [X,Y]

lemma upper {x y : ℝ} (h : x^2+y^2=1) (px : 0 ≤ x) (py : 0 ≤ y)
    (a : x ≤ 0.9510565)
    (b : 0.809016994*x + 0.587785251*y ≤ 0.9510565)
    (c : 0.309016994*x + 0.951056514*y ≤ 0.9510565) : False := by
  rcases le_total x 0.58778525 with r|r
  · have z : 0.951056514*y ≤ 0.9510565 - 0.309016994*x := by linarith only [c]
    have t := pow_le_pow_left₀ (by positivity) z 2
    linarith only [t,h,mul_nonneg px (sub_nonneg.mpr r),px,r]
  have z : 0.587785251*y ≤ 0.9510565 - 0.809016994*x := by linarith only [b]
  have t := pow_le_pow_left₀ (by positivity) z 2
  linarith only [t,h,mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr a),r,a]

theorem lower (u v : ℝ) (unit : u^2+v^2=1) :
    ∃ i j, 0.9510565 < u*(X i-X j)+v*(Y i-Y j) := by
  by_contra! bad
  apply upper (x:=|u|) (y:=|v|) (by rwa [sq_abs,sq_abs]) (abs_nonneg _) (abs_nonneg _)
  · rw [abs_le]
    have a := bad 0 1;have b := bad 1 0
    norm_num [X,Y] at a b;constructor <;> linarith
  · have a := bad 1 3;have b := bad 3 1;have c := bad 0 4;have d := bad 4 0
    norm_num [X,Y] at a b c d
    rcases le_total 0 u with h|h <;> rcases le_total 0 v with k|k <;>
      simp [abs_of_nonneg,abs_of_nonpos,h,k] <;> linarith only [a,b,c,d]
  have a := bad 2 3;have b := bad 3 2;have c := bad 2 4;have d := bad 4 2
  norm_num [X,Y] at a b c d
  rcases le_total 0 u with h|h <;> rcases le_total 0 v with k|k <;>
    simp [abs_of_nonneg,abs_of_nonpos,h,k] <;> linarith only [a,b,c,d]
#print axioms lower
#print axioms diameter
end Five.Shape12.Pentagon
