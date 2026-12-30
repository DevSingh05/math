import Core16Involution
/-! Another correspondence fixes the origin and interchanges
the two remaining equatorial vertices. -/
noncomputable section
namespace Five.Core16.Pivot
open Tetra Tetra.Expansion FourVertex Real Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000
set_option maxRecDepth 34000
variable {a h x y u p q v s k l d e : ℝ}

def D (a h k : ℝ) := a*√(k*(rate k+h))/(rate k+h)
def E (h k : ℝ) := √(k*(rate k+h))

lemma orth (ph : 0<h) (pk : 0≤k) (fp : k*h=1-a^2-h^2) :
    a^2+(h+k)^2+(D a h k)^2=rate k^2 ∧
    h^2+a^2+(E h k)^2=rate k^2 ∧ D a h k*E h k=k*a := by
  have p := rate_pos pk
  have r := rate_sq k
  have n : E h k^2=k*(rate k+h) := sq_sqrt (by positivity)
  have w : (rate k-h-k)*(rate k+h)=a^2 := by linarith only [r,fp]
  have z : D a h k^2=k*(rate k-h-k) := by
    rw [show D a h k=a*E h k/(rate k+h) from rfl,div_pow,mul_pow,n,←w]
    field_simp
  refine ⟨by linarith only [r,z,fp],by linarith only [r,n,fp],?_⟩
  rw [show D a h k=a*E h k/(rate k+h) from rfl,div_mul_eq_mul_div,mul_assoc,←sq,n]
  field_simp

def Inside (a h k d e x y z : ℝ) :=
  let X := a*x+(h+k)*y+d*z
  let Y := h*x-a*y+e*z
  0≤Y ∧ a*Y≤h*X ∧ h*X+(1-a)*Y≤h

theorem swap (ph : 0<h) (pu : 0<u) (pk : 0≤k) (fp : k*h=1-a^2-h^2)
    (low : Inside a h k (D a h k) (E h k) x y (-u))
    (high : Inside a h k (D a h k) (E h k) p q v) :
    rate k ≤ number (hull (family a h x y u p q v)) := by
  have ps := rate_pos pk
  obtain ⟨z1,z2,z3⟩ := orth ph pk fp
  let U : Space := (rate k)⁻¹ • (!₂[a,h+k,D a h k]:Space)
  let V : Space := (rate k)⁻¹ • (!₂[h,-a,E h k]:Space)
  let Q := family a h x y u p q v
  let S := panel Q F Y
  have w (i : Vertex) : (Q i 0,Q i 1) ∈ S := by
    simpa [S,shot,Shadow9.dot,F,Y] using Five.corner (P:=Q) (a:=F) (b:=Y) i
  apply Five.lower (Oblique14.full ph pu) ps
  refine ⟨F,Y,U,V,0,?_,?_,?_⟩
  · simp only [Ortho2,F,Y,Five.triple];norm_num
  · simp only [Ortho2,U,V,real_inner_smul_left,real_inner_smul_right,Five.triple]
    split_ands <;> field_simp <;> linarith only [z1,z2,z3]
  intro i
  have bound : Inside a h k (D a h k) (E h k) (Q i 0) (Q i 1) (Q i 2) := by
    fin_cases i
    · norm_num [Inside,Q,family];exact ph.le
    · norm_num [Inside,Q,family];split_ands <;> linarith only [ph]
    · change Inside a h k (D a h k) (E h k) a h 0
      have eq : a*a+(h+k)*h=1 := by linarith only [fp]
      unfold Inside;dsimp only;rw [eq];split_ands <;>linarith only [ph]
    · exact low
    · exact high
  have image : rate k • shot U V (Q i) =
      (a*Q i 0+(h+k)*Q i 1+D a h k*Q i 2,h*Q i 0-a*Q i 1+E h k*Q i 2) := by
    ext <;> simp [shot,U,V,real_inner_smul_left,Shadow9.dot] <;> field_simp;ring
  change rate k • shot U V (Q i)+0 ∈ S
  rw [add_zero,image]
  obtain ⟨a1,a2,a3⟩ := bound
  have w0 : ((0,0):Plane) ∈ S := w 0
  have w1 : ((1,0):Plane) ∈ S := w 1
  have w2 : (a,h) ∈ S := w 2
  apply Five.triangle (convex_convexHull ℝ _) _ _ _ w0 w1 w2
  · simpa [area] using ph
  · simpa [area] using a1
  · unfold area;dsimp;linarith only [a3]
  unfold area;dsimp;linarith only [a2]
#print axioms swap
end Five.Core16.Pivot
