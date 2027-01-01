import Scalene14Stable
/-! The angular constant in the unrestricted perpendicular-segment
estimate cannot be reduced, even with a continuous choice of direction. -/
noncomputable section
namespace Five.Scalene14
open Tetra Real
set_option maxHeartbeats 3400000
set_option maxRecDepth 30000

def endX : Row := ![0,0,1,0,0]
def endZ : Row := ![0,0,0,-1/2,1/2]

lemma radius_lower (a b : ℝ) (unit : a^2+b^2=1) :
    R ≤ max |b| (|a| + |b|/2) := by
  by_contra! g
  have k := max_lt_iff.mp g
  have s : |a|^2 ≤ (R-|b|/2)^2 :=
    pow_le_pow_left₀ (abs_nonneg _) (by linarith only [k.2]) 2
  have v := mul_pos (sub_pos.mpr k.1) (show 0<R+5*|b| from by
    linarith only [Rp,abs_nonneg b])
  rw [sq_abs] at s
  have w := sq_abs b
  linarith only [unit,s,v,w,Rsq]

lemma extremal (a b w : ℝ) (unit : a^2+b^2=1) (k : span (high endX endZ a b) w) :
    R ≤ w := by
  have f (i j) := k i j
  have g := f 4 3
  have h := f 3 4
  have t := f 2 3
  have r := f 2 4
  have q := f 3 2
  have u := f 4 2
  norm_num [high,endX,endZ] at g h t r q u
  apply (radius_lower a b unit).trans
  rw [max_le_iff,abs_le]
  refine ⟨⟨by linarith only [h],by linarith only [g]⟩,?_⟩
  rcases le_total 0 a with aa|aa <;> rcases le_total 0 b with bb|bb
  all_goals simp only [abs_of_nonneg,abs_of_nonpos,aa,bb]; linarith only [t,r,q,u]

theorem sharp (w : ℝ) :
    (∃ a b, a^2+b^2=1 ∧ span (high endX endZ a b) w) ↔ R ≤ w := by
  constructor
  · rintro ⟨a,b,c,d⟩;exact extremal a b w c d
  intro k
  refine ⟨R/2,R,by linarith only [Rsq],?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [high,endX,endZ] <;> linarith only [Rp,k]
#print axioms sharp
end Five.Scalene14
