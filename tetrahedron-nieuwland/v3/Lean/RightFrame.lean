import Middle
import Affine

/-! Coordinates for four points, based at vertex 3. A projection on the first
two axes contains the full triangle on vertices 3, 0 and 1. -/
noncomputable section
namespace SharpRight
open Real Tetra

set_option maxHeartbeats 2000000

/-- Construct a view from the six entries of its Gram matrix. -/
theorem frame {e : Edges} {S x y X Y Z : ℝ} (rd : RegularData e)
    (h0 : S^2 = e 0 3) (h1 : x^2+y^2 = e 1 3)
    (h2 : X^2+Y^2+Z^2 = e 2 3)
    (h01 : 2*S*x = e 0 3 + e 1 3 - e 0 1)
    (h02 : 2*S*X = e 0 3 + e 2 3 - e 0 2)
    (h12 : 2*(x*X+y*Y) = e 1 3 + e 2 3 - e 1 2) :
    View e ![S,x,X,0] ![0,y,Y,0] ![0,0,Z,0] := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rd.1,rd.2 1 0,rd.2 2 0,rd.2 2 1,rd.2 3 0,rd.2 3 1,rd.2 3 2] <;>
    linarith only [h0,h1,h2,h01,h02,h12]

/-- The coordinate orthogonal to the first two axes has nonnegative square.
Use the zero-sum combination whose first two coordinates vanish. -/
theorem residual {e : Edges} {S x y X Y : ℝ} (rd : RegularData e) (ok : ¬ Impossible e)
    (s0 : 0 < S) (y0 : 0 < y)
    (h0 : S^2 = e 0 3) (h1 : x^2+y^2 = e 1 3)
    (h01 : 2*S*x = e 0 3 + e 1 3 - e 0 1)
    (h02 : 2*S*X = e 0 3 + e 2 3 - e 0 2)
    (h12 : 2*(x*X+y*Y) = e 1 3 + e 2 3 - e 1 2) :
    0 ≤ e 2 3 - X^2 - Y^2 := by
  let a := x*Y - X*y
  let b := -S*Y
  let c := S*y
  let w : Row := ![a,b,c,-a-b-c]
  have zero : ∑ i, w i = 0 := by simp [w,Fin.sum_univ_four]
  have pos : 0 ≤ energy e w := le_of_not_gt (fun h => ok ⟨w,zero,h⟩)
  have h : energy e w = (S*y)^2*(e 2 3-X^2-Y^2) := by
    rw [six rd,
        show e 0 1 = e 0 3+e 1 3-2*S*x by linarith only [h01],
        show e 0 2 = e 0 3+e 2 3-2*S*X by linarith only [h02],
        show e 1 2 = e 1 3+e 2 3-2*(x*X+y*Y) by linarith only [h12],
        ← h0,← h1]
    simp [w,a,b,c]
    ring
  rw [h] at pos
  exact nonneg_of_mul_nonneg_right pos (by positivity : 0 < (S*y)^2)

/-- Turn the face based at 3 towards the viewer. Its edge vectors in the
prescribed orthonormal coordinates are (S,0) and (x,y). -/
theorem complete {e : Edges} {S x y : ℝ} (ge : Tetra.Good e)
    (s0 : 0 < S) (y0 : 0 < y)
    (h0 : S^2 = e 0 3) (h1 : x^2+y^2 = e 1 3)
    (h01 : 2*S*x = e 0 3 + e 1 3 - e 0 1) :
    ∃ X Y Z : ℝ, View e ![S,x,X,0] ![0,y,Y,0] ![0,0,Z,0] := by
  let X := (e 0 3 + e 2 3 - e 0 2)/(2*S)
  let Y := ((e 1 3 + e 2 3 - e 1 2)/2-x*X)/y
  have h02 : 2*S*X = e 0 3 + e 2 3 - e 0 2 := mul_div_cancel₀ _ (by positivity)
  have h12 : 2*(x*X+y*Y) = e 1 3 + e 2 3 - e 1 2 := by
    unfold Y
    rw [mul_div_cancel₀ _ y0.ne']
    ring
  have rd := ge.data
  obtain ⟨P,realizes,_⟩ := ge
  have pos := residual rd (possible realizes) s0 y0 h0 h1 h01 h02 h12
  exact ⟨X,Y,√(e 2 3-X^2-Y^2),frame rd h0 h1 (by rw [Real.sq_sqrt pos]; ring) h01 h02 h12⟩

#print axioms complete
end SharpRight
