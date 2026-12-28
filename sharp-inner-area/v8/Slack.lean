import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Lemma 19.3. The unrotated point is (x,y), its displacement
   is S*(a,b), the center is (v,w), and X₁ is (u,S*e).
   The radius, reflection, contact and interval bounds are hypotheses. -/
namespace LastComparison

def distSq (x y u v : ℝ) := (x-u)^2 + (y-v)^2

theorem absent_slack (x y S T a b v w u e Y q : ℝ)
    (hs : 0 < S)
    (turn : distSq (x+S*a) (y+S*b) v w = distSq x y v w)
    (reflection : distSq x y 0 0 = distSq (x-2*Y*S) (y-2*Y*T) 0 0)
    (full : distSq (x+S*a) (y+S*b) u (S*e) = 4*q^2)
    (test : 0 < (v-u)*a+(w-S*e)*b-2*Y*(u+T*e)) :
    distSq (x-2*Y*S) (y-2*Y*T) u (S*e) < 4*q^2 := by
  unfold distSq at *
  nlinarith only [turn, reflection, full, mul_pos hs test]

/- Lemma 19.2. The center displacement uses a unit vector (k,j).
   The symmetric endpoints are (W,V-j) and (W,j-V) relative
   to the horizontal coordinate of the two base centers. -/
theorem endpoint (k j W V s : ℝ)
    (side : k^2+j^2 = 1) (radius : W^2+V^2 = s^2) :
    ((W-k)^2+(V-j)^2-s^2)/2 = 1/2-k*W-j*V := by
  nlinarith only [side, radius]

#print axioms absent_slack
#print axioms endpoint
end LastComparison
