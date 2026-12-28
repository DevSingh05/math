import SpikeResidual
import UpperHard
noncomputable section
namespace Tetra.Spike
set_option maxHeartbeats 4000000

def chord (z : Row) : ℝ := z 1 - z 0
def middle (z : Row) : ℝ := (z 0-z 3) + (z 1-z 3)
def tilt (m : ℝ) (z : Row) : ℝ := (4-m)*(z 2-z 3) - (2-m)*middle z

theorem complete {m : ℝ} (h : Root m) (z : Row) :
    2*(4-m)*((6-2*m)*F m z) =
    (4-m)*(6-2*m)*(chord z)^2+2*(tilt m z)^2+m*(6-2*m)*(middle z)^2 := by
  rw [← F_metric h]
  simp only [Qmetric,baseDiff,chord,tilt,middle]
  ring

theorem chord_bound {m : ℝ} (h : Root m) (z : Row) :
    chord z ^ 2 ≤ 2*F m z := by
  apply le_of_mul_le_mul_left _ (mul_pos h.den_pos h.metric_pos)
  linarith only [complete h z,sq_nonneg (tilt m z),
     mul_nonneg (mul_pos h.pos h.metric_pos).le (sq_nonneg (middle z))]

theorem chord_eq {m : ℝ} (h : Root m) (z : Row) (eq : z 0=z 3)
    (hz : tilt m z = 0) : (4-m)*F m z = 2*(chord z)^2 := by
  have e : middle z = chord z := by unfold middle chord; rw [eq]; ring
  have p := complete h z
  rw [e,hz] at p
  apply mul_left_cancel₀ h.metric_pos.ne'
  linarith only [p]

theorem no_chord {m : ℝ} (h : Root m) (W : I → Row)
    (base : ∀ z, (mv W z) 0 = (mv W z) 3 ∧ chord (mv W z) = chord z)
    (u v : Row) : ¬ Spike.grows m W u v := by
  intro g
  obtain ⟨a,b,ne,hz⟩ := Hard.kill (tilt m (mv W u)) (tilt m (mv W v))
  let z := Reduce.combo u v a b
  have hm : tilt m (mv W z) = 0 := by
    unfold z
    rw [Reduce.mv_lin]
    simp only [tilt,middle,Reduce.combo] at hz ⊢
    linarith only [hz]
  have eq := chord_eq h (mv W z) (base z).1 hm
  rw [(base z).2] at eq
  have bad : 4/(4-m)*F m z < F m (mv W z) := g a b ne
  rw [div_mul_eq_mul_div,div_lt_iff₀ h.den_pos] at bad
  linarith only [bad,eq,chord_bound h z]

theorem first {m : ℝ} (h : Root m) (x y : ℝ) (u v : Row) :
    ¬ Spike.grows m (chart special0 x y) u v := by
  apply no_chord h
  intro z
  norm_num [chord,mv,Fin.sum_univ_four,chart,special0,layout,dotRow,atom]

theorem second {m : ℝ} (h : Root m) (x y : ℝ) (u v : Row) :
    ¬ Spike.grows m (chart special1 x y) u v := by
  apply no_chord h
  intro z
  norm_num [chord,mv,Fin.sum_univ_four,chart,special1,layout,dotRow,atom]

#print axioms first
#print axioms second
end Tetra.Spike
