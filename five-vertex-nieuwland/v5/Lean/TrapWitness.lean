import TrapBall
import TrapLocal
import TrapModel
import TrapShift

/-! The sufficient finite test asks for too much at moderate denominators
if the fixed candidate has its proposed upper bound. This attacks the
slack in the test itself. It leaves the proposed minimum open. -/
noncomputable section
namespace Five.Trap
open Tetra Meter FourVertex Mesh Cells Passage5
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 2400000
set_option maxRecDepth 28000

theorem stress (n : ℕ) (hn : 8700000 ≤ (n:ℝ)) (hi : (n:ℝ) ≤ 300000000)
    (cert : exterior n) : Origin.scale < polyhedron.nieuwland := by
  have pn : 0 < (n:ℝ) := by linarith
  have lo : (0.00002:ℝ) < loss n := (lt_div_iff₀ pn).mpr (by linarith)
  have up : loss n < 1 := (div_lt_one pn).mpr (by linarith)
  have ps : 0 < Origin.scale := by linarith only [endpoints.1]
  obtain ⟨q,b,m⟩ := rounded pn in_box
  let Q := geom (grid n q)
  have d : dist Q widened < 0.0000001 :=
    m.trans_le ((div_le_iff₀ pn).mpr (by linarith))
  have g : dist Q model < 0.00002 * (1/10:ℝ) :=
    (dist_triangle Q widened model).trans_lt (by linarith only [d,close])
  have f : Full model := ⟨_,mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (_root_.Metric.closedBall_mem_nhds _ (by norm_num : (0:ℝ)<1/10)) ball)⟩
  obtain ⟨i,j⟩ := Bracket.persist (by norm_num : (0:ℝ) < 0.00002) (by norm_num)
    (_root_.Metric.ball_subset_closedBall.trans ball) g
  have full := Bracket.inflate (by norm_num : (0:ℝ) < 1-0.00002) f i
  have u := Bracket.ceiling f full (by norm_num) (by norm_num) i j
  have l := cert q b full (diameter_test diam m) (outside d) (misses_nodes d)
  rw [←identify]
  by_contra! no
  have z : Origin.scale * (1+loss n)/(1-loss n) ≤
      Origin.scale * (1+0.00002)/(1-0.00002) :=
    (l.trans u).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right no
      (by norm_num)) (by norm_num))
  rw [div_le_div_iff₀ (sub_pos.mpr up) (by norm_num)] at z
  linarith only [z,mul_lt_mul_of_pos_left lo ps]

theorem obstruction (fixed : polyhedron.nieuwland ≤ Origin.scale) (n : ℕ)
    (hn : 8700000 ≤ (n:ℝ)) (hi : (n:ℝ) ≤ 300000000) : ¬ exterior n :=
  fun h => (stress n hn hi h).not_ge fixed

#print axioms stress
#print axioms obstruction
end Five.Trap
