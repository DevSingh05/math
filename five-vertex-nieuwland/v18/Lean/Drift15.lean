import Drift15Broad
import Drift15EarlyChart
/-! Independent heights down to zero and freely chosen lateral directions.
The host only needs two auxiliary views after choosing the pole with
the smaller value of height minus nine tenths of lateral radius. -/
noncomputable section
namespace Five.Drift15
open Tetra FourVertex Box7
open Ana12 (model)
set_option maxHeartbeats 5500000
set_option maxRecDepth 29000
variable {x y h u v b a c e : ℝ}

lemma sorted (se : e^2=1) (ph : 0<h) (pb : 0<b) (hi : h≤1.11765) (bi : b≤1.11765)
    (pa : 0≤a) (pc : 0≤c) (ra : x^2+y^2=a^2) (rc : u^2+v^2=c^2)
    (sa : a≤0.5) (sc : c≤0.5) (sm : min a c ≤ 0.36475)
    (ord : h-0.9*a ≤ b-0.9*c)
    (bad : number (hull (model e x y h u v b)) < 1.00722384) :
    central a h ∧ central c b := by
  obtain ⟨⟨l,ta⟩,k,tc⟩ := cull se ph pb hi bi pa pc ra rc sa sc sm bad
  have g : h+0.9*(c-a) ≤ b := by linarith only [ord]
  by_cases z : Room a h
  · exfalso
    rcases le_total h 1.095 with t|t
    · exact bad.not_ge (Early.directional se pa ta.le pc tc.le ra rc.le l.le t g k.le (by linarith))
    exact bad.not_ge (directional se pa ta.le pc tc.le ra rc.le t (by linarith) g k.le (by linarith) z)
  exact tiny pc hi bi g z

def allowed (x y u v : ℝ) := x^2+y^2 ≤ 0.5^2 ∧ u^2+v^2 ≤ 0.5^2 ∧
  min (x^2+y^2) (u^2+v^2) ≤ 0.36475^2

theorem concentration (ph : 0<h) (hi : h ≤ 1.11765) (pb : 0<b) (bi : b ≤ 1.11765)
    (r : allowed x y u v)
    (bad : number (hull (model 1 x y h u v b)) < 1.00722384) :
    central (Real.sqrt (x^2+y^2)) h ∧ central (Real.sqrt (u^2+v^2)) b := by
  let a := Real.sqrt (x^2+y^2)
  let c := Real.sqrt (u^2+v^2)
  have pa : 0≤a := Real.sqrt_nonneg _
  have pc : 0≤c := Real.sqrt_nonneg _
  have ra : x^2+y^2=a^2 := (Real.sq_sqrt (by positivity)).symm
  have rc : u^2+v^2=c^2 := (Real.sq_sqrt (by positivity)).symm
  have sa : a≤0.5 := le_of_sq_le_sq (ra.symm.trans_le r.1) (by norm_num)
  have sc : c≤0.5 := le_of_sq_le_sq (rc.symm.trans_le r.2.1) (by norm_num)
  have sm : min a c ≤ 0.36475 := by
    rcases min_le_iff.mp r.2.2 with t|t
    · exact min_le_of_left_le (le_of_sq_le_sq (ra.symm.trans_le t) (by norm_num))
    exact min_le_of_right_le (le_of_sq_le_sq (rc.symm.trans_le t) (by norm_num))
  rcases le_total (h-0.9*a) (b-0.9*c) with o|o
  · exact sorted (by norm_num : (1:ℝ)^2=1) ph pb hi bi pa pc ra rc sa sc sm o bad
  have z : model (-1) u v b x y h = model 1 x y h u v b ∘ Equiv.swap (3:Vertex) 4 := by
    funext i
    fin_cases i <;> norm_num [model,Equiv.swap_apply_def]
  rw [min_comm] at sm
  exact (sorted (by norm_num : (-1:ℝ)^2=1) pb ph bi hi pc pa rc ra sc sa sm o
    (by rw [z,Meter.reindex];exact bad)).symm

theorem all (ph : 0<h) (hi : h ≤ 1.11765) (pb : 0<b) (bi : b ≤ 1.11765)
    (r : allowed x y u v) :
    rigid (model 1 x y h u v b) := by
  rcases lt_or_ge (number (hull (model 1 x y h u v b))) 1.00722384 with w|w
  · obtain ⟨⟨a,l⟩,c,k⟩ := concentration ph hi pb bi r w
    exact near (by norm_num : (0:ℝ)≤0.00009) ⟨le_rfl,l⟩ ⟨le_rfl,k⟩
      ((Real.sqrt_le_iff.mp a).2) ((Real.sqrt_le_iff.mp c).2)
  exact Shape13.trivial_rigid (by linarith only [Origin.scale_interval.2,w])

#print axioms sorted
#print axioms concentration
#print axioms all
end Five.Drift15
