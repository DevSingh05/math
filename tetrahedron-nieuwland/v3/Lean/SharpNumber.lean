import SpikeDefs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
noncomputable section
namespace Tetra.Spike
open Real
set_option maxHeartbeats 3000000

def scale (m : ℝ) := √(4/(4-m))
def slope (m : ℝ) := (scale m-goal)/(1-√m)

theorem root_exists : ∃ m, Root m := by
  let f (t : ℝ) := t*(4-t)^2
  have h : Continuous f := by unfold f; fun_prop
  obtain ⟨m,hm,eq⟩ := intermediate_value_Icc
    (by norm_num : (0.290721:ℝ) ≤ 0.290729) h.continuousOn
    (show (4:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num [f],by norm_num [f]⟩)
  exact ⟨m,eq,by linarith [hm.1],by linarith [hm.2]⟩

def M : ℝ := Classical.choose root_exists
theorem M_root : Root M := Classical.choose_spec root_exists

theorem monotone_root {x y : ℝ} (xl : 0 ≤ x) (h : x < y) (yu : y < 1) :
    x*(4-x)^2 < y*(4-y)^2 := by
  have z : 0 < 16-8*(x+y)+x^2+x*y+y^2 := by
    nlinarith [sq_nonneg x,sq_nonneg y,mul_nonneg xl (xl.trans h.le)]
  linarith only [mul_pos (sub_pos.mpr h) z]

theorem unique {a b : ℝ} (ha : Root a) (hb : Root b) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · linarith only [monotone_root (by linarith [ha.lo] : 0 ≤ a) h (by linarith [hb.hi]),ha.eq,hb.eq]
  · exact h
  linarith only [monotone_root (by linarith [hb.lo] : 0 ≤ b) h (by linarith [ha.hi]),ha.eq,hb.eq]

theorem bracket {m : ℝ} (h : Root m) :
    0.29072464056307716077086833287 < m ∧ m < 0.29072464056307716077086833288 := by
  constructor
  · by_contra! k
    rcases k.eq_or_lt with rfl|l
    · have := h.eq; norm_num at this
    linarith only [h.eq,monotone_root (by linarith [h.lo] : 0 ≤ m) l (by norm_num)]
  · by_contra! k
    rcases k.eq_or_lt with k|k
    · have := h.eq; rw [← k] at this; norm_num at this
    linarith only [h.eq,monotone_root (by norm_num) k (by linarith [h.hi])]

theorem coarse {m : ℝ} (h : Root m) : 0.290724 ≤ m ∧ m ≤ 0.290725 := by
  constructor <;> linarith [bracket h]

theorem sqrt_m {m : ℝ} (h : Root m) :
    0.53918887281088911652587590 < √m ∧ √m < 0.53918887281088911652587591 := by
  exact ⟨Real.lt_sqrt_of_sq_lt (by linarith [bracket h]),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [bracket h])⟩

theorem scale_interval {m : ℝ} (h : Root m) :
    1.03844968372173826429433542 < scale m ∧ scale m < 1.03844968372173826429433543 := by
  have den : 0 < 4-m := by linarith [h.hi]
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    apply (lt_div_iff₀ den).mpr
    linarith [bracket h]
  · apply (Real.sqrt_lt' (by norm_num)).mpr
    apply (div_lt_iff₀ den).mpr
    linarith [bracket h]

theorem goal_interval : 1.01461187235457648885760859 < goal ∧
    goal < 1.01461187235457648885760862 := by
  have a : 1.732050807568877293527446341 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have b : √3 < 1.732050807568877293527446342 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have c : 2.449489742783178098197284074 < √6 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have d : √6 < 2.449489742783178098197284075 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold goal
  constructor <;> linarith

theorem slope_interval {m : ℝ} (h : Root m) :
    0.05173011231861822684 < slope m ∧ slope m < 0.05173011231861822685 := by
  have den : 0 < 1-√m := by linarith [sqrt_m h]
  unfold slope
  rw [lt_div_iff₀ den,div_lt_iff₀ den]
  constructor <;> linarith [sqrt_m h,scale_interval h,goal_interval]

def C : ℝ := slope M

theorem precise : 0.05173011231861822684 < C ∧ C < 0.05173011231861822685 :=
  slope_interval M_root

theorem at_root {m : ℝ} (h : Root m) : goal + C * (1-√m) = scale m := by
  rw [show C = slope m from congrArg slope (unique M_root h),slope,div_mul_cancel₀]
  · ring
  · linarith [sqrt_m h]

theorem right_target {m z : ℝ} (h : Root m) (lo : 0.280725 ≤ z) (hi : z ≤ m) :
    goal + C * (1-√z) ≤ scale m + (m-z)/20 := by
  have a : 0.529 < √z := Real.lt_sqrt_of_sq_lt (by linarith)
  have b : √z ≤ √m := Real.sqrt_le_sqrt hi
  have l : 0 < √m+√z-20*C := by linarith [precise,sqrt_m h]
  have k := mul_nonneg l.le (sub_nonneg.mpr b)
  linarith only [at_root h,k,Real.sq_sqrt (show 0 ≤ z by linarith),
    Real.sq_sqrt (show 0 ≤ m by linarith)]

#print axioms precise
#print axioms at_root
#print axioms right_target
end Tetra.Spike
