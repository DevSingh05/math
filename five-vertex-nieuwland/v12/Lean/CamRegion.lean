import CamCheck
noncomputable section
namespace Five.Cam
open Tetra FourVertex Cells Box7 Box7.Pack CornerHull
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def region (B : Box) (x : Cells.E) : Prop :=
  ∀ i, (B.lo i:ℝ) ≤ 1000000000000*x i ∧ 1000000000000*x i ≤ B.hi i

lemma normalized {l h y : ℝ} (p : l ≤ y ∧ y ≤ h) :
    ∃ u : ℝ, |u| ≤ 1 ∧ l+h+(h-l)*u = 2*y := by
  rcases eq_or_lt_of_le (p.1.trans p.2) with e|e
  · exact ⟨0,by norm_num,by linarith only [p,e]⟩
  have hp := sub_pos.mpr e
  refine ⟨(2*y-l-h)/(h-l),?_,?_⟩
  · rw [abs_le,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [p]
  rw [mul_div_cancel₀ _ hp.ne']
  ring

lemma anchoring {B : Box} {x : Cells.E} (u : region B x) :
    ∃ w : Shift, cube w ∧ anchored B (geom x) w := by
  choose w hw he using fun i => normalized (u i)
  refine ⟨w,hw,?_⟩
  have f (i) : Has w (entry B i) ((M:ℝ)*x i) := by
    have g : val w (entry B i) = (M:ℝ)*x i := by
      simp [val,part,entry,M]
      linarith only [he i]
    rw [←g]
    exact Has.actual _ rfl _
  have z : Has w (con 0) 0 := by simpa using Has.const 0 w
  have a := Has.const M w
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [points,geom,data] <;> first | exact z | exact a | exact f _

theorem real_box {B : Box} {c : Camera} (ok : checked B c) {x : Cells.E} (u : region B x) :
    Witness (geom x) 1.00722384 := by
  obtain ⟨w,p,q⟩ := anchoring u
  have h := placement p q ok
  norm_num [R,D] at h ⊢
  exact h

lemma near_mem {B : Box} {x : Cells.E} (u : region B x) :
    Enclosed 1000000000000 B (geom x) := by
  intro i k
  have w (j) : (B.lo j:ℝ)/1000000000000 ≤ x j ∧ x j ≤ (B.hi j:ℝ)/1000000000000 := by
    constructor <;> linarith only [u j]
  fin_cases i <;> fin_cases k <;>
    norm_num [gridQ,geom,data] <;> exact w _

def rich (B : Box) := 0 < B.lo 1 ∧ 0 < B.lo 4
instance (B) : Decidable (rich B) := by unfold rich;infer_instance

theorem clear {B : Box} {c : Camera} (ok : checked B c) (h : rich B)
    {x : Cells.E} (u : region B x) :
    Meter.Full (geom x) ∧ Origin.scale + 13000/1000000000000 < number (hull (geom x)) ∧
    passes (hull (geom x)) (Origin.scale+13000/1000000000000) := by
  have f := VerifiedBoxes.independent_base (near_mem u)
    (show 0 < (B.lo 1:ℚ)/1000000000000 from div_pos (by exact_mod_cast h.1) (by norm_num))
    (show 0 < (B.lo 4:ℚ)/1000000000000 from div_pos (by exact_mod_cast h.2) (by norm_num))
  have lt := lt_of_lt_of_le
    (by linarith only [Origin.scale_interval.2] : Origin.scale+13000/1000000000000 < 1.00722384)
    (Five.lower f (by norm_num) (real_box ok u))
  exact ⟨f,lt,Uniform.passes_below f (by linarith only [Origin.scale_interval.1]) lt⟩

theorem grid_fit {B : Box} {c : Camera} (ok : checked B c) {q : Node} (u : InBox q B) :
    Witness (geom (grid Atlas.N q)) (Atlas.R:ℝ) := by
  have w : region B (grid Atlas.N q) := by
    intro i
    norm_num [grid,Atlas.N]
    have a : (B.lo i:ℝ) ≤ q i := by exact_mod_cast (u i).1
    have b : (q i:ℝ) ≤ B.hi i := by exact_mod_cast (u i).2
    constructor <;> linarith only [a,b]
  have z := real_box ok w
  norm_num [Atlas.R] at z ⊢
  exact z
#print axioms real_box
#print axioms clear
#print axioms grid_fit
end Five.Cam
