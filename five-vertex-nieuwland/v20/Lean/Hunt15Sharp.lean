import Hunt15Camera
import Hunt15Shear
/-! The obstruction below applies even after optimizing the allocation
between the two projected segments and both translation coordinates.
The surrounding eight-dimensional box has a separate positive certificate. -/
noncomputable section
namespace Five.Hunt15.Test
open Tetra FourVertex Tetra.Expansion Cells Oblique14 Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

def data8 : Cells.E := ![0.5,0.8,0.5,-0.45,1.156,0.5,1.25,-1.156]
def sample := geom data8
def D := Real.sqrt (1.7^2+2.312^2)
def Y (i : Vertex) := 2.312*sample i 1 + 1.7*sample i 2
def place (s : ℝ) := ∃ r a b : ℝ, ∀ i,
    0 ≤ s*sample i 0+a ∧ s*sample i 0+a ≤ r*D ∧
    0 ≤ s*(Y i/D)+b ∧ s*(Y i/D)+b ≤ 1-r

lemma pd : 0<D := by unfold D;positivity
lemma sq : D^2 = 1.7^2+2.312^2 := Real.sq_sqrt (by norm_num)

theorem projections :
    let c := axis (-1.7) 2.312 D
    let n := axis 2.312 1.7 D
    Ortho2 c F ∧ Ortho2 F n ∧
    shot c F (sample 3)-shot c F (sample 4) = (D,0) ∧
    shot c F (sample 1)-shot c F (sample 0) = (0,1) ∧
    ∀ i, shot F n (sample i) = (sample i 0,Y i/D) := by
  dsimp only
  have t : Ortho2 (axis 2.312 1.7 D) F := gram pd (by rw [add_comm,sq])
  have p := pd
  refine ⟨gram pd (by rw [neg_sq,sq]),⟨t.2.1,t.1,by rw [real_inner_comm,t.2.2]⟩,?_,?_,?_⟩
  · ext <;> norm_num [sample,data8,geom,data,shot,axis,F,Shadow9.dot]
    field_simp
    linarith only [sq]
  · have o : sample 0 = 0 := by ext k;fin_cases k <;> simp [sample,geom,data]
    have t' : Ortho2 (axis (-1.7) 2.312 D) F := gram pd (by rw [neg_sq,sq])
    rw [show sample 1 = F from rfl,o]
    simp only [shot,t'.2.1,t'.2.2,inner_zero_right,Prod.mk_sub_mk,sub_zero]
  intro i
  ext <;> simp [shot,axis,F,Shadow9.dot,Y]
  ring

lemma bounds (i : Vertex) :
    0≤sample i 0 ∧ sample i 0≤1 ∧ 0≤Y i ∧ Y i≤1.8496 := by
  fin_cases i <;> norm_num [sample,Y,data8,geom,data]

theorem sharp {s : ℝ} (pos : 0≤s) : place s ↔ s≤D/2.8496 := by
  have p := pd
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2.8496)]
  constructor
  · rintro ⟨r,a,b,h⟩
    have u := h 0
    have w := h 1
    have t := (h 2).2.2.2
    norm_num [sample,Y,data8,geom,data] at u w t
    rw [←mul_div_assoc,←le_sub_iff_add_le,div_le_iff₀ p] at t
    linarith only [u,w,t,mul_nonneg u.2.2.1 p.le]
  intro k
  refine ⟨s/D,0,0,fun i => ?_⟩
  obtain ⟨a,b,c,d⟩ := bounds i
  rw [add_zero,add_zero,div_mul_cancel₀ _ p.ne']
  refine ⟨mul_nonneg pos a,mul_le_of_le_one_right pos b,
    mul_nonneg pos (div_nonneg c p.le),?_⟩
  rw [←mul_div_assoc,le_sub_iff_add_le,←add_div,div_le_iff₀ p]
  linarith only [k,mul_le_mul_of_nonneg_left d pos]

theorem contrast : ¬ place Origin.scale ∧ Twin11.success sample := by
  constructor
  · have k : D ≤ 2.87 := by unfold D;exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    rw [sharp (by linarith only [Origin.scale_interval.1])]
    intro h
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2.8496)] at h
    linarith only [k,h,Origin.scale_interval.1]
  apply all data8
  intro i
  fin_cases i <;> norm_num [box,data8]
#print axioms projections
#print axioms sharp
#print axioms contrast
end Five.Hunt15.Test
