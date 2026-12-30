import Pair14
import Oblique14Span
/-! Exact stress test for the tilted-edge rule. At height three
one triangular opening can fail when a two-apex fit succeeds. -/
noncomputable section
namespace Five.Oblique14.Example
open Tetra FourVertex EndView
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

def Q := family 0.5 0.866 0.42 0.26 3 0.5 0.21 3
def d := radius 0.5 3
def X (i : Vertex) := 0.5*Q i 0 + 3*Q i 1
def Z (i : Vertex) := 3*Q i 0 - 0.5*Q i 1
def pose (s : ℝ) := ∃ t w : ℝ, ∀ i,
    0 ≤ s*(Z i/d)+w ∧ 0.5*(s*(Z i/d)+w) ≤ 3*(s*(X i/d)+t) ∧
    3*(s*(X i/d)+t)+0.5*(s*(Z i/d)+w) ≤ 3

theorem rows (i : Vertex) :
    shot (horiz 1 0.5 3) (vert 1 0.5 3) (Q i) = (X i/d,Z i/d) := by
  have hd : 0 < d := lt_of_lt_of_le (by norm_num : (0:ℝ)<3) (length (by norm_num))
  ext <;> simp [shot,Shadow9.dot,horiz,vert,X,Z,←show d=radius 0.5 3 from rfl] <;>
    field_simp;ring

lemma parts (i : Vertex) :
    0 ≤ Z i ∧ 0.5*Z i-3*X i ≤ 0 ∧ 3*X i+0.5*Z i ≤ 9.0775 := by
  fin_cases i <;> norm_num [Z,X,Q,family]

theorem tight (s : ℝ) (pos : 0 ≤ s) : pose s ↔ s ≤ 3*d/9.0775 := by
  have hd : 0 < d := lt_of_lt_of_le (by norm_num : (0:ℝ)<3) (length (by norm_num))
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<9.0775)]
  constructor
  · rintro ⟨t,w,h⟩
    have u := h 0
    have v := (h 2).2.2
    norm_num [X,Z,Q,family] at u v
    field_simp at v
    linarith only [v,mul_le_mul_of_nonneg_left u.1 hd.le,mul_le_mul_of_nonneg_left u.2.1 hd.le]
  intro b
  refine ⟨0,0,fun i => ?_⟩
  obtain ⟨l,g,k⟩ := parts i
  simp only [add_zero]
  refine ⟨mul_nonneg pos (div_nonneg l hd.le),?_,?_⟩
  · field_simp
    linarith only [mul_nonpos_of_nonneg_of_nonpos pos g]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left k pos,b]

theorem contrast :
    (¬pose Origin.scale) ∧ 1.01 ≤ number (hull Q) ∧ passes (hull Q) Origin.scale := by
  have ds : d^2=9.25 := by unfold d radius;rw [Real.sq_sqrt (by norm_num)];norm_num
  have top : d ≤ 3.042 := by nlinarith only [ds]
  have k := Pair14.two_tall (a:=0.5) (h:=0.866) (p:=0.42) (y:=0.26) (u:=3)
    (t:=0.5) (z:=0.21) (l:=3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Pair14.Foot]) (by norm_num [Pair14.Foot]) (by norm_num) (by norm_num)
  refine ⟨?_,k.2⟩
  rw [tight _ (by linarith only [Origin.scale_interval.1])]
  intro h
  rw [le_div_iff₀ (by norm_num)] at h
  linarith only [top,h,Origin.scale_interval.1]
#print axioms rows
#print axioms tight
#print axioms contrast
end Five.Oblique14.Example
