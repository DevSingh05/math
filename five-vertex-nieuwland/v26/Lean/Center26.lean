import Passage25
import Center26Unbounded
import Center26Transfer
/-! All independent positive heights. The two lateral coordinates of each
pole are free inside the given square. A thinner allowance on the apex
is only needed when both heights are below the covered upper regime. -/
noncomputable section
namespace Five.Center26
open Tetra FourVertex Oblique14 Box7
open Ana12 (T tlo)
set_option maxHeartbeats 5900000
set_option maxRecDepth 35000
variable {a h x y u p q v : ℝ}

structure Window (a h x y p q : ℝ) : Prop where
  l : a^2+h^2≤1
  r : (1-a)^2+h^2≤1
  apex : |a-0.5|≤0.0000000015
  height : |h-T/2|≤0.0000000015
  left : |x-0.5|≤0.00001 ∧ |y-0.288675135|≤0.00001
  right : |p-0.5|≤0.00001 ∧ |q-0.288675135|≤0.00001

lemma Window.near (g : Window a h x y p q) : width a h x y p q≤0.00001 := by
  simp only [width,max_le_iff]
  exact ⟨by linarith only [g.apex],by linarith only [tlo,abs_le.mp g.height],
    g.left.1,g.left.2,g.right⟩

lemma dichotomy (g : Window a h x y p q) (pu : 0<u) (pv : 0<v) :
    1.0072238254 ≤ number (hull (family a h x y u p q v)) ∨
      Passage17.dev x y u p q v≤Center22.radius h := by
  rcases le_total 0.645366 (max u v) with high|high
  · exact .inl (le_trans (by norm_num) (tall (altitude g.l g.r) g.near pu pv high))
  rcases le_total 0.645141 (min u v) with low|low
  · right
    apply le_trans _ (Center22.floor h)
    rw [le_min_iff] at low
    rw [max_le_iff] at high
    simp only [Passage17.dev,Trial16.deviation,max_le_iff,abs_le]
    split_ands <;>linarith only [low,high,abs_le.mp g.left.1,abs_le.mp g.left.2,
      abs_le.mp g.right.1,abs_le.mp g.right.2]
  left
  rcases le_total (max u v) 0.645275 with d|d
  · exact lower pu pv d low
      (by constructor <;>linarith only [g.left])
      (by constructor <;>linarith only [g.right]) g.apex g.height
  apply le_trans (by norm_num : (1.0072238254:ℝ)≤1.00722384)
  rcases le_total u v with f|f
  · rw [max_eq_right f] at high d
    rw [min_eq_left f] at low
    exact transition (altitude g.l g.r) g.near pu pv d high low
  rw [max_eq_left f] at high d
  rw [min_eq_right f] at low
  rw [←change_poles]
  exact transition (altitude g.l g.r) (by rw [sw];exact g.near) pv pu d high low

theorem all_heights (g : Window a h x y p q) (pu : 0<u) (pv : 0<v) :
    rigid (family a h x y u p q v) ∧
    Origin.scale + min (Center23.cost a h x y u p q v) (1.0072238254-Origin.scale)
      ≤ number (hull (family a h x y u p q v)) := by
  rcases dichotomy g pu pv with k|k
  · exact ⟨Shape13.trivial_rigid (by linarith only [k,Origin.scale_interval.2]),
      by linarith only [k,min_le_right (Center23.cost a h x y u p q v) (1.0072238254-Origin.scale)]⟩
  have ph : 0.0086≤h := by linarith only [tlo,abs_le.mp g.height]
  refine ⟨(Center22.graphic g.l g.r ph k).2,?_⟩
  exact (add_le_add_right (min_le_min le_rfl (by linarith
    : (1.0072238254:ℝ)-Origin.scale ≤ 1.00722384-Origin.scale)) Origin.scale).trans
    (Center23.stability g.l g.r ph k)

theorem regular_base (pu : 0<u) (pv : 0<v)
    (left : |x-0.5|≤0.00001 ∧ |y-0.288675135|≤0.00001)
    (right : |p-0.5|≤0.00001 ∧ |q-0.288675135|≤0.00001) :
    rigid (family 0.5 (T/2) x y u p q v) := by
  have g : Window 0.5 (T/2) x y p q := by
    refine ⟨?_,?_,by norm_num,by norm_num,left,right⟩ <;>linarith only [Ana12.t_sq]
  exact (all_heights g pu pv).1
#print axioms dichotomy
#print axioms all_heights
#print axioms regular_base
#print axioms upper_all
#print axioms tall
end Five.Center26
