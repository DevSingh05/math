import Passage26
import Center27Board
/-! A common horizontal tolerance for the apex and both moving pole
feet. Neither pole height has an upper or a lower cutoff. -/
noncomputable section
namespace Five.Center27
open Tetra FourVertex Oblique14 Box7
open Center26 (width)
set_option maxHeartbeats 5500000
set_option maxRecDepth 37000
variable {a h x y u p q v : ℝ}

theorem sorted (cap : h≤0.866025404) (close : width a h x y p q≤0.00001)
    (pu : 0<u) (seq : u≤v) (short : u≤0.645141) (top : v≤0.645366) :
    1.00722384 ≤ number (hull (family a h x y u p q v)) := by
  have pv := pu.trans_le seq
  rcases le_total 0.645275 v with b|b
  · exact Center26.transition cap close pu pv b top short
  rcases le_total u 0.6 with c|c
  · exact Center26.short cap (by linarith only [close]) pu pv c (by linarith only [b])
  exact full cap close pu seq (by norm_num;linarith only [c])
    (by norm_num;linarith only [short]) (by norm_num;linarith only [b])

theorem outside (cap : h≤0.866025404) (close : width a h x y p q≤0.00001)
    (pu : 0<u) (pv : 0<v) (off : min u v≤0.645141 ∨ 0.645366≤max u v) :
    1.00722384 ≤ number (hull (family a h x y u p q v)) := by
  rcases le_total 0.645366 (max u v) with high|high
  · exact Center26.tall cap close pu pv high
  rcases off with short|enough
  · rcases le_total u v with f|f
    · rw [max_eq_right f] at high
      rw [min_eq_left f] at short
      exact sorted cap close pu f short high
    rw [max_eq_left f] at high
    rw [min_eq_right f] at short
    rw [←Center26.change_poles]
    exact sorted cap (by rwa [Center26.sw]) pv f short high
  exact Center26.tall cap close pu pv enough

theorem all_heights (l : a^2+h^2≤1) (r : (1-a)^2+h^2≤1)
    (close : width a h x y p q≤0.00001) (pu : 0<u) (pv : 0<v) :
    rigid (family a h x y u p q v) ∧
    Origin.scale + min (Center23.cost a h x y u p q v) (1.00722384-Origin.scale)
      ≤ number (hull (family a h x y u p q v)) := by
  by_cases k : min u v≤0.645141 ∨ 0.645366≤max u v
  · have g := outside (Center26.altitude l r) close pu pv k
    exact ⟨Shape13.trivial_rigid (by linarith only [g,Origin.scale_interval.2]),
      by linarith only [g,min_le_right (Center23.cost a h x y u p q v) (1.00722384-Origin.scale)]⟩
  push Not at k
  have low := le_min_iff.mp k.1.le
  have high := max_le_iff.mp k.2.le
  simp only [width,max_le_iff,abs_le] at close
  have g : Passage17.dev x y u p q v ≤ 0.000113 := by
    simp only [Passage17.dev,Trial16.deviation,max_le_iff,abs_le]
    split_ands <;>linarith only [low,high,close]
  have ph : 0.0086≤h := by linarith only [close]
  have z := g.trans (Center22.floor h)
  exact ⟨(Center22.graphic l r ph z).2,Center23.stability l r ph z⟩

/-- All six horizontal coordinates can move independently, subject
to using a longest equatorial edge to set the scale. -/
theorem uniform (l : a^2+h^2≤1) (r : (1-a)^2+h^2≤1)
    (xa : |a-0.5|≤0.00001) (xh : |h-0.8660254|≤0.00001)
    (xx : |x-0.5|≤0.00001) (xy : |y-0.288675135|≤0.00001)
    (xp : |p-0.5|≤0.00001) (xq : |q-0.288675135|≤0.00001)
    (pu : 0<u) (pv : 0<v) :
    rigid (family a h x y u p q v) := by
  have g : width a h x y p q≤0.00001 := by
    simp only [width,max_le_iff]
    exact ⟨xa,by linarith only [abs_le.mp xh],xx,xy,xp,xq⟩
  exact (all_heights l r g pu pv).1
#print axioms full
#print axioms outside
#print axioms all_heights
#print axioms uniform
end Five.Center27
