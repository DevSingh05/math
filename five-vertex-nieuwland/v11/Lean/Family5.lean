import Translate5
import AxisLocal
import Certified
import SharpTransfer
noncomputable section
namespace Passage5
set_option maxRecDepth 16000
open Five Origin Nieuwland.Other.LowestNuTriangularBipyramid

theorem endpoints : 1.00722382534237159199565199348308 < Origin.scale ∧
    Origin.scale < 1.00722382534237159199565199348309 := Origin.scale_interval
theorem family (t : ℝ) (ht : 0 < t) :
    Origin.scale ≤ (Label.raw t).nieuwland ∧
    (t ≠ theta → Origin.scale < (Label.raw t).nieuwland) := by
  rw [Label.identified]
  exact Axis.axial verified t ht

theorem fixed_lower : Origin.scale ≤ polyhedron.nieuwland := by
  rw [Label.original]
  exact (family _ (by linarith [verified.height.1])).1

theorem gain {t : ℝ} (h : |t-theta| ≤ 0.0000002) :
    Origin.scale + |t-theta| / 100000 ≤ (Label.raw t).nieuwland := by
  rw [Label.identified]
  exact Axis.local_gain verified h

theorem forces_height (t : ℝ) (pt : 0 < t)
    (low : (Label.raw t).nieuwland ≤ Origin.scale) : t=theta := by
  by_contra ne
  exact not_lt_of_ge low ((family t pt).2 ne)
#print axioms family
#print axioms fixed_lower
#print axioms gain
#print axioms forces_height
end Passage5
