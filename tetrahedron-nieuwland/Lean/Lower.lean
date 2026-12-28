import Strict
import KernelCert

namespace Tetra
/-- The quantitative lower bound for an arbitrary nondegenerate tetrahedron. -/
theorem stability (P : I → Space) (ind : AffineIndependent ℝ P) :
    2*Real.sqrt 3 - Real.sqrt 6 + (1-shortest P/longest P)/3700 ≤ nieuwland P :=
  (from_cover Far.roots_valid P ind).1

/-- Every strictly smaller positive scale admits a straight passage. -/
theorem straight_passage (P : I → Space) (ind : AffineIndependent ℝ P)
    (s : ℝ) (p : 0 < s)
    (lt : s < 2*Real.sqrt 3 - Real.sqrt 6 + (1-shortest P/longest P)/3700) :
    PassageAt P s :=
  (from_cover Far.roots_valid P ind).2 s p lt

theorem tetrahedron_conjecture (P : I → Space) (ind : AffineIndependent ℝ P) :
    2*Real.sqrt 3 - Real.sqrt 6 ≤ nieuwland P :=
  (bound_ge ind).trans (stability P ind)

theorem equality_requires_regular (P : I → Space) (ind : AffineIndependent ℝ P)
    (h : nieuwland P = 2*Real.sqrt 3 - Real.sqrt 6) :
    ∀ i j, i ≠ j → dist (P i) (P j) = longest P := by
  obtain ⟨p,b⟩ := lengths_pos ind
  have l : 1 ≤ shortest P/longest P := by linarith [stability P ind]
  have t := (le_div_iff₀ (p.trans_le b)).mp l
  intro i j n
  obtain ⟨lo,hi⟩ := lengths_bound (P:=P) n
  exact le_antisymm hi ((one_mul _).symm.le.trans (t.trans lo))

#print axioms stability
#print axioms straight_passage
#print axioms tetrahedron_conjecture
#print axioms equality_requires_regular
end Tetra
