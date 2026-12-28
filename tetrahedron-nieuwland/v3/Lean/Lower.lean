import Strict
import KernelCert

namespace Tetra
/-- The quantitative lower bound for an arbitrary nondegenerate tetrahedron. -/
theorem stability (P : I → Space) (ind : AffineIndependent ℝ P) :
    2*Real.sqrt 3 - Real.sqrt 6 + Spike.C * (1-shortest P/longest P) ≤ nieuwland P :=
  (from_cover Far.roots_valid P ind).1

/-- Every strictly smaller positive scale admits a straight passage. -/
theorem straight_passage (P : I → Space) (ind : AffineIndependent ℝ P)
    (s : ℝ) (p : 0 < s)
    (lt : s < 2*Real.sqrt 3 - Real.sqrt 6 + Spike.C * (1-shortest P/longest P)) :
    PassageAt P s :=
  (from_cover Far.roots_valid P ind).2 s p lt

theorem tetrahedron_conjecture (P : I → Space) (ind : AffineIndependent ℝ P) :
    2*Real.sqrt 3 - Real.sqrt 6 ≤ nieuwland P :=
  (bound_ge ind).trans (stability P ind)

/-- The previous rational coefficient is a strict underestimate. -/
theorem rational_improvement (P : I → Space) (ind : AffineIndependent ℝ P) :
    goal + (1-shortest P/longest P)/20 ≤ nieuwland P := by
  obtain ⟨p,b⟩ := lengths_pos ind
  have l : shortest P/longest P ≤ 1 := (div_le_one (p.trans_le b)).mpr b
  have h : goal + Spike.C * (1-shortest P/longest P) ≤ nieuwland P := stability P ind
  linarith only [h,mul_le_mul_of_nonneg_right
    (show (1:ℝ)/20 ≤ Spike.C from by linarith [Spike.precise]) (sub_nonneg.mpr l)]

theorem equality_shape (P : I → Space) (ind : AffineIndependent ℝ P)
    (short : shortest P < longest P) (tight : nieuwland P ≤ bound P) :
    Spike.atPeak (normalized P) := by
  obtain ⟨s,p,h,w⟩ := assemble Far.roots_valid P ind
  have pos := lt_of_lt_of_le (show 0 < goal by linarith [target_positive]) ((bound_ge ind).trans p)
  exact w short ((lower_from_weak ind pos (weak_of_fit ind (e:=eucl P) (fun i j => rfl) h)).trans tight)

#print axioms equality_shape
#print axioms rational_improvement
theorem equality_requires_regular (P : I → Space) (ind : AffineIndependent ℝ P)
    (h : nieuwland P = 2*Real.sqrt 3 - Real.sqrt 6) :
    ∀ i j, i ≠ j → dist (P i) (P j) = longest P := by
  obtain ⟨p,b⟩ := lengths_pos ind
  change nieuwland P = goal at h
  have l : 1 ≤ shortest P/longest P := by linarith [rational_improvement P ind]
  have t := (le_div_iff₀ (p.trans_le b)).mp l
  intro i j n
  obtain ⟨lo,hi⟩ := lengths_bound (P:=P) n
  exact le_antisymm hi ((one_mul _).symm.le.trans (t.trans lo))

#print axioms stability
#print axioms straight_passage
#print axioms tetrahedron_conjecture
#print axioms equality_requires_regular
end Tetra
