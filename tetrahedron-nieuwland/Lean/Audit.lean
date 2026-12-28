import Passage
import KernelReject

/-! Independent restatement with explicit quantifiers and no local geometric aliases.
These checks break if the body, projection, placement restrictions or scale domain drift. -/
noncomputable section
namespace IndependentCheck
open Real

def limit (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let S := convexHull ℝ (Set.range P)
  let xy : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun v => (v 0, v 1)
  sSup {r : ℝ | 0 < r ∧
    ∃ (F G : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) (t : ℝ × ℝ),
      0 < LinearMap.det F.linearIsometryEquiv.toLinearMap ∧
      0 < LinearMap.det G.linearIsometryEquiv.toLinearMap ∧
      ∀ v ∈ xy '' (G '' S), r • v + t ∈ interior (xy '' (F '' S))}

theorem audit (P : Fin 4 → EuclideanSpace ℝ (Fin 3)) (ind : AffineIndependent ℝ P) :
    2*√3-√6 ≤ limit P ∧
    (limit P = 2*√3-√6 ↔
      ∀ i j k l, i ≠ j → k ≠ l → dist (P i) (P j) = dist (P k) (P l)) := by
  have same : limit P = Tetra.nieuwland P := rfl
  rw [same,Tetra.minimum_iff P ind]
  refine ⟨Tetra.tetrahedron_conjecture P ind,?_,?_⟩
  · intro h i j k l a b
    rw [h i j a,h k l b]
  · intro h i j a
    obtain ⟨k,l,ne,eq⟩ := Tetra.max_real P
    exact (h i j k l a ne).trans eq

open Tetra Tetra.Sanity

/-- Exact adjacent rationals separated by one unit in the thirtieth decimal. -/
def below : ℝ := 1.014611872354576488857608608305
def above : ℝ := 1.014611872354576488857608608306

theorem bracket : below < goal ∧ goal < above := by
  have q := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have p := Real.sqrt_nonneg 2
  have h : 1.41421356237309504880168872420969807 < √2 := by nlinarith
  have k : √2 < 1.41421356237309504880168872420969808 := by nlinarith
  have l : below^2 < goal^2 := by
    rw [goal_square]
    unfold below
    linarith only [k]
  have u : goal^2 < above^2 := by
    rw [goal_square]
    unfold above
    linarith only [h]
  exact ⟨(sq_lt_sq₀ (by unfold below; norm_num) (by linarith [target_positive])).mp l,
    (sq_lt_sq₀ (by linarith [target_positive]) (by unfold above; norm_num)).mp u⟩

theorem exact_boundary :
    Transit regular below ∧ ¬Transit regular goal ∧ ¬Transit regular above ∧
    Transit right above ∧ above - below = (1:ℝ)/10^30 := by
  have h : nieuwland regular = goal := minimum_attained
  have lo : 0 < below := by unfold below; norm_num
  have hi : 0 < above := by unfold above; norm_num
  have qr := bracket
  have delta : above - below = (1:ℝ)/10^30 := by unfold above below; norm_num
  refine ⟨(transit_iff regular_independent).mpr ⟨lo,qr.1.trans_eq h.symm⟩,
    fun t => ?_,fun t => ?_,?_,delta⟩
  · exact lt_irrefl _ (((transit_iff regular_independent).mp t).2.trans_eq h)
  · exact (not_lt.mpr qr.2.le) (((transit_iff regular_independent).mp t).2.trans_eq h)
  · apply guaranteed_transit right right_independent above hi
    change above < bound right
    rw [right_bound]
    linarith [qr.1]

#print axioms audit
#print axioms exact_boundary
end IndependentCheck
