import FiveNeeded22
/-! Lift the obstruction to deleting a vertex back to the original hull. -/
noncomputable section
namespace Five.Pentagon22
open Tetra FourVertex Tetra.Expansion Oblique14 Triple22
open scoped RealInnerProductSpace
set_option maxHeartbeats 4100000
set_option maxRecDepth 26000

theorem extreme : Passage5.Extreme P := by
  let L : Space →ₗ[ℝ] Plane := (innerₗ Space A).prod (innerₗ Space B)
  have eq (i) : L (P i)=H i := frames.2.2.1 i
  intro i hi
  apply exposed i
  rw [←eq]
  have g : L (P i) ∈ L '' convexHull ℝ (Set.range (P ∘ i.succAbove)) := ⟨_,hi,rfl⟩
  rw [LinearMap.image_convexHull] at g
  apply convexHull_mono _ g
  rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
  exact ⟨i.succAbove j,Fin.succAbove_ne i j,(eq _).symm⟩

theorem witness :
    Meter.Full P ∧ Passage5.Extreme P ∧
    (∃ a b c d, Ortho2 a b ∧ Ortho2 c d ∧
      IsGreatest {s | fit (panel P a b) (fun i => shot c d (P i)) s} (2067/1915) ∧
      ∀ k : Vertex, ∀ s, fit (convexHull ℝ ((shot a b ∘ P) '' {i | i≠k}))
        (fun i => shot c d (P i)) s → s<1) := by
  refine ⟨Oblique14.full (by norm_num) (by norm_num),extreme,A,B,C,D,frames.1,frames.2.1,?_⟩
  have l : shot A B ∘ P=H := funext frames.2.2.1
  have u : (fun i => shot C D (P i))=V := funext frames.2.2.2
  rw [l,u]
  change IsGreatest {s | fit (convexHull ℝ (Set.range (shot A B ∘ P))) V s} _ ∧ _
  rw [l];exact ⟨all_five.1,all_five.2.1⟩
#print axioms extreme
#print axioms witness
end Five.Pentagon22
