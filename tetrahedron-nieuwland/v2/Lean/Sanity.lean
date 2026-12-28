import SanityExamples
import SanityTransit
noncomputable section
namespace Tetra.Sanity
set_option maxHeartbeats 1600000

/-- Strict inclusion at a positive scale guarantees the same for all smaller positive scales. -/
theorem reduce_scale {P : I → Space} {s r : ℝ} (h : PassageAt P s)
    (p : 0 < r) (lt : r < s) : PassageAt P r := by
  obtain ⟨ps,f,g,t,fp,gp,fit⟩ := h
  obtain ⟨z,hz⟩ : (shadow P g).Nonempty := by
    rw [shadow_hull]
    exact ⟨_,subset_convexHull ℝ _ (Set.mem_range_self (0:I))⟩
  let a := s • z + t
  have ha : a ∈ interior (shadow P f) := fit z hz
  have b : 0 < 1-r/s := sub_pos.mpr ((div_lt_one ps).mpr lt)
  refine ⟨p,f,g,(r/s) • t + (1-r/s) • a,fp,gp,?_⟩
  intro x hx
  have inside := (shadow_convex P f).combo_self_interior_mem_interior
    (interior_subset (fit x hx)) ha (div_pos p ps).le b (by ring)
  rwa [smul_add,smul_smul,div_mul_cancel₀ _ ps.ne',add_assoc] at inside

theorem passage_iff {P : I → Space} (h : AffineIndependent ℝ P) {s : ℝ} :
    PassageAt P s ↔ 0 < s ∧ s < nieuwland P := by
  refine ⟨fun k => ⟨k.1, strict_only h k⟩,?_⟩
  rintro ⟨pos,lt⟩
  have nonempty : {r | PassageAt P r}.Nonempty := by
    refine ⟨1,straight_passage P h 1 (by norm_num) ?_⟩
    exact target_positive.trans_le (bound_ge h)
  obtain ⟨r,k,hr⟩ := exists_lt_of_lt_csSup nonempty lt
  exact reduce_scale k pos hr

/-- A genuine bore and motion also imply the original strict-shadow predicate. -/
theorem of_transit {P : I → Space} {s : ℝ} (h : Transit P s) : PassageAt P s := by
  obtain ⟨pos,f,g,t,U,ε,R,fp,gp,ep,_,_,_,inc,tube,_⟩ := h
  refine ⟨pos,f,g,t,fp,gp,?_⟩
  rintro x ⟨_,⟨p,hp,rfl⟩,rfl⟩
  apply inc
  apply subset_closure
  rw [← drop_axis g s t 0 p]
  exact tube p hp 0 _ (by simpa using ep.le)

theorem transit_iff {P : I → Space} (h : AffineIndependent ℝ P) {s : ℝ} :
    Transit P s ↔ 0 < s ∧ s < nieuwland P :=
  Iff.trans ⟨of_transit,transit⟩ (passage_iff h)

theorem concrete_tests :
    Transit regular 1.0146 ∧ Transit right (goal+1/5000) ∧
    ¬ Transit regular (nieuwland regular) ∧ ¬ Transit right (nieuwland right) ∧
    ¬ Transit right 0 ∧ ¬ Transit (fun _ => 0) 1 :=
  ⟨transit regular_pass,transit right_pass,
   fun h => endpoint_excluded regular_independent (of_transit h),
   fun h => endpoint_excluded right_independent (of_transit h),
   fun h => reject_zero right 0 le_rfl (of_transit h),
   fun h => reject_collapsed 1 (of_transit h)⟩

#print axioms transit_iff
#print axioms concrete_tests
end Tetra.Sanity
