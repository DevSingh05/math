import Passage23
import Center24Tilt
import Center24Witness
/-! In the central region every host at the comparison scale needs
at least four points. Both views must separate the projected poles. -/
noncomputable section
namespace Five.Center24
open Tetra FourVertex Real Tetra.Expansion Oblique14
open scoped RealInnerProductSpace
set_option maxHeartbeats 5100000
set_option maxRecDepth 35000
variable {P : Solid} {A B C D : Space} {s : ℝ} {t : Plane} {I : Finset Vertex}
variable {a h x y u p q v : ℝ}

theorem essential (m : Near a h x y u p q v) (large : 1.007≤s)
    (ab : Ortho2 A B) (cd : Ortho2 C D)
    (fit : Triple22.fit (panel (family a h x y u p q v) A B)
      (shot C D ∘ family a h x y u p q v) s) :
    let P := family a h x y u p q v
    ∃ I : Finset Vertex, 4≤I.card ∧ opening P A B I=panel P A B ∧
      ∀ j∈I, shot A B (P j) ∉ opening P A B (I.erase j) := by
  classical
  intro P
  let S := Finset.univ.filter (fun I => opening P A B I=panel P A B)
  have ne : S.Nonempty := by
    refine ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    simp [opening,panel,Set.image_univ]
  obtain ⟨I,g,k⟩ := S.exists_min_image Finset.card ne
  have e := (Finset.mem_filter.mp g).2
  refine ⟨I,four m large ⟨A,B,C,D,ab,cd,?_⟩,e,?_⟩
  · rw [show opening (family a h x y u p q v) A B I=_ from e]
    exact fit
  intro j hj bad
  apply (Finset.card_lt_card (Finset.erase_ssubset hj)).not_ge
  apply k
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rw [←e]
  apply Set.Subset.antisymm
  · exact convexHull_mono (Set.image_mono (Finset.erase_subset j I))
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨i,hi,rfl⟩
  by_cases eq : i=j
  · subst i;exact bad
  exact subset_convexHull ℝ _ ⟨i,Finset.mem_erase.mpr ⟨eq,hi⟩,rfl⟩

theorem comparison (m : Near a h x y u p q v) (l : a^2+h^2≤1) (b : (1-a)^2+h^2≤1) :
    let P := family a h x y u p q v
    Triple22.full_test P Origin.scale ∧
    ∀ A B C D, Ortho2 A B → Ortho2 C D →
      Triple22.fit (panel P A B) (shot C D ∘ P) Origin.scale →
      0.525^2 < Add18.sq A B (P 4-P 3) ∧
      ∀ I : Finset Vertex, I.Nonempty → I.card≤3 → Center23.gap P A B (↑I) 0.000032 := by
  intro P
  have ps : 1.007223≤Origin.scale := by linarith only [Origin.scale_interval.1]
  have high : 1.007≤Origin.scale := by linarith only [ps]
  constructor
  · have k := m.poles
    simp only [Passage17.dev,Trial16.deviation,max_le_iff,abs_le] at k
    have F : Meter.Full P := Oblique14.full (by linarith only [m.low]) (by linarith only [k])
    exact (Triple22.bound F (by linarith only [ps])).mp
      (Center22.comparison l b (by linarith only [m.low]) (m.poles.trans (Center22.floor h))).1
  intro A B C D ab cd fit
  refine ⟨(host m high ab cd fit).1,?_⟩
  intro I ne sm
  obtain ⟨z,u,i,w⟩ := loss m high ab cd sm ne fit
  refine ⟨z,u,i,?_⟩
  intro j k
  unfold P
  linarith only [w j k,Origin.scale_interval.1]
#print axioms essential
#print axioms comparison
#print axioms triangle
#print axioms host
end Five.Center24
