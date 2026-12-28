import PeakGeometry

/-! The normalized edge condition describes precisely a similarity class.
Isometric copies may reverse orientation. -/
noncomputable section
namespace Tetra.Spike
open Real
set_option maxHeartbeats 1000000

theorem peak_iff_similar {P : I → Space} (ind : AffineIndependent ℝ P) :
    atPeak (normalized P) ↔
      ∃ (σ : Equiv.Perm I) (f : Motion),
        ∀ i, f (spike M i) = (longest P)⁻¹ • P (σ i) := by
  have pd : 0 < longest P := (lengths_pos ind).1.trans_le (lengths_pos ind).2
  have sc (σ : Equiv.Perm I) (i j : I) :
      dist ((longest P)⁻¹ • P (σ i)) ((longest P)⁻¹ • P (σ j))^2 =
        ordered (normalized P) σ i j := by
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (longest P)⁻¹)]
    simp only [ordered,normalized,div_eq_mul_inv,mul_comm]
  have original : Realizes (spikeEdges M) (spike M) :=
    fun i j => congrFun (congrFun (spike_edges M_root) i) j
  constructor
  · intro peak
    obtain ⟨σ,edges⟩ := peak_order (normalized_data P) peak
    let Q : I → Space := fun i => (longest P)⁻¹ • P (σ i)
    have rq : Realizes (spikeEdges M) Q := fun i j =>
      (sc σ i j).trans (congrFun (congrFun edges i) j)
    obtain ⟨f,eq⟩ := rigid (independent M_root (spike_edges M_root)) original rq
    exact ⟨σ,f,eq⟩
  · rintro ⟨σ,f,hf⟩
    have edges : ordered (normalized P) σ = spikeEdges M := by
      funext i j
      rw [← sc,← hf,← hf,f.isometry.dist_eq,original i j]
    refine ⟨σ,?_⟩
    rw [edges]
    norm_num [spikeEdges]

#print axioms peak_iff_similar
end Tetra.Spike
