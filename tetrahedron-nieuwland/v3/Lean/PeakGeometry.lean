import UpperGeometry
import LocalDefs
import Assemble

/-! Passage inequalities on a tetrahedron similar to the selected spike,
without a preferred labelling or length unit. -/
noncomputable section
namespace Tetra.Spike
open Real
set_option maxHeartbeats 1200000

theorem peak_order {E : Edges} (rd : RegularData E) (peak : atPeak E) :
    ∃ σ : Equiv.Perm I, ordered E σ = spikeEdges M := by
  obtain ⟨σ,h⟩ := peak
  let e := ordered E σ
  have re : RegularData e := data_order rd σ
  change e 0 3 = 1 ∧ e 1 3 = 1 ∧ e 2 3 = 1 ∧
    e 0 1 = M ∧ e 0 2 = M ∧ e 1 2 = M at h
  obtain ⟨a,b,c,d,f,g⟩ := h
  refine ⟨σ,show e = spikeEdges M from ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spikeEdges,re.1,re.2 1 0,re.2 2 0,re.2 2 1,re.2 3 0,re.2 3 1,re.2 3 2,a,b,c,d,f,g]

theorem normalized_data (P : I → Space) : RegularData (normalized P) := by
  constructor
  · intro i; simp [normalized]
  · intro i j; unfold normalized; rw [dist_comm]

theorem peak_ratio {P : I → Space} (ind : AffineIndependent ℝ P)
    (peak : atPeak (normalized P)) : shortest P / longest P = √M := by
  obtain ⟨σ,he⟩ := peak_order (normalized_data P) peak
  have edge (i j : I) :
      (dist (P (σ i)) (P (σ j))/longest P)^2 = spikeEdges M i j :=
    congrFun (congrFun he i) j
  have hm : 0 ≤ M := by linarith [M_root.lo]
  have hl : 0 < longest P := (lengths_pos ind).1.trans_le (lengths_pos ind).2
  have small : dist (P (σ 0)) (P (σ 1))/longest P = √M :=
    (sq_eq_sq₀ (div_nonneg dist_nonneg hl.le) (Real.sqrt_nonneg _)).mp (by
      rw [edge,Real.sq_sqrt hm]
      norm_num [spikeEdges])
  apply le_antisymm
  · exact (div_le_div_of_nonneg_right (lengths_bound (P:=P)
      (σ.injective.ne (by decide : (0:I)≠1))).1 hl.le).trans_eq small
  obtain ⟨i,j,n,eq⟩ := min_real P
  have low : M ≤ spikeEdges M (σ.symm i) (σ.symm j) := by
    rw [spikeEdges,ite_eq_right (σ.symm.injective.ne n)]
    split <;> linarith [M_root.hi]
  rw [← edge,Equiv.apply_symm_apply,Equiv.apply_symm_apply,eq] at low
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (div_nonneg (lengths_pos ind).1.le hl.le)).mp
    (by rwa [Real.sq_sqrt hm])

theorem peak_bound {P : I → Space} (ind : AffineIndependent ℝ P)
    (peak : atPeak (normalized P)) : bound P = scale M := by
  rw [bound,peak_ratio ind peak]
  exact at_root M_root

theorem peak_example {m : ℝ} {P : I → Space} (hm : Root m)
    (he : eucl P = spikeEdges m) : atPeak (normalized P) := by
  have norm : normalized P = spikeEdges m := by
    rw [← he]
    funext i j
    simp only [normalized,eucl,(spike_lengths hm he).2,div_one]
  rw [norm,unique hm M_root]
  refine ⟨Equiv.refl _,?_⟩
  norm_num [ordered,spikeEdges]

theorem growth_of_peak {P : I → Space} {s : ℝ} (peak : atPeak (normalized P))
    (h : PassageAt P s) (gt : scale M < s) : ∃ W u v, stochastic W ∧ grows M W u v := by
  obtain ⟨σ,he⟩ := peak_order (normalized_data P) peak
  exact growth_of_normalized M_root σ (d:=longest P) he h gt

#print axioms peak_ratio
#print axioms peak_bound
#print axioms peak_example
#print axioms growth_of_peak
end Tetra.Spike
