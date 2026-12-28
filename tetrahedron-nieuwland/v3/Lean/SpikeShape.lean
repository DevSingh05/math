import FitGrowth
import SpikeDefs
import SharpNumber

/-! A normalized tetrahedron with an equilateral base and three unit
spokes. The Gram matrix on the spokes is positive definite for 0 < m < 1. -/
noncomputable section
namespace Tetra.Spike
open Real

set_option maxHeartbeats 1800000

def spikeEdges (m : ℝ) : Edges := fun i j =>
  if i=j then 0 else if i=3 ∨ j=3 then 1 else m

theorem regular_data (m : ℝ) : RegularData (spikeEdges m) := by
  constructor
  · intro i; simp [spikeEdges]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [spikeEdges]

/-- For zero-sum weights the squared length splits into positive products. -/
theorem energy_spike {m : ℝ} {w : Row} (hw : ∑ i, w i = 0) :
    energy (spikeEdges m) w = m/2*((w 0)^2+(w 1)^2+(w 2)^2)+(1-m/2)*(w 3)^2 := by
  rw [Fin.sum_univ_four] at hw
  rw [six (regular_data m)]
  norm_num [spikeEdges]
  rw [show w 3 = -(w 0+w 1+w 2) by linarith only [hw]]
  ring

theorem independent {m : ℝ} {P : I → Space} (hm : Root m)
    (he : eucl P = spikeEdges m) : AffineIndependent ℝ P := by
  have real : Realizes (spikeEdges m) P := by rw [← he]; exact fun _ _ => rfl
  apply (affineIndependent_iff_of_fintype ℝ P).mpr
  intro w hw eq
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at eq
  have zero : energy (spikeEdges m) w = 0 := by
    rw [Expansion.energy_eq real w hw]
    change ‖∑ i, w i • P i‖^2 = 0
    rw [eq,norm_zero]
    norm_num
  rw [energy_spike hw] at zero
  have pos : 0 < m/2 := by linarith [hm.lo]
  have high : 0 ≤ (1-m/2)*(w 3)^2 :=
    mul_nonneg (by linarith [hm.hi]) (sq_nonneg _)
  have bound : (w 0)^2+(w 1)^2+(w 2)^2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith only [zero,high]) pos
  rw [Fin.sum_univ_four] at hw
  have a : w 0 = 0 := by nlinarith [sq_nonneg (w 1),sq_nonneg (w 2)]
  have b : w 1 = 0 := by nlinarith [sq_nonneg (w 0),sq_nonneg (w 2)]
  have c : w 2 = 0 := by nlinarith [sq_nonneg (w 0),sq_nonneg (w 1)]
  have d : w 3 = 0 := by linarith only [a,b,c,hw]
  intro i
  fin_cases i <;> assumption

/-- The base has circumradius √(m/3), and the apex is directly above its
center. The height is chosen so that the spokes have length one. -/
def spike (m : ℝ) : I → Space :=
  place3 ![√(m/3),-√(m/3)/2,-√(m/3)/2,0]
         ![0,√m/2,-√m/2,0] ![0,0,0,√(1-m/3)]

theorem spike_edges {m : ℝ} (hm : Root m) : eucl (spike m) = spikeEdges m := by
  have a : (√(m/3))^2 = m/3 := Real.sq_sqrt (by linarith [hm.lo])
  have b : (√m)^2 = m := Real.sq_sqrt (by linarith [hm.lo])
  have c : (√(1-m/3))^2 = 1-m/3 := Real.sq_sqrt (by linarith [hm.hi])
  suffices h : View (spikeEdges m) ![√(m/3),-√(m/3)/2,-√(m/3)/2,0]
      ![0,√m/2,-√m/2,0] ![0,0,0,√(1-m/3)] by
    exact funext fun i => funext fun j => actual h i j
  generalize √(m/3) = u at a ⊢
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [spikeEdges] <;>
    linarith only [a,b,c]

theorem spike_lengths {m : ℝ} {P : I → Space} (hm : Root m)
    (he : eucl P = spikeEdges m) : shortest P = √m ∧ longest P = 1 := by
  have edge (i j : I) : dist (P i) (P j)^2 = spikeEdges m i j :=
    congrFun (congrFun he i) j
  have h0 : 0 < m := by linarith [hm.lo]
  have h1 : m ≤ 1 := by linarith [hm.hi]
  have bounds (i j : I) (ne : i ≠ j) :
      √m ≤ dist (P i) (P j) ∧ dist (P i) (P j) ≤ 1 := by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg,
        ← sq_le_sq₀ dist_nonneg zero_le_one,Real.sq_sqrt h0.le,edge]
    simp only [spikeEdges,ite_eq_right ne,one_pow]
    split <;> exact ⟨by linarith,by linarith⟩
  have small : dist (P 0) (P 1) = √m :=
    (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp (by
      rw [edge,Real.sq_sqrt h0.le]
      norm_num [spikeEdges])
  have big : dist (P 0) (P 3) = 1 :=
    (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [edge]; norm_num [spikeEdges])
  obtain ⟨i,j,ne,eq⟩ := min_real P
  obtain ⟨k,l,nf,ef⟩ := max_real P
  constructor
  · exact le_antisymm ((lengths_bound (P:=P) (by decide : (0:I) ≠ 1)).1.trans_eq small)
      ((bounds i j ne).1.trans_eq eq)
  · exact le_antisymm (ef.ge.trans (bounds k l nf).2)
      (big.ge.trans (lengths_bound (P:=P) (by decide : (0:I) ≠ 3)).2)

theorem spike_exists {m : ℝ} (hm : Root m) :
    ∃ P : I → Space, eucl P = spikeEdges m ∧ AffineIndependent ℝ P ∧
      shortest P = √m ∧ longest P = 1 :=
  ⟨spike m,spike_edges hm,independent hm (spike_edges hm),spike_lengths hm (spike_edges hm)⟩

#print axioms spike_exists
end Tetra.Spike
