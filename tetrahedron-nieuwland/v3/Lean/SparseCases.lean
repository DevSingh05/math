import SparseRows
noncomputable section
open Matrix
namespace Tetra
open Sparse
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem block_0101 (u v : Row) (a b : ℝ)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    ¬ grows ![![1,0,0,0],![0,1,0,0],![a,1-a,0,0],![b,1-b,0,0]] u v := by
  apply blocked ![a,1-a,0,0] ![b,1-b,0,0]
  · constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
  · constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
  · have e : (gram ![a,1-a,0,0] ![b,1-b,0,0]).det = 4*((2*a-1)^2+(2*b-1)^2+2*(a-b)^2) := by
      simp [gram,det_fin_three]
      ring
    rw [e]
    have hb := sub_nonneg.mpr b1
    positivity

theorem block_0123 (u v : Row) (a b : ℝ)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    ¬ grows ![![1,0,0,0],![0,1,0,0],![a,1-a,0,0],![0,0,b,1-b]] u v := by
  apply blocked ![a,1-a,0,0] ![0,0,b,1-b]
  · constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
  · constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
  · have e : (gram ![a,1-a,0,0] ![0,0,b,1-b]).det = 8*b*(2*a-1)^2*(1-b) := by
      simp [gram,det_fin_three]
      ring
    rw [e]
    have hb := sub_nonneg.mpr b1
    positivity

theorem block_0202 (u v : Row) (a b : ℝ)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    ¬ grows ![![1,0,0,0],![0,1,0,0],![a,0,1-a,0],![b,0,1-b,0]] u v := by
  apply blocked ![a,0,1-a,0] ![b,0,1-b,0]
  · constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
  · constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
  · have e : (gram ![a,0,1-a,0] ![b,0,1-b,0]).det = 8*a*b := by
      simp [gram,det_fin_three]
      ring
    rw [e]
    have hb := sub_nonneg.mpr b1
    positivity

theorem block_0203 (u v : Row) (a b : ℝ)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    ¬ grows ![![1,0,0,0],![0,1,0,0],![a,0,1-a,0],![b,0,0,1-b]] u v := by
  apply blocked ![a,0,1-a,0] ![b,0,0,1-b]
  · constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
  · constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
  · have e : (gram ![a,0,1-a,0] ![b,0,0,1-b]).det = 8*a*b*(a*(1-b)+b) := by
      simp [gram,det_fin_three]
      ring
    rw [e]
    have hb := sub_nonneg.mpr b1
    positivity

theorem block_0213 (u v : Row) (a b : ℝ)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    ¬ grows ![![1,0,0,0],![0,1,0,0],![a,0,1-a,0],![0,b,0,1-b]] u v := by
  apply blocked ![a,0,1-a,0] ![0,b,0,1-b]
  · constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
  · constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
  · have e : (gram ![a,0,1-a,0] ![0,b,0,1-b]).det = 16*a*b*(a*(1-b)+b) := by
      simp [gram,det_fin_three]
      ring
    rw [e]
    have hb := sub_nonneg.mpr b1
    positivity

theorem block_0223 (u v : Row) (a b : ℝ)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    ¬ grows ![![1,0,0,0],![0,1,0,0],![a,0,1-a,0],![0,0,b,1-b]] u v := by
  apply blocked ![a,0,1-a,0] ![0,0,b,1-b]
  · constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
  · constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
  · have e : (gram ![a,0,1-a,0] ![0,0,b,1-b]).det = 8*a^2*b*(1-b) := by
      simp [gram,det_fin_three]
      ring
    rw [e]
    have hb := sub_nonneg.mpr b1
    positivity

theorem block_2323 (u v : Row) (a b : ℝ)
    (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    ¬ grows ![![1,0,0,0],![0,1,0,0],![0,0,a,1-a],![0,0,b,1-b]] u v := by
  apply blocked ![0,0,a,1-a] ![0,0,b,1-b]
  · constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
  · constructor
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]
  · have e : (gram ![0,0,a,1-a] ![0,0,b,1-b]).det = 0 := by
      simp [gram,det_fin_three]
      ring
    rw [e]
#print axioms block_2323
#print axioms block_0101
#print axioms block_distinct
end Tetra
