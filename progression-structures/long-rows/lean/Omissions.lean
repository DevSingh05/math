import Mathlib.Tactic

/-! Finite identities for thinning the row by whole blocks. -/
namespace OmittedBlocks
open Finset Real

theorem normalise {A B L : ℝ} (ha : 0 < A) (hb : 0 < B) :
    A^2 * B^2 * (L/(A*B))^2 = L^2 := by field_simp

theorem retain (S : Finset ℕ) (x : ℕ → ℝ) {D : ℝ} (hd : 0 ≤ D) (hl : (S.card:ℝ)*D ≤ ∑ i ∈ S, x i) :
    (S.card:ℝ)*D/2 ≤ ∑ i ∈ S with D/2 ≤ x i, x i := by
  have upper : ∑ i ∈ S with x i < D/2, x i ≤ (S.card:ℝ)*D/2 := by
    have hh := sum_le_sum (s:=S.filter (fun i => x i < D/2)) (g:=fun _ => D/2)
        fun i hi => (mem_filter.mp hi).2.le
    simp only [sum_const,nsmul_eq_mul] at hh
    have hc : ((S.filter (fun i => x i < D/2)).card:ℝ) ≤ S.card := by
        exact_mod_cast card_filter_le _ _
    linarith [mul_le_mul_of_nonneg_right hc hd]
  have hh := sum_filter_add_sum_filter_not S (fun i => D/2 ≤ x i) x
  simp only [not_le] at hh
  linarith

theorem exceptional {ι : Type*} (S : Finset ι) (v r : ι → ℝ) (p : ∀ i ∈ S, 0 ≤ v i)
    {t : ℝ} (ht : 0 < t) :
    t^2 * ∑ i ∈ S with t < |r i|, v i ≤ ∑ i ∈ S, v i * r i^2 := by
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun i => v i * r i^2) ?_) ?_
  · intro i hi
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [sq_abs] using pow_le_pow_left₀ ht.le ha.le 2) (p i hi)
  · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro i hi _
    exact mul_nonneg (p i hi) (sq_nonneg _)

theorem starts {ι : Type*} (s : Finset ι) (w e : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (u : ∀ i ∈ s, w i ≤ A)
    (he : ∀ i ∈ s, e i ≤ B)
    (h : 1/2 ≤ ∑ i ∈ s, w i * e i) :
    1/(2*A*B) ≤ s.card := by
  have hs : ∑ i ∈ s, w i*e i ≤ ∑ _i ∈ s, A*B := by
    refine sum_le_sum fun i hi => ?_
    exact (mul_le_mul_of_nonneg_left (he i hi) (hw i hi)).trans
       (mul_le_mul_of_nonneg_right (u i hi) hb.le)
  simp only [sum_const,nsmul_eq_mul] at hs
  apply (div_le_iff₀ (by positivity : 0 < 2*A*B)).mpr
  linarith

theorem repayment {R total part B : ℝ} (hh : 0 ≤ B) (ht : |total| ≤ B)
    (hp : |part| ≤ B) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (h : 3*B ≤ R - p*part) : B ≤ R ∧ total-R ≤ -B := by
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp hp).1 p0
  have hb := mul_le_mul_of_nonneg_right p1 hh
  constructor <;> linarith [(abs_le.mp ht).2]

end OmittedBlocks
#print axioms OmittedBlocks.normalise
#print axioms OmittedBlocks.retain
#print axioms OmittedBlocks.exceptional
#print axioms OmittedBlocks.starts
#print axioms OmittedBlocks.repayment
