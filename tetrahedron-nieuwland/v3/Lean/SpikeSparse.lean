import SparseBase
import SpikeDefs
noncomputable section
namespace Tetra.Spike.Reduce
open Tetra Tetra.Sparse
set_option maxHeartbeats 3000000

/-! Adapt the six-entry reduction in the tetrahedron proof (Sparse.lean)
to the positive form associated with this nonregular pyramid. -/
def cov (r : ℝ) (x y : Row) :=
    (x 0-x 3)*(y 0-y 3)+(x 1-x 3)*(y 1-y 3)+(x 2-x 3)*(y 2-y 3) +
    ((r-2)/(6-2*r))*(x 0+x 1+x 2-3*x 3)*(y 0+y 1+y 2-3*y 3)

def combo (x y : Row) (a b : ℝ) : Row := fun i => a*x i+b*y i

theorem mv_lin (m : Mat) (x y : Row) (a b : ℝ) :
    mv m (combo x y a b) = combo (mv m x) (mv m y) a b := by
  funext i
  simp only [mv,combo,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _; ring

theorem cv_lin (r : ℝ) (x y z w : Row) (a b : ℝ) :
    cov r (combo x y a b) (combo z w a b) =
      a^2*cov r x z + a*b*(cov r x w + cov r y z) + b^2*cov r y w := by
  simp only [cov,combo]
  ring

def sl (r : ℝ) (W : Mat) (x y : Row) : Scalar where
  toFun d := cov r (mv W x) (mv d y)
  map_add' a b := by
    simp only [cov,mv,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    simp only [cov,mv,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,← Finset.mul_sum]
    ring

theorem var_nonneg {r : ℝ} (hr : Root r) (x : Row) : 0 ≤ F r x := by
  let w := -((r-2)/(6-2*r))
  let t := 1+3*((r-2)/(6-2*r))
  have hw : 0 ≤ w :=
    neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [hr.hi]) (by linarith [hr.hi]))
  have ht : 0 ≤ t := by
    unfold t
    have d : 0 < 6-2*r := by linarith [hr.hi]
    rw [← mul_div_assoc,← sub_neg_eq_add,sub_nonneg,neg_le]
    exact (le_div_iff₀ d).mpr (by linarith [hr.lo])
  have h : F r x = w*((x 0-x 1)^2+(x 0-x 2)^2+(x 1-x 2)^2) +
          t*((x 0-x 3)^2+(x 1-x 3)^2+(x 2-x 3)^2) := by
    unfold w t F
    ring
  rw [h]
  positivity

theorem gain (r : ℝ) (W d : Mat) (z : Row) (t : ℝ) :
    F r (mv (W+t • d) z) = F r (mv W z) +
      2*t*cov r (mv W z) (mv d z) + t^2 * F r (mv d z) := by
  have h : mv (W+t • d) z = combo (mv W z) (mv d z) 1 t := by
    funext i
    simp [mv,combo,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  rw [h]
  generalize mv W z = x
  generalize mv d z = y
  simp only [F,cov,combo]
  ring

theorem reduce {r : ℝ} (hr : Root r) (W : Mat) (u v : Row) (hw : stochastic W) (g : Spike.grows r W u v)
    (big : 6 < (active W).card) :
    ∃ T : Mat, stochastic T ∧ Spike.grows r T u v ∧ (active T).card < (active W).card := by
  obtain ⟨d,nz,supp,h,f,l,k⟩ := direction W big (sl r W u u - sl r W v v)
    (sl r W u v + sl r W v u) (sl r W u u)
  obtain ⟨t,ht,hT,small⟩ := step W d hw nz supp h
  refine ⟨_,hT,?_,small⟩
  change cov r (mv W u) (mv d u) - cov r (mv W v) (mv d v) = 0 at f
  change cov r (mv W u) (mv d v) + cov r (mv W v) (mv d u) = 0 at l
  change 0 ≤ cov r (mv W u) (mv d u) at k
  intro a b hne
  let z := combo u v a b
  have pos : 0 ≤ cov r (mv W z) (mv d z) := by
    unfold z
    rw [mv_lin,mv_lin,cv_lin,l,← sub_eq_zero.mp f,mul_zero,add_zero]
    positivity
  apply lt_of_lt_of_le (g a b hne)
  change F r (mv W z) ≤ F r (mv (W+t • d) z)
  rw [gain r]
  exact le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (var_nonneg hr _)))



theorem sparsify {r : ℝ} (hr : Root r) (W : I → Row) (u v : Row) (hw : stochastic W) (g : Spike.grows r W u v) :
    ∃ T : I → Row, stochastic T ∧ (active T).card ≤ 6 ∧ Spike.grows r T u v := by
  classical
  let S (n : ℕ) := ∃ M, stochastic M ∧ Spike.grows r M u v ∧ (active M).card = n
  have ex : ∃ n, S n := ⟨_,W,hw,g,rfl⟩
  obtain ⟨M,hm,hg,eq⟩ := Nat.find_spec ex
  refine ⟨M,hm,?_,hg⟩
  by_contra! ht
  obtain ⟨N,hn,gn,lt⟩ := reduce hr M u v hm hg ht
  have hle := Nat.find_min' ex (show S (active N).card from ⟨N,hn,gn,rfl⟩)
  omega

#print axioms sparsify
end Tetra.Spike.Reduce
