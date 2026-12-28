import SparseBase
noncomputable section
namespace Tetra
namespace Sparse
set_option maxHeartbeats 1200000

def cov (x y : Row) := 4*(∑ i, x i*y i) - (∑ i, x i)*(∑ i, y i)

def combo (x y : Row) (a b : ℝ) : Row := fun i => a*x i+b*y i

theorem mv_lin (m : Mat) (x y : Row) (a b : ℝ) :
    mv m (combo x y a b) = combo (mv m x) (mv m y) a b := by
  funext i
  simp only [mv,combo,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _; ring

theorem cv_lin (x y z w : Row) (a b : ℝ) :
    cov (combo x y a b) (combo z w a b) =
      a^2*cov x z + a*b*(cov x w + cov y z) + b^2*cov y w := by
  simp only [cov,combo,Fin.sum_univ_four]
  ring

def sl (W : Mat) (x y : Row) : Scalar where
  toFun d := cov (mv W x) (mv d y)
  map_add' a b := by
    simp only [cov,mv,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    simp only [cov,mv,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,← Finset.mul_sum]
    have h : ∀ i, (∑ j, W i j * x j) * (c * (∑ j, a i j * y j)) =
       c*((∑ j, W i j * x j)*(∑ j, a i j * y j)) := by intro i; ring
    simp_rw [h,← Finset.mul_sum]
    ring

theorem var_nonneg (x : Row) : 0 ≤ variance x := by
  simp only [variance, Fin.sum_univ_four]
  nlinarith only [sq_nonneg (x 0-x 1),sq_nonneg (x 0-x 2),sq_nonneg (x 0-x 3),
    sq_nonneg (x 1-x 2),sq_nonneg (x 1-x 3),sq_nonneg (x 2-x 3)]

theorem gain (W d : Mat) (z : Row) (t : ℝ) :
    variance (mv (W+t • d) z) = variance (mv W z) +
      2*t*cov (mv W z) (mv d z) + t^2 * variance (mv d z) := by
  have h : mv (W+t • d) z = combo (mv W z) (mv d z) 1 t := by
    funext i
    simp [mv,combo,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  rw [h]
  generalize mv W z = x
  generalize mv d z = y
  simp only [variance,cov,combo, Fin.sum_univ_four]
  ring

theorem next (W : Mat) (u v : Row) (hw : stochastic W) (g : grows W u v)
    (big : 6 < (active W).card) :
    ∃ T : Mat, stochastic T ∧ grows T u v ∧ (active T).card < (active W).card := by
  obtain ⟨d,nz,supp,h,f,l,k⟩ := direction W big (sl W u u - sl W v v)
    (sl W u v + sl W v u) (sl W u u)
  obtain ⟨t,ht,hT,small⟩ := step W d hw nz supp h
  refine ⟨_,hT,?_,small⟩
  change cov (mv W u) (mv d u) - cov (mv W v) (mv d v) = 0 at f
  change cov (mv W u) (mv d v) + cov (mv W v) (mv d u) = 0 at l
  change 0 ≤ cov (mv W u) (mv d u) at k
  intro a b hne
  let z := combo u v a b
  have pos : 0 ≤ cov (mv W z) (mv d z) := by
    unfold z
    rw [mv_lin,mv_lin,cv_lin,l,← sub_eq_zero.mp f,mul_zero,add_zero]
    positivity
  apply lt_of_lt_of_le (g a b hne)
  change variance (mv W z) ≤ variance (mv (W+t • d) z)
  rw [gain]
  exact le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (var_nonneg _)))

end Sparse

theorem sparsify (W : I → Row) (u v : Row) (hw : stochastic W) (g : grows W u v) :
    ∃ T : I → Row, stochastic T ∧ (active T).card ≤ 6 ∧ grows T u v := by
  classical
  let S (n : ℕ) := ∃ M, stochastic M ∧ grows M u v ∧ (active M).card = n
  have ex : ∃ n, S n := ⟨_,W,hw,g,rfl⟩
  obtain ⟨M,hm,hg,eq⟩ := Nat.find_spec ex
  refine ⟨M,hm,?_,hg⟩
  by_contra! ht
  obtain ⟨N,hn,gn,lt⟩ := Sparse.next M u v hm hg ht
  have hle := Nat.find_min' ex (show S (active N).card from ⟨N,hn,gn,rfl⟩)
  omega

#print axioms sparsify
end Tetra
