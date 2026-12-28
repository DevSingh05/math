import Variance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
noncomputable section
namespace Tetra.Sparse
open Module
set_option maxHeartbeats 1400000

abbrev Mat := I → Row
abbrev Scalar := Mat →ₗ[ℝ] ℝ
theorem mem {W : Mat} {i j : I} : (i,j) ∈ active W ↔ 0 < W i j := by simp [active]

def extend (S : Finset (I × I)) : (S → ℝ) →ₗ[ℝ] Mat where
  toFun a i j := if h : (i,j) ∈ S then a ⟨(i,j),h⟩ else 0
  map_add' a b := by funext i j; by_cases h : (i,j) ∈ S <;> simp [h]
  map_smul' c a := by funext i j; by_cases h : (i,j) ∈ S <;> simp [h]

theorem injective (S : Finset (I × I)) : Function.Injective (extend S) := by
  intro a b e
  funext p
  rcases p with ⟨⟨i,j⟩,h⟩
  simpa [extend,h] using congrFun (congrFun e i) j

def total : Mat →ₗ[ℝ] Row where
  toFun a i := ∑ j, a i j
  map_add' a b := by funext i; simp [Finset.sum_add_distrib]
  map_smul' c a := by funext i; simp [Finset.mul_sum]

theorem direction (W : Mat) (big : 6 < (active W).card) (f g k : Scalar) :
    ∃ d : Mat, d ≠ 0 ∧ (∀ i j, ¬ 0 < W i j → d i j = 0) ∧
      total d = 0 ∧ f d = 0 ∧ g d = 0 ∧ 0 ≤ k d := by
  let L := (total.prod (f.prod g)).comp (extend (active W))
  have ht : L.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa [finrank_prod, Row, I, finrank_pi] using big
  obtain ⟨a,ha,hna⟩ := (Submodule.ne_bot_iff _).mp ht
  let d := extend (active W) a
  have hd : d ≠ 0 := by
    intro z
    apply hna
    apply injective (active W)
    rw [map_zero]
    exact z
  have outside : ∀ i j, ¬0 < W i j → d i j = 0 := by
    intro i j h
    have h' : (i,j) ∉ active W := fun m => h (mem.mp m)
    simp [d,extend,h']
  have parts : (total d, f d, g d) = (0,0,0) := LinearMap.mem_ker.mp ha
  simp only [Prod.mk.injEq] at parts
  rcases le_total 0 (k d) with pos|neg
  · exact ⟨d,hd,outside,parts.1,parts.2.1,parts.2.2,pos⟩
  · refine ⟨-d,neg_ne_zero.mpr hd,?_,?_,?_,?_,?_⟩
    · intro i j h; simp [outside i j h]
    · simp [parts.1]
    · simp [parts.2.1]
    · simp [parts.2.2]
    · simpa using neg_nonneg.mpr neg

theorem has_neg (d : Mat) (nz : d ≠ 0) (h : total d = 0) : ∃ i j, d i j < 0 := by
  by_contra! nneg
  apply nz
  funext i j
  have le : d i j ≤ ∑ k, d i k :=
    Finset.single_le_sum (f:=d i) (fun k _ => nneg i k) (Finset.mem_univ j)
  have h0 : ∑ k, d i k = 0 := congrFun h i
  exact le_antisymm (le.trans h0.le) (nneg i j)

theorem step (W d : Mat) (hW : stochastic W) (nz : d ≠ 0)
    (outside : ∀ i j, ¬ 0 < W i j → d i j = 0) (h : total d = 0) :
    ∃ t : ℝ, 0 < t ∧ stochastic (W+t • d) ∧ (active (W+t • d)).card < (active W).card := by
  let S := Finset.univ.filter fun p : I × I => d p.1 p.2 < 0
  let f (p : I × I) := W p.1 p.2 / -d p.1 p.2
  have sn : S.Nonempty := by
    obtain ⟨i,j,hij⟩ := has_neg d nz h
    exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩
  obtain ⟨⟨u,v⟩,hneg,min⟩ := Finset.exists_min_image S f sn
  have neg : d u v < 0 := (Finset.mem_filter.mp hneg).2
  have pos : 0 < W u v := by
    by_contra no
    exact neg.ne (outside u v no)
  let t := f (u,v)
  have tp : 0 < t := div_pos pos (neg_pos.mpr neg)
  refine ⟨t,tp,?_,?_⟩
  · intro i
    constructor
    · intro j
      change 0 ≤ W i j + t * d i j
      rcases lt_or_ge (d i j) 0 with hj|hj
      · have hm : t ≤ W i j / -d i j := min (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
        linarith [(le_div_iff₀ (neg_pos.mpr hj)).mp hm]
      · exact add_nonneg ((hW i).1 j) (mul_nonneg tp.le hj)
    · have hz : ∑ j, d i j = 0 := congrFun h i
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, hz, (hW i).2]
  · apply Finset.card_lt_card
    have sub : active (W+t • d) ⊆ active W := by
      rintro ⟨i,j⟩ hi
      apply mem.mpr
      by_contra neg'
      have hj := mem.mp hi
      simp [outside i j neg', neg'] at hj
    apply (Finset.ssubset_iff_of_subset sub).mpr
    refine ⟨(u,v),mem.mpr pos,?_⟩
    have eq : t * (-d u v) = W u v := div_mul_cancel₀ _ (neg_pos.mpr neg).ne'
    rw [mem]
    change ¬ 0 < W u v + t * d u v
    linarith
end Tetra.Sparse
