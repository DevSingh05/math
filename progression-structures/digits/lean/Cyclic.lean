import Mathlib.Tactic

/-! The algebraic obstruction in Bands. The columns are indexed by the
boundary types and the bands of the unmarked exponents. The row rotations
act by field automorphisms and by factors on the columns. -/
namespace CyclicBands
open Finset
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq I]

theorem span_all (A : Matrix I J K)
    (basis : ∀ i : I, ∃ v : J → K, ∀ t, ∑ j, A t j * v j = if t = i then 1 else 0) :
    Function.Surjective A.mulVecLin := by
  choose v hv using basis
  intro w
  refine ⟨fun j => ∑ i, w i * v i j, ?_⟩
  ext t
  change ∑ j, A t j * (∑ i, w i * v i j) = w t
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i, w i * (∑ j, A t j * v i j) := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = _ := by simp [hv]

theorem impossible (A : Matrix I J K) (o : I)
    (move : ∀ i : I, ∃ (σ : K ≃+* K) (π : Equiv.Perm I) (c : J → K),
      π o = i ∧ ∀ t j, σ (A t j) = A (π t) j * c j)
    (small : Fintype.card J < Fintype.card I) (v : J → K)
    (hit : ∀ t, ∑ j, A t j * v j = if t = o then 1 else 0) : False := by
  have hall (i : I) : ∃ w : J → K, ∀ t, ∑ j, A t j * w j = if t = i then 1 else 0 := by
    obtain ⟨σ,π,c,hπ,hm⟩ := move i
    refine ⟨fun j => c j * σ (v j), ?_⟩
    intro t
    obtain ⟨t,rfl⟩ := π.surjective t
    have he := congrArg σ (hit t)
    simpa only [map_sum,map_mul,hm,mul_assoc,apply_ite σ,map_zero,map_one,
                ← hπ,EmbeddingLike.apply_eq_iff_eq] using he
  have hl := LinearMap.finrank_le_finrank_of_surjective (span_all A hall)
  rw [Module.finrank_pi,Module.finrank_pi] at hl
  exact small.not_ge hl

theorem two_indices {d e a b i : ℕ} (hd : 0 < d) (he : 0 < e)
    (ha : d*a = i*d) (hb : e*b = i*e) : a = b := by
  have h1 : a = i := Nat.eq_of_mul_eq_mul_left hd (by rw [ha,mul_comm i])
  have h2 : b = i := Nat.eq_of_mul_eq_mul_left he (by rw [hb,mul_comm i])
  exact h1.trans h2.symm

theorem erase {R S : Type*} (f : R → ℤ) (g : R → S)
    (b : ℤ) (u : S → ℤ) (h : ∀ i, f i + b = u (g i)) (inj : Function.Injective g)
    (uniq : Function.Injective u) : Function.Injective f := by
  intro i j eq
  apply inj
  apply uniq
  rw [← h, ← h, eq]

end CyclicBands
#print axioms CyclicBands.span_all
#print axioms CyclicBands.impossible
#print axioms CyclicBands.two_indices
#print axioms CyclicBands.erase
