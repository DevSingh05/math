import Mathlib.Tactic

/-! Uniformity for the infinite family of phase equations.
Stabilize the span of the evaluations instead of the equations. -/
namespace UniformTail
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {ι : Type*}

theorem synchronize (x : ℕ → V) (L : ι → V →ₗ[K] K)
    (h : ∀ i, ∃ a, ∀ n ≥ a, L i (x n) = 0) :
    ∃ a, ∀ n ≥ a, ∀ i, L i (x n) = 0 := by
  let s (a : ℕ) := Submodule.span K (x '' Set.Ici a)
  let d (a : ℕ) := finrank K (s a)
  obtain ⟨a, ha⟩ := Nat.sInf_mem (Set.range_nonempty d)
  refine ⟨a,fun n hn i => ?_⟩
  obtain ⟨b,hb⟩ := h i
  have lo : s (max a b) ≤ s a :=
    Submodule.span_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (le_max_left _ _)))
  have hd : d a ≤ d (max a b) := by
    rw [ha]
    exact Nat.sInf_le (Set.mem_range_self (max a b))
  have equal : s (max a b) = s a := Submodule.eq_of_le_of_finrank_le lo hd
  have kill : s (max a b) ≤ LinearMap.ker (L i) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,hj,rfl⟩
    exact hb j (le_trans (le_max_right _ _) hj)
  rw [equal] at kill
  exact kill (Submodule.subset_span (show x n ∈ x '' Set.Ici a from ⟨n,hn,rfl⟩))

theorem quadratics {r : ℕ} (x : ℕ → Fin r → K) (A : ι → Fin r → Fin r → K)
    (h : ∀ i, ∃ a, ∀ n ≥ a, ∑ j, ∑ k, A i j k * (x n j * x n k) = 0) :
    ∃ a, ∀ n ≥ a, ∀ i, ∑ j, ∑ k, A i j k * (x n j * x n k) = 0 := by
  let Q : ℕ → Fin r × Fin r → K := fun n t => x n t.1 * x n t.2
  let L : ι → (Fin r × Fin r → K) →ₗ[K] K := fun i =>
    ∑ j, ∑ k, A i j k • (LinearMap.proj (j,k) : (Fin r × Fin r → K) →ₗ[K] K)
  have eval (n : ℕ) (i : ι) :
      L i (Q n) = ∑ j, ∑ k, A i j k * (x n j * x n k) := by
    simp [Q,L,LinearMap.sum_apply]
  simp_rw [← eval] at h ⊢
  exact synchronize Q L h

#print axioms synchronize
#print axioms quadratics
end UniformTail
