import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Moving the divided-difference tests while keeping the packet centers
at a fixed (possibly confluent) pattern. E is the finite-dimensional
space of rows. W is the real normed space of raw directions. -/
namespace HorizonTrace.Cluster
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A B : W →ₗ[ℝ] E} {J : E →ₗ[ℝ] W} {C δ : ℝ}

/-- Perturbations cost at most half the coefficient norm. -/
theorem lower (hA : ∀ x, A (J x) = x)
    (hJ : ∀ x, ‖J x‖ ≤ C * ‖x‖) (hd : 0 ≤ δ)
    (hB : ∀ w, ‖B w - A w‖ ≤ δ * ‖w‖) (hsmall : δ * C ≤ 1/2) (x : E) :
    ‖x‖ ≤ 2 * ‖B (J x)‖ := by
  have h := (hB (J x)).trans (mul_le_mul_of_nonneg_left (hJ x) hd)
  rw [hA x, norm_sub_rev, ← mul_assoc] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  linarith only [h', norm_le_norm_sub_add x (B (J x))]

/-- One real linear correction acts on the coefficients only. -/
theorem restore [FiniteDimensional ℝ E] (hA : ∀ x, A (J x) = x)
    (hJ : ∀ x, ‖J x‖ ≤ C * ‖x‖) (hd : 0 ≤ δ)
    (hB : ∀ w, ‖B w - A w‖ ≤ δ * ‖w‖) (hsmall : δ * C ≤ 1/2) :
    ∃ K : E →ₗ[ℝ] E, ∀ y, B (J (K y)) = y ∧ ‖K y‖ ≤ 2 * ‖y‖ := by
  have h := lower hA hJ hd hB hsmall
  have hi : Function.Injective (B.comp J) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have he := h x
    rw [LinearMap.comp_apply] at hx
    rw [hx, norm_zero, mul_zero] at he
    exact norm_eq_zero.mp (le_antisymm he (norm_nonneg _))
  let e := LinearEquiv.ofBijective (B.comp J)
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨e.symm.toLinearMap,fun y => ?_⟩
  have he : B (J (e.symm y)) = y := e.apply_symm_apply y
  have hb := h (e.symm y)
  rw [he] at hb
  exact ⟨he,hb⟩

/-- The same correction preserves every support condition on the range
and all high-order estimates with the same factor two. -/
theorem simultaneous [FiniteDimensional ℝ E] (hA : ∀ x, A (J x) = x)
    (hJ : ∀ x, ‖J x‖ ≤ C * ‖x‖) (hd : 0 ≤ δ)
    (hB : ∀ w, ‖B w - A w‖ ≤ δ * ‖w‖) (hsmall : δ * C ≤ 1/2) :
    ∃ K : E →ₗ[ℝ] E, ∀ y, B (J (K y)) = y ∧ ‖K y‖ ≤ 2 * ‖y‖ ∧
      (∀ S : Set W, (∀ x, J x ∈ S) → J (K y) ∈ S) ∧
      ∀ (p : W → ℝ) (D : ℝ), 0 ≤ D → (∀ x, p (J x) ≤ D * ‖x‖) →
        p (J (K y)) ≤ 2 * D * ‖y‖ := by
  obtain ⟨K,hK⟩ := restore hA hJ hd hB hsmall
  refine ⟨K,fun y => ⟨(hK y).1,(hK y).2,fun _ h => h _,?_⟩⟩
  intro p D hD h
  apply (h (K y)).trans
  exact (mul_le_mul_of_nonneg_left (hK y).2 hD).trans_eq (by ring)

#print axioms lower
#print axioms restore
#print axioms simultaneous
end HorizonTrace.Cluster

namespace HorizonTrace.Cluster
variable {E W X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace X] [Nonempty X] [CompactSpace X]

/-- X is the compact pattern space, including collisions. Each open
neighborhood works for all sufficiently small times with the same
reference centers. The seminorms p may include time weights, and S
can encode support or representability by prescribed packet columns.
The uniform bounds need no continuity of the chosen right inverses. -/
theorem uniform [FiniteDimensional ℝ E]
    (U : X → Set X) (ho : ∀ x, IsOpen (U x)) (hu : ∀ x, x ∈ U x)
    (T C δ : X → ℝ) (D : X → ℕ → ℝ)
    (A : X → ℝ → W →ₗ[ℝ] E) (J : X → ℝ → E →ₗ[ℝ] W)
    (p : ℝ → ℕ → W → ℝ) (S : X → ℝ → Set W)
    (ht : ∀ x, 0 < T x) (hd : ∀ x, 0 ≤ δ x)
    (hD : ∀ x j, 0 ≤ D x j) (hsmall : ∀ x, δ x * C x ≤ 1/2)
    (href : ∀ x t, 0 < t → t ≤ T x → ∀ v, A x t (J x t v) = v ∧
      ‖J x t v‖ ≤ C x * ‖v‖ ∧ ∀ j, p t j (J x t v) ≤ D x j * ‖v‖)
    (hnear : ∀ x y, y ∈ U x → ∀ t, 0 < t → t ≤ T x →
      (∀ w, ‖A y t w - A x t w‖ ≤ δ x * ‖w‖) ∧ (∀ v, J x t v ∈ S y t)) :
    ∃ (s : Finset X) (t₀ : ℝ) (M : ℕ → ℝ), 0 < t₀ ∧ ∀ y, ∃ x ∈ s,
      y ∈ U x ∧ ∀ t, 0 < t → t ≤ t₀ → ∃ K : E →ₗ[ℝ] E,
      ∀ v, ‖K v‖ ≤ 2 * ‖v‖ ∧ A y t (J x t (K v)) = v ∧ J x t (K v) ∈ S y t ∧
      ∀ j, p t j (J x t (K v)) ≤ M j * ‖v‖ := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho (fun x _ =>
    Set.mem_iUnion.mpr ⟨x,hu x⟩)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨x₁,hx₁,_⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x₀))
  obtain ⟨b,_,hmin⟩ := s.exists_min_image T ⟨x₁,hx₁⟩
  refine ⟨s,T b,fun j => 2 * ∑ x ∈ s, D x j,ht b, fun y => ?_⟩
  obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  refine ⟨x,hx,hy,fun t hpos hle => ?_⟩
  have hxT := hle.trans (hmin x hx)
  have h := href x t hpos hxT
  obtain ⟨hA,hJ⟩ := hnear x y hy t hpos hxT
  obtain ⟨K,hK⟩ := simultaneous (fun v => (h v).1) (fun v => (h v).2.1)
    (hd x) hA (hsmall x)
  refine ⟨K, fun v => ⟨(hK v).2.1,(hK v).1,hJ _, fun j => ?_⟩⟩
  apply ((hK v).2.2.2 (p t j) (D x j) (hD x j) (fun z => (h z).2.2 j)).trans
  have hd' : D x j ≤ ∑ z ∈ s, D z j := Finset.single_le_sum (fun z _ => hD z j) hx
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (by norm_num)) (norm_nonneg _)

#print axioms uniform
end HorizonTrace.Cluster
