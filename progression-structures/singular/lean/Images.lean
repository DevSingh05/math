import Mathlib.Tactic
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! The range on which delayed samples propagate, stabilization of
their dimension, and the exterior power kernel test. -/
namespace DelayedSamples
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem same_size (L : V →ₗ[K] V) (S : Submodule K V)
    (h : Set.InjOn L (S : Set V)) :
    finrank K (S.map L) = finrank K S := by
  let g : S →ₗ[K] S.map L := (L.comp S.subtype).codRestrict (S.map L)
    (fun x => ⟨x.val,x.property,rfl⟩)
  have hg : Function.Bijective g := by
    constructor
    · intro x y he
      exact Subtype.ext (h x.property y.property (congrArg Subtype.val he))
    · intro y
      obtain ⟨x,hx,hxy⟩ := y.property
      exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  exact (LinearEquiv.ofBijective g hg).finrank_eq.symm

theorem stabilize [FiniteDimensional K V] (S I : ℕ → Submodule K V)
    (A : ℕ → V →ₗ[K] V) (inc : ∀ i, S i ≤ I i)
    (hi : ∀ i, Set.InjOn (A i) (I i : Set V))
    (forward : ∀ i, (S i).map (A i) ≤ S (i+1)) :
    ∃ n, ∀ j ≥ n, (S j).map (A j) = S (j+1) := by
  let r := fun i => finrank K (S i)
  have eq (i : ℕ) : finrank K ((S i).map (A i)) = r i :=
    same_size _ _ ((hi i).mono (inc i))
  have mono : Monotone r := by
    apply monotone_nat_of_le_succ
    intro i
    rw [← eq i]
    exact Submodule.finrank_mono (forward i)
  have b : BddAbove (Set.range r) := by
    refine ⟨finrank K V, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact (S i).finrank_le
  obtain ⟨n, hn⟩ := Nat.sSup_mem (Set.range_nonempty r) b
  refine ⟨n, fun j hj => Submodule.eq_of_le_of_finrank_le (forward j) ?_⟩
  rw [eq j]
  apply le_trans _ (mono hj)
  rw [hn]
  exact le_csSup b (Set.mem_range_self (f := r) (j+1))

/-- Once equality starts, no new generator is required. -/
theorem frozen (S : ℕ → Submodule K V) (A : ℕ → V →ₗ[K] V)
    (n : ℕ) (eq : ∀ i ≥ n, (S i).map (A i) = S (i+1)) (j : ℕ) :
    ∃ L : V →ₗ[K] V, (S n).map L = S (n+j) := by
  induction j with
  | zero => exact ⟨LinearMap.id, by simp⟩
  | succ j ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨(A (n+j)).comp L, ?_⟩
    rw [← Nat.add_assoc, ← eq _ (by omega), ← hL]
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨L v,⟨v,hv,rfl⟩,rfl⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨v,hv,rfl⟩

theorem left_factor (T : V →ₗ[K] V)
    (h : ∀ v, T (T v) = 0 → T v = 0) :
    ∃ R : V →ₗ[K] V, R.comp (T.comp T) = T := by
  let B := T.comp (LinearMap.range T).subtype
  have hinj : Function.Injective B := by
    intro x y eq
    obtain ⟨v,hv⟩ := x.property
    obtain ⟨u,hu⟩ := y.property
    have hh : T (x.val-y.val) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr eq
    have ht := h (v-u) (by rwa [map_sub T v u, hv,hu])
    rw [map_sub,hv,hu] at ht
    exact Subtype.ext (sub_eq_zero.mp ht)
  obtain ⟨g,hg⟩ := B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨(LinearMap.range T).subtype.comp g, ?_⟩
  ext v
  exact congrArg Subtype.val
    (LinearMap.congr_fun hg (⟨T v, v, rfl⟩ : LinearMap.range T))

theorem stable_kernel (T : V →ₗ[K] V)
    (h : ∀ v, T (T v) = 0 → T v = 0) (s : ℕ)
    (v : ⋀[K]^s V) (n : ℕ)
    (kill : (exteriorPower.map s T)^[n+1] v = 0) :
    exteriorPower.map s T v = 0 := by
  obtain ⟨R,he⟩ := left_factor T h
  have ht := congrArg (exteriorPower.map s) he
  simp only [exteriorPower.map_comp] at ht
  induction n with
  | zero => simpa using kill
  | succ n ih =>
    apply ih
    have q := congrArg (exteriorPower.map s R) kill
    rw [map_zero, Function.iterate_succ_apply', Function.iterate_succ_apply'] at q
    rw [Function.iterate_succ_apply']
    exact (LinearMap.congr_fun ht ((exteriorPower.map s T)^[n] v)).symm.trans q

#print axioms same_size
#print axioms stabilize
#print axioms frozen
#print axioms left_factor
#print axioms stable_kernel
end DelayedSamples
