import Mathlib.Tactic

/-! Projecting at most fourteen nonzero differences without losing any of
them. Each resulting coordinate supplies one separating affine functional. -/
namespace CubePatterns
open Finset Module
open scoped Pointwise
abbrev F := ZMod 2

theorem avoid (n : ℕ) (V : Type) [AddCommGroup V] [Module F V] [Finite V]
    (hn : finrank F V ≤ n) (S : Finset V) (hs : S.card ≤ 14) (h0 : 0 ∉ S) :
    ∃ k ≤ 3, ∃ f : V →ₗ[F] (Fin k → F), ∀ x ∈ S, f x ≠ 0 := by
  classical
  let _ := Fintype.ofFinite V
  let _ : Module.Finite F V := Module.Finite.of_finite
  induction n generalizing V with
  | zero =>
    let e := (Module.finBasis F V).equivFun
    refine ⟨_, by exact hn.trans (by decide : 0 ≤ 3), e.toLinearMap, ?_⟩
    intro x hx he
    have h : x = 0 := e.injective (by simpa using he)
    exact h0 (h ▸ hx)
  | succ n ih =>
    by_cases small : finrank F V ≤ 3
    · let e := (Module.finBasis F V).equivFun
      refine ⟨_,small,e.toLinearMap, ?_⟩
      intro x hx he
      have h : x = 0 := e.injective (by simpa using he)
      exact h0 (h ▸ hx)
    have hcard : 16 ≤ Fintype.card V := by
      rw [Module.card_eq_pow_finrank (K:=F), ZMod.card]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ finrank F V by omega)
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert 0 S).card < (univ : Finset V).card by
        rw [card_univ]
        have := card_insert_le (0:V) S
        omega)
    have hne : a ≠ 0 := fun e => ha (mem_insert.mpr (.inl e))
    let W := Submodule.span F ({a} : Set V)
    have hw : finrank F W = 1 := finrank_span_singleton hne
    have hq : finrank F (V ⧸ W) ≤ n := by
      have ht := W.finrank_quotient_add_finrank
      omega
    have hx : 0 ∉ S.image W.mkQ := by
      intro h
      obtain ⟨x,hx,he⟩ := mem_image.mp h
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
      obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp he
      have either : t = 0 ∨ t = 1 := by exact (by decide : ∀ u : F, u = 0 ∨ u = 1) t
      rcases either with rfl|rfl
      · simp at ht
        exact h0 (ht.symm ▸ hx)
      · simp at ht
        exact ha (mem_insert_of_mem (ht.symm ▸ hx))
    obtain ⟨k,hk,f,hf⟩ := ih (V ⧸ W) hq (S.image W.mkQ) (card_image_le.trans hs) hx
    exact ⟨k,hk,f.comp W.mkQ,fun x h => hf _ (mem_image_of_mem _ h)⟩

theorem fifteen (d : ℕ) (S : Finset (Fin d → F)) (w : Fin d → F)
    (hw : w ∈ S) (hs : S.card ≤ 15) :
    ∃ k ≤ 3, ∃ f : (Fin d → F) →ₗ[F] (Fin k → F),
       ∀ x ∈ S, x ≠ w → ∃ i, f (x-w) i = 1 := by
  classical
  let A := (S.erase w).image (fun x => x-w)
  have hc : A.card ≤ 14 := by
    have he := Finset.card_image_le (f := fun x => x-w) (s := S.erase w)
    rw [card_erase_of_mem hw] at he
    exact he.trans (by omega)
  have h0 : 0 ∉ A := by
    intro h
    obtain ⟨x,hx,hz⟩ := mem_image.mp h
    exact (mem_erase.mp hx).1 (sub_eq_zero.mp hz)
  obtain ⟨k,hk,f,hf⟩ := avoid _ _ le_rfl A hc h0
  refine ⟨k,hk,f,fun x hx hne => ?_⟩
  have hz := hf (x-w) (mem_image.mpr ⟨x,mem_erase.mpr ⟨hne,hx⟩,rfl⟩)
  by_contra! he
  apply hz
  ext i
  have either := (by decide : ∀ u : F, u = 0 ∨ u = 1) (f (x-w) i)
  exact either.resolve_right (he i)

end CubePatterns
#print axioms CubePatterns.avoid
#print axioms CubePatterns.fifteen
