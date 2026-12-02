/-
M3: the component bound.  If every adjacency of `G` is "partner under `m`" or "partner under
`β`" (two involutions), and every cycle of `ρ = m β` has length at most `p`, then every
connected component of `G` has at most `2p` vertices: the component of `v` is contained in
`{ρ^i v} ∪ {m ρ^i v}`.
-/
import Mathlib
import MO286057.Gauge

namespace MO286057
open Equiv

variable {V : Type*}

theorem component_bound (G : SimpleGraph V) (m β : Perm V) (hm : m * m = 1) (hβ : β * β = 1)
    (hadj : ∀ x y, G.Adj x y → y = m x ∨ y = β x) (p : ℕ)
    (hper : ∀ v, ∃ n, 1 ≤ n ∧ n ≤ p ∧ ((m * β) ^ n) v = v) (c : G.ConnectedComponent) :
    Nat.card c.supp ≤ 2 * p := by
  classical
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ v =>
  obtain ⟨n, hn1, hnp, hn⟩ := hper v
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = m * β := ⟨_, rfl⟩
  rw [← hρ] at hn
  have hmm : ∀ x, m (m x) = x := fun x => by
    have := congrArg (fun f : Perm V => f x) hm; simpa using this
  have hββ : ∀ x, β (β x) = x := fun x => by
    have := congrArg (fun f : Perm V => f x) hβ; simpa using this
  have hβ1 : ∀ x, β x = m (ρ x) := fun x => by rw [hρ, Perm.mul_apply, hmm]
  have hβ2 : ∀ x, β (m x) = ρ⁻¹ x := fun x => by
    rw [Perm.eq_inv_iff_eq, hρ, Perm.mul_apply, hββ, hmm]
  have hsucc : ∀ (i : ℕ) (w : V), ρ ((ρ ^ i) w) = (ρ ^ (i + 1)) w := fun i w => by
    rw [pow_succ', Perm.mul_apply]
  obtain ⟨T, hT, hTcard⟩ : ∃ T : Finset V,
      (∀ w, w ∈ T ↔ ∃ i, i < n ∧ (w = (ρ ^ i) v ∨ w = m ((ρ ^ i) v))) ∧ T.card ≤ 2 * n := by
    refine ⟨(Finset.range n).image (fun i => (ρ ^ i) v) ∪
      (Finset.range n).image (fun i => m ((ρ ^ i) v)), fun w => ?_, ?_⟩
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact ⟨i, hi, Or.inl rfl⟩
        · exact ⟨i, hi, Or.inr rfl⟩
      · rintro ⟨i, hi, rfl | rfl⟩
        · exact Or.inl ⟨i, hi, rfl⟩
        · exact Or.inr ⟨i, hi, rfl⟩
    · have h1 := Finset.card_union_le ((Finset.range n).image (fun i => (ρ ^ i) v))
        ((Finset.range n).image (fun i => m ((ρ ^ i) v)))
      have h2 := Finset.card_image_le (s := Finset.range n) (f := fun i => (ρ ^ i) v)
      have h3 := Finset.card_image_le (s := Finset.range n) (f := fun i => m ((ρ ^ i) v))
      rw [Finset.card_range] at h2 h3
      omega
  have Tm : ∀ w, w ∈ T → m w ∈ T := by
    intro w hw
    rw [hT] at hw ⊢
    obtain ⟨i, hi, rfl | rfl⟩ := hw
    · exact ⟨i, hi, Or.inr rfl⟩
    · exact ⟨i, hi, Or.inl (hmm _)⟩
  have Tβ : ∀ w, w ∈ T → β w ∈ T := by
    intro w hw
    rw [hT] at hw ⊢
    obtain ⟨i, hi, rfl | rfl⟩ := hw
    · by_cases hin : i + 1 < n
      · exact ⟨i + 1, hin, Or.inr (by rw [hβ1, hsucc])⟩
      · have : i + 1 = n := by omega
        refine ⟨0, by omega, Or.inr ?_⟩
        rw [hβ1, hsucc, this, hn]; rfl
    · rw [hβ2]
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · refine ⟨n - 1, by omega, Or.inl ?_⟩
        rw [h0, pow_zero, Perm.one_apply, Perm.inv_eq_iff_eq, hsucc,
          show n - 1 + 1 = n by omega, hn]
      · refine ⟨i - 1, by omega, Or.inl ?_⟩
        rw [Perm.inv_eq_iff_eq, hsucc, show i - 1 + 1 = i by omega]
  have hreach : ∀ w, G.Reachable v w → w ∈ T := by
    intro w hw
    rw [SimpleGraph.reachable_iff_reflTransGen] at hw
    induction hw with
    | refl => rw [hT]; exact ⟨0, by omega, Or.inl rfl⟩
    | tail _ hadj' ih =>
      rcases hadj _ _ hadj' with rfl | rfl
      · exact Tm _ ih
      · exact Tβ _ ih
  have hsub : (G.connectedComponentMk v).supp ⊆ (T : Set V) := by
    intro w hw
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hw
    exact hreach w hw.symm
  calc Nat.card (G.connectedComponentMk v).supp
      = (G.connectedComponentMk v).supp.ncard := Nat.card_coe_set_eq _
    _ ≤ (T : Set V).ncard := Set.ncard_le_ncard hsub T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ 2 * p := by omega

end MO286057
