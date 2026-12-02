/-
Generic inclusion–exclusion: if two finite families of predicates have the same "at least"
counts (number of points satisfying all predicates of an arbitrary set `S`), then they have the
same "exact" counts (number of points satisfying exactly the predicates of a set `A`).
-/
import Mathlib

namespace MO286057
open scoped Classical
open Finset

variable {α β C : Type*} [Fintype α] [Fintype β] [Fintype C]

theorem card_split {γ : Type*} [Fintype γ] (r : C → γ → Prop) (c₀ : C) (A B : Finset C) :
    (univ.filter (fun x => (∀ c ∈ A, r c x) ∧ ∀ c ∈ insert c₀ B, ¬ r c x)).card
      + (univ.filter (fun x => (∀ c ∈ insert c₀ A, r c x) ∧ ∀ c ∈ B, ¬ r c x)).card
      = (univ.filter (fun x => (∀ c ∈ A, r c x) ∧ ∀ c ∈ B, ¬ r c x)).card := by
  rw [← Finset.card_filter_add_card_filter_not (fun x => r c₀ x)
    (s := univ.filter (fun x => (∀ c ∈ A, r c x) ∧ ∀ c ∈ B, ¬ r c x)), add_comm,
    Finset.filter_filter, Finset.filter_filter]
  congr 2
  · ext x; simp only [mem_filter, mem_univ, true_and, forall_mem_insert]; tauto
  · ext x; simp only [mem_filter, mem_univ, true_and, forall_mem_insert]; tauto

theorem conv_exact {γ : Type*} [Fintype γ] (r : C → γ → Prop) (A : Finset C) :
    (univ.filter (fun x : γ => ∀ c, r c x ↔ c ∈ A))
      = (univ.filter (fun x => (∀ c ∈ A, r c x) ∧ ∀ c ∈ univ \ A, ¬ r c x)) := by
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_sdiff]
  constructor
  · intro hx; exact ⟨fun c hc => (hx c).mpr hc, fun c hc hr => hc ((hx c).mp hr)⟩
  · rintro ⟨h1, h2⟩ c; exact ⟨fun hr => by_contra fun hc => h2 c hc hr, h1 c⟩

theorem card_mixed_eq (p : C → α → Prop) (q : C → β → Prop)
    (h : ∀ S : Finset C, (univ.filter (fun x => ∀ c ∈ S, p c x)).card
        = (univ.filter (fun y => ∀ c ∈ S, q c y)).card) (B A : Finset C) :
    (univ.filter (fun x => (∀ c ∈ A, p c x) ∧ ∀ c ∈ B, ¬ p c x)).card
      = (univ.filter (fun y => (∀ c ∈ A, q c y) ∧ ∀ c ∈ B, ¬ q c y)).card := by
  induction B using Finset.induction_on generalizing A with
  | empty => simpa using h A
  | insert c₀ B _ ih =>
    have e1 := card_split p c₀ A B
    have e2 := card_split q c₀ A B
    have i1 := ih A
    have i2 := ih (insert c₀ A)
    omega

/-- Inclusion–exclusion transfer of exact counts. -/
theorem card_exact_eq (p : C → α → Prop) (q : C → β → Prop)
    (h : ∀ S : Finset C, (univ.filter (fun x => ∀ c ∈ S, p c x)).card
        = (univ.filter (fun y => ∀ c ∈ S, q c y)).card) (A : Finset C) :
    (univ.filter (fun x => ∀ c, p c x ↔ c ∈ A)).card
      = (univ.filter (fun y => ∀ c, q c y ↔ c ∈ A)).card := by
  rw [conv_exact p, conv_exact q, card_mixed_eq p q h (univ \ A) A]

end MO286057
