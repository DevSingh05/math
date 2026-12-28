import Mathlib.Tactic

/-! # Short windows and the arithmetic sieve

The window argument is independent of the construction of the quotient
spaces. Identify the equal-dimensional fibres with a fixed vector space.
No stationarity, invertibility or common eigenbasis assumption is used.
-/
namespace Windows
open Module LinearMap Finset

section Short
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (T : ℕ → V →ₗ[K] V)

def chain (j : ℕ) : ℕ → V →ₗ[K] V
  | 0 => LinearMap.id
  | n+1 => (T (j+n)).comp (chain j n)

theorem cut (j m n : ℕ) :
    chain T j (m+n) = (chain T (j+m) n).comp (chain T j m) := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [← Nat.add_assoc,chain,ih,chain,← Nat.add_assoc]
    rfl

variable [FiniteDimensional K V]

theorem keep (A B : V →ₗ[K] V) (hr : finrank K A.range ≤ finrank K (B.comp A).range) :
    ∀ x : V, A x ≠ 0 → B (A x) ≠ 0 := by
  have le : A.ker ≤ (B.comp A).ker := by
    intro x hx
    rw [mem_ker, comp_apply, mem_ker.mp hx, map_zero]
  have eq : A.ker = (B.comp A).ker := by
    apply Submodule.eq_of_le_of_finrank_eq le
    have h₁ := A.finrank_range_add_finrank_ker
    have h₂ := (B.comp A).finrank_range_add_finrank_ker
    have h₃ := Submodule.finrank_mono le
    omega
  intro x h hh
  apply h
  rw [← mem_ker, eq, mem_ker,comp_apply]
  exact hh

theorem survive {k b : ℕ} (hu : ∀ j, finrank K (chain T j k).range ≤ b)
    (hl : ∀ j, b ≤ finrank K (chain T j (k+1)).range)
    (x : V) (hx : chain T 0 k x ≠ 0) (j : ℕ) :
    chain T 0 (k+j) x ≠ 0 := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    have he := keep (chain T j k) (T (j+k))
        ((hu j).trans (show b ≤ finrank K ((T (j+k)).comp (chain T j k)).range from hl j))
    rw [Nat.add_comm k j,cut,Nat.zero_add,comp_apply] at ih
    rw [← Nat.add_assoc,chain,Nat.zero_add,Nat.add_comm k j,
        cut T 0 j k,Nat.zero_add,comp_apply,comp_apply]
    exact he _ ih

theorem witness {k b : ℕ} (hu : ∀ j, finrank K (chain T j k).range ≤ b)
    (x : V) (hx : chain T 0 k x ≠ 0) (j : ℕ)
    (hz : chain T 0 (k+j) x = 0) :
    ∃ i, finrank K (chain T i (k+1)).range < b := by
  by_contra! hn
  exact survive T hu hn x hx j hz
end Short

/-- Count solutions using a single common time modulo the period.
    The individual sets are residue vectors. The map produces all
    lifts of a residue to the chosen box. -/
theorem sieve {S D R : Type*} [DecidableEq S] [DecidableEq R]
    (bad : Finset S) (rules : Finset D) (hits : ℕ → D → Finset R)
    (lift : R → Finset S) (P H F : ℕ) (hp : 0 < P)
    (per : Function.Periodic hits P)
    (hr : ∀ t d, (hits t d).card ≤ H) (hL : ∀ r, (lift r).card ≤ F)
    (hw : ∀ x ∈ bad, ∃ t, ∃ d ∈ rules, ∃ r ∈ hits t d, x ∈ lift r) :
    bad.card ≤ P * (rules.card * (H*F)) := by
  let whole := fun t d => (hits t d).biUnion lift
  let part := fun t => rules.biUnion (whole t)
  have hs : bad ⊆ (Finset.range P).biUnion part := by
    intro x hx
    obtain ⟨t,d,hd,r,h1,h2⟩ := hw x hx
    exact mem_biUnion.mpr ⟨t%P, Finset.mem_range.mpr (Nat.mod_lt t hp),
      mem_biUnion.mpr ⟨d,hd,mem_biUnion.mpr ⟨r,by rw [per.map_mod_nat t]; exact h1,h2⟩⟩⟩
  apply (card_le_card hs).trans
  conv_rhs => lhs; rw [← Finset.card_range P]
  apply card_biUnion_le_card_mul
  intro t _
  apply card_biUnion_le_card_mul
  intro d _
  exact (card_biUnion_le_card_mul (hits t d) lift F (fun r _ => hL r)).trans
    (Nat.mul_le_mul_right F (hr t d))

#print axioms cut
#print axioms keep
#print axioms survive
#print axioms witness
#print axioms sieve

end Windows
