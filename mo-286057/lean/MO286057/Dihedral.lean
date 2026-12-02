/-
Histogram invariance (M4).  Two fixed-point-free involutions `m` (red) and `β` (blue) on `V`
generate an action of the infinite dihedral group `D = DihedralGroup 0` on `V`
(`sr 0 ↦ m`, `sr 1 ↦ β`, `r 1 ↦ ρ = m β`).  Reflections never fix a vertex, rotations
`r i` fix `v` iff `ρ^|i| v = v`.  Feeding this into `card_sol_eq` (Gauge) and the
inclusion–exclusion lemma gives: the joint histogram of (red pattern, blue pattern) over
injective `ι`-tuples only depends on the fixed-point sets of `ρ^n`, `2n ≤ |ι|`.
-/
import Mathlib
import MO286057.InclExcl
import MO286057.Gauge

namespace MO286057
open scoped Classical
open Finset Equiv

/-- the infinite dihedral group -/
abbrev D := DihedralGroup 0

/-- rotation by `i` (integer index) -/
def R (i : ℤ) : D := DihedralGroup.r i
/-- reflection number `i` (integer index) -/
def SR (i : ℤ) : D := DihedralGroup.sr i

theorem D_cases (x : D) : (∃ i : ℤ, x = R i) ∨ ∃ i : ℤ, x = SR i := by
  rcases x with i | i
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

theorem R_mul_R (i j : ℤ) : R i * R j = R (i + j) := DihedralGroup.r_mul_r _ _
theorem R_mul_SR (i j : ℤ) : R i * SR j = SR (j - i) := DihedralGroup.r_mul_sr _ _
theorem SR_mul_R (i j : ℤ) : SR i * R j = SR (i + j) := DihedralGroup.sr_mul_r _ _
theorem SR_mul_SR (i j : ℤ) : SR i * SR j = R (j - i) := DihedralGroup.sr_mul_sr _ _
theorem R_inv (i : ℤ) : (R i)⁻¹ = R (-i) := DihedralGroup.inv_r _
theorem SR_inv (i : ℤ) : (SR i)⁻¹ = SR i := DihedralGroup.inv_sr _
theorem D_one : (1 : D) = R 0 := DihedralGroup.one_def

/-- word length with respect to the generators `sr 0`, `sr 1` -/
def dlen : D → ℕ
  | DihedralGroup.r i => 2 * Int.natAbs (id i : ℤ)
  | DihedralGroup.sr i => Int.natAbs (2 * (id i : ℤ) - 1)

theorem dlen_R (i : ℤ) : dlen (R i) = 2 * i.natAbs := rfl
theorem dlen_SR (i : ℤ) : dlen (SR i) = (2 * i - 1).natAbs := rfl

theorem dlen_one : dlen 1 = 0 := by rw [D_one, dlen_R]; rfl

theorem dlen_inv (x : D) : dlen x⁻¹ = dlen x := by
  rcases D_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [R_inv, dlen_R, dlen_R]; omega
  · rw [SR_inv]

theorem dlen_mul (x y : D) : dlen (x * y) ≤ dlen x + dlen y := by
  rcases D_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases D_cases y with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [R_mul_R]; simp only [dlen_R]; omega
  · rw [R_mul_SR]; simp only [dlen_R, dlen_SR]; omega
  · rw [SR_mul_R]; simp only [dlen_R, dlen_SR]; omega
  · rw [SR_mul_SR]; simp only [dlen_R, dlen_SR]; omega

theorem conj_R (y : D) (i : ℤ) : ∃ i' : ℤ, y * R i * y⁻¹ = R i' ∧ i'.natAbs = i.natAbs := by
  rcases D_cases y with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨i, by rw [R_inv, R_mul_R, R_mul_R]; congr 1; ring, rfl⟩
  · exact ⟨-i, by rw [SR_inv, SR_mul_R, SR_mul_SR]; congr 1; ring, Int.natAbs_neg i⟩

theorem conj_SR (y : D) (i : ℤ) : ∃ i' : ℤ, y * SR i * y⁻¹ = SR i' := by
  rcases D_cases y with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨_, by rw [R_inv, R_mul_SR, SR_mul_R]⟩
  · exact ⟨_, by rw [SR_inv, SR_mul_SR, R_mul_SR]⟩

section Action
variable {V : Type*} (m β : Perm V)

theorem inv_of_invol {m : Perm V} (hm : m * m = 1) : m⁻¹ = m := inv_eq_of_mul_eq_one_right hm

theorem conj_rho (hm : m * m = 1) (hβ : β * β = 1) : m * (m * β) * m⁻¹ = (m * β)⁻¹ := by
  rw [mul_inv_rev, inv_of_invol hm, inv_of_invol hβ, ← mul_assoc m m β, hm, one_mul]

/-- `ρ^i m = m ρ^(-i)` -/
theorem rho_zpow_mul (hm : m * m = 1) (hβ : β * β = 1) (i : ℤ) :
    (m * β) ^ i * m = m * (m * β) ^ (-i) := by
  have h := conj_zpow (a := m) (b := m * β) (i := -i)
  rw [conj_rho m β hm hβ, inv_zpow', neg_neg] at h
  rw [h, inv_of_invol hm, mul_assoc, mul_assoc, hm, mul_one]

/-- the underlying function of the dihedral action -/
def dfun : D → Perm V
  | DihedralGroup.r i => (m * β) ^ (id i : ℤ)
  | DihedralGroup.sr i => m * (m * β) ^ (id i : ℤ)

theorem dfun_R (i : ℤ) : dfun m β (R i) = (m * β) ^ i := rfl
theorem dfun_SR (i : ℤ) : dfun m β (SR i) = m * (m * β) ^ i := rfl

/-- the action of the infinite dihedral group defined by two involutions -/
def dhom (hm : m * m = 1) (hβ : β * β = 1) : D →* Perm V :=
  MonoidHom.mk' (dfun m β) (by
    intro x y
    rcases D_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases D_cases y with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [R_mul_R, dfun_R, dfun_R, dfun_R, zpow_add]
    · rw [R_mul_SR, dfun_R, dfun_SR, dfun_SR, ← mul_assoc, rho_zpow_mul m β hm hβ, mul_assoc,
        ← zpow_add]
      congr 2; ring
    · rw [SR_mul_R, dfun_R, dfun_SR, dfun_SR, zpow_add, mul_assoc]
    · rw [SR_mul_SR, dfun_R, dfun_SR, dfun_SR, mul_assoc, ← mul_assoc _ m,
        rho_zpow_mul m β hm hβ, mul_assoc, ← mul_assoc m m, hm, one_mul, ← zpow_add]
      congr 1; ring)

theorem dhom_R (hm : m * m = 1) (hβ : β * β = 1) (i : ℤ) :
    dhom m β hm hβ (R i) = (m * β) ^ i := rfl
theorem dhom_SR (hm : m * m = 1) (hβ : β * β = 1) (i : ℤ) :
    dhom m β hm hβ (SR i) = m * (m * β) ^ i := rfl

/-- **Reflections have no fixed points** (alternating cycles are bipartite). -/
theorem refl_no_fix (hm : m * m = 1) (hβ : β * β = 1) (hm1 : ∀ v, m v ≠ v) (hβ1 : ∀ v, β v ≠ v)
    (i : ℤ) (v : V) : (m * (m * β) ^ i) v ≠ v := by
  have key : ∀ j : ℤ, m * (m * β) ^ j = (m * β) ^ (-j) * m := by
    intro j
    have := rho_zpow_mul m β hm hβ (-j)
    rw [neg_neg] at this
    exact this.symm
  intro hfix
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' i
  · have e : m * (m * β) ^ (2 * j) = (m * β) ^ (-j) * m * (m * β) ^ j := by
      rw [two_mul, zpow_add, ← mul_assoc, key]
    rw [e] at hfix
    simp only [Perm.mul_apply] at hfix
    apply hm1 (((m * β) ^ j) v)
    have := congrArg (fun w => ((m * β) ^ j) w) hfix
    simp only [← Perm.mul_apply, ← mul_assoc, ← zpow_add] at this
    simpa using this
  · have e : m * (m * β) ^ (2 * j + 1) = (m * β) ^ (-j) * β * (m * β) ^ j := by
      have e1 : (2 * j + 1 : ℤ) = j + 1 + j := by ring
      rw [e1, zpow_add, zpow_add, zpow_one, ← mul_assoc, ← mul_assoc, key, mul_assoc _ m,
        ← mul_assoc m m, hm, one_mul]
    rw [e] at hfix
    simp only [Perm.mul_apply] at hfix
    apply hβ1 (((m * β) ^ j) v)
    have := congrArg (fun w => ((m * β) ^ j) w) hfix
    simp only [← Perm.mul_apply, ← mul_assoc, ← zpow_add] at this
    simpa using this

theorem zpow_fix_iff (ρ : Perm V) (i : ℤ) (v : V) : (ρ ^ i) v = v ↔ (ρ ^ i.natAbs) v = v := by
  rcases Int.natAbs_eq i with h | h
  · conv_lhs => rw [h]
    rw [zpow_natCast]
  · conv_lhs => rw [h]
    rw [zpow_neg, zpow_natCast, Perm.inv_eq_iff_eq, eq_comm]

end Action

section Hist
set_option linter.unusedSectionVars false
variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- **Local equivalence** of two blue involutions `β₁, β₂` relative to the red involution `m`,
at scale `k`: the rotations `ρᵢ = m βᵢ` satisfy `ρ₁^n v = v ↔ ρ₂^n v = v` whenever
`1 ≤ n` and `2n ≤ k` (an alternating closed walk of length `2n ≤ k`). -/
def LocEq (k : ℕ) (m β₁ β₂ : Perm V) : Prop :=
  ∀ (v : V) (n : ℕ), 1 ≤ n → 2 * n ≤ k → (((m * β₁) ^ n) v = v ↔ ((m * β₂) ^ n) v = v)

theorem dhom_loc {k : ℕ} {m β₁ β₂ : Perm V} (hm : m * m = 1) (hβ₁ : β₁ * β₁ = 1)
    (hβ₂ : β₂ * β₂ = 1) (hm1 : ∀ v, m v ≠ v) (h₁ : ∀ v, β₁ v ≠ v) (h₂ : ∀ v, β₂ v ≠ v)
    (hloc : LocEq k m β₁ β₂) (x y : D) (v : V) (hx : dlen x ≤ k) :
    dhom m β₁ hm hβ₁ (y * x * y⁻¹) v = v ↔ dhom m β₂ hm hβ₂ (y * x * y⁻¹) v = v := by
  rcases D_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨i', e, hi'⟩ := conj_R y i
    rw [e, dhom_R, dhom_R, zpow_fix_iff, zpow_fix_iff (m * β₂), hi']
    rw [dlen_R] at hx
    by_cases h0 : i.natAbs = 0
    · rw [h0]; simp
    · exact hloc v _ (by omega) hx
  · obtain ⟨i', e⟩ := conj_SR y i
    rw [e, dhom_SR, dhom_SR]
    exact iff_of_false (refl_no_fix m β₁ hm hβ₁ hm1 h₁ i' v) (refl_no_fix m β₂ hm hβ₂ hm1 h₂ i' v)

/-- generators labelling the three kinds of constraints: equality, red partner, blue partner -/
def gen : Fin 3 → D := ![1, SR 0, SR 1]

theorem dlen_gen (l : Fin 3) : dlen (gen l) ≤ 1 := by
  fin_cases l
  · show dlen 1 ≤ 1; rw [dlen_one]; omega
  · show dlen (SR 0) ≤ 1; rw [dlen_SR]; decide
  · show dlen (SR 1) ≤ 1; rw [dlen_SR]; decide

theorem dhom_gen0 {m β : Perm V} (hm : m * m = 1) (hβ : β * β = 1) :
    dhom m β hm hβ (gen 0) = 1 := map_one _
theorem dhom_gen1 {m β : Perm V} (hm : m * m = 1) (hβ : β * β = 1) :
    dhom m β hm hβ (gen 1) = m := by
  show dhom m β hm hβ (SR 0) = m
  rw [dhom_SR, zpow_zero, mul_one]
theorem dhom_gen2 {m β : Perm V} (hm : m * m = 1) (hβ : β * β = 1) :
    dhom m β hm hβ (gen 2) = β := by
  show dhom m β hm hβ (SR 1) = β
  rw [dhom_SR, zpow_one, ← mul_assoc, hm, one_mul]

/-- the three constraint predicates on a map `t : ι → V` -/
def cpred (m β : Perm V) (hm : m * m = 1) (hβ : β * β = 1) (c : ι × ι × Fin 3) (t : ι → V) :
    Prop := dhom m β hm hβ (gen c.2.2) (t c.1) = t c.2.1

/-- "At least" counts agree (labelled-graph homomorphism counts are local). -/
theorem card_atleast_eq {k : ℕ} {m β₁ β₂ : Perm V} (hm : m * m = 1) (hβ₁ : β₁ * β₁ = 1)
    (hβ₂ : β₂ * β₂ = 1) (hm1 : ∀ v, m v ≠ v) (h₁ : ∀ v, β₁ v ≠ v) (h₂ : ∀ v, β₂ v ≠ v)
    (hloc : LocEq k m β₁ β₂) (hι : Fintype.card ι ≤ k) (S : Finset (ι × ι × Fin 3)) :
    (univ.filter (fun t : ι → V => ∀ c ∈ S, cpred m β₁ hm hβ₁ c t)).card
      = (univ.filter (fun t : ι → V => ∀ c ∈ S, cpred m β₂ hm hβ₂ c t)).card := by
  have h := card_sol_eq (ι := ι) (V := V) dlen dlen_mul dlen_inv dlen_one
    (dhom m β₁ hm hβ₁) (dhom m β₂ hm hβ₂)
    (fun x y v hx => dhom_loc hm hβ₁ hβ₂ hm1 h₁ h₂ hloc x y v (hx.trans hι))
    (S.image (fun c => (c.1, c.2.1, gen c.2.2)))
    (by
      intro e he
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp he
      exact dlen_gen _)
  have conv : ∀ (f : D →* Perm V) (t : ι → V),
      IsSol f (S.image (fun c => (c.1, c.2.1, gen c.2.2))) t
        ↔ ∀ c ∈ S, f (gen c.2.2) (t c.1) = t c.2.1 := by
    intro f t; unfold IsSol; exact Finset.forall_mem_image
  simp only [conv] at h
  exact h

/-- **Histogram invariance.**  For locally equivalent blue involutions, the number of injective
`ι`-tuples (`|ι| ≤ k`) with red pattern `Q` and blue pattern `P` is the same. -/
theorem hist_pattern_eq {k : ℕ} {m β₁ β₂ : Perm V} (hm : m * m = 1) (hβ₁ : β₁ * β₁ = 1)
    (hβ₂ : β₂ * β₂ = 1) (hm1 : ∀ v, m v ≠ v) (h₁ : ∀ v, β₁ v ≠ v) (h₂ : ∀ v, β₂ v ≠ v)
    (hloc : LocEq k m β₁ β₂) (hι : Fintype.card ι ≤ k) (P Q : ι → ι → Prop) :
    (univ.filter (fun t : ι → V => Function.Injective t ∧ (∀ i i', m (t i) = t i' ↔ Q i i')
        ∧ ∀ i i', β₁ (t i) = t i' ↔ P i i')).card
      = (univ.filter (fun t : ι → V => Function.Injective t ∧ (∀ i i', m (t i) = t i' ↔ Q i i')
        ∧ ∀ i i', β₂ (t i) = t i' ↔ P i i')).card := by
  have key := card_exact_eq (cpred m β₁ hm hβ₁) (cpred m β₂ hm hβ₂)
    (by intro S; convert card_atleast_eq hm hβ₁ hβ₂ hm1 h₁ h₂ hloc hι S)
    (univ.filter (fun c : ι × ι × Fin 3 => (c.2.2 = 0 ∧ c.1 = c.2.1) ∨ (c.2.2 = 1 ∧ Q c.1 c.2.1)
      ∨ (c.2.2 = 2 ∧ P c.1 c.2.1)))
  have conv : ∀ (β : Perm V) (hβ : β * β = 1) (t : ι → V),
      (∀ c : ι × ι × Fin 3, cpred m β hm hβ c t ↔ c ∈ (univ.filter (fun c : ι × ι × Fin 3 =>
        (c.2.2 = 0 ∧ c.1 = c.2.1) ∨ (c.2.2 = 1 ∧ Q c.1 c.2.1) ∨ (c.2.2 = 2 ∧ P c.1 c.2.1))))
      ↔ (Function.Injective t ∧ (∀ i i', m (t i) = t i' ↔ Q i i')
        ∧ ∀ i i', β (t i) = t i' ↔ P i i') := by
    intro β hβ t
    simp only [cpred, mem_filter, mem_univ, true_and, Prod.forall, Fin.forall_fin_succ,
      dhom_gen0, dhom_gen1, dhom_gen2, Perm.one_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      IsEmpty.forall_iff, and_true]
    constructor
    · intro h
      refine ⟨fun i i' e => ?_, fun i i' => ?_, fun i i' => ?_⟩
      · have := ((h i i').1.mp e); simpa using this
      · have := (h i i').2.1; simpa using this
      · have := (h i i').2.2; simpa using this
    · rintro ⟨h1, h2, h3⟩ i i'
      refine ⟨?_, ?_, ?_⟩
      · simpa using h1.eq_iff
      · simpa using h2 i i'
      · simpa using h3 i i'
  simp only [conv] at key
  convert key

end Hist
end MO286057
