/-
The modified blue matching.  Given the red involution `m` and a blue involution `β₁`
(both fixed-point free), we construct a blue involution `β₂` such that
* `β₂` is locally equivalent to `β₁` at scale `k` (`LocEq k m β₁ β₂`), and
* every cycle of `ρ₂ = m β₂` has length at most `2b - 1 = 2⌊k/2⌋ + 1`  (`b = ⌊k/2⌋ + 1`),
  i.e. every alternating cycle of `M ∪ B₂` has at most `2b - 1` red edges.

Construction (a variant of the "cutting" in the written proof, with the same effect): the set
`Big` of vertices lying on alternating cycles with at least `b` red edges is kept as a set, and
its red edges are re-grouped into alternating cycles with between `b` and `2b - 1` red edges
each (cycle type `b, …, b, b + r`); all other cycles are left untouched.
-/
import Mathlib
import MO286057.Dihedral

namespace MO286057
open Finset Equiv

/-- A finite type with at least `b ≥ 2` elements carries a permutation all of whose cycles
have length in `[b, 2b-1]`. -/
theorem exists_perm_periods (α : Type*) [Fintype α] [DecidableEq α] (b : ℕ) (hb : 2 ≤ b)
    (hn : b ≤ Fintype.card α) :
    ∃ τ : Perm α, ∀ y, (∀ n, 1 ≤ n → n < b → (τ ^ n) y ≠ y) ∧
      ∃ n, 1 ≤ n ∧ n ≤ 2 * b - 1 ∧ (τ ^ n) y = y := by
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card α / b = q + 1 :=
    ⟨Fintype.card α / b - 1, by have := Nat.div_pos hn (by omega); omega⟩
  have hdm := Nat.div_add_mod (Fintype.card α) b
  rw [hq] at hdm
  have hr : Fintype.card α % b < b := Nat.mod_lt _ (by omega)
  have hsum : (Multiset.replicate q b + {b + Fintype.card α % b}).sum = Fintype.card α := by
    rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul]
    nlinarith [hdm]
  obtain ⟨τ, hτ⟩ := (Equiv.Perm.exists_with_cycleType_iff (α := α)
    (m := Multiset.replicate q b + {b + Fintype.card α % b})).mpr ⟨hsum.le, by
      intro a ha
      rcases Multiset.mem_add.mp ha with h | h
      · rw [Multiset.eq_of_mem_replicate h]; exact hb
      · rw [Multiset.mem_singleton.mp h]; omega⟩
  refine ⟨τ, fun y => ?_⟩
  have hsupp : τ.support = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Perm.sum_cycleType, hτ, hsum]
  have hy : y ∈ τ.support := by rw [hsupp]; exact Finset.mem_univ _
  have hc : (τ.cycleOf y).support.card ∈ τ.cycleType := by
    rw [Perm.cycleType_def]
    exact Multiset.mem_map_of_mem _ (Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hy)
  rw [hτ] at hc
  have hc' : b ≤ (τ.cycleOf y).support.card ∧ (τ.cycleOf y).support.card ≤ 2 * b - 1 := by
    rcases Multiset.mem_add.mp hc with h | h
    · have := Multiset.eq_of_mem_replicate h; omega
    · have := Multiset.mem_singleton.mp h; omega
  have hcyc := Perm.isCycleOn_support_cycleOf τ y
  have hmem : y ∈ (τ.cycleOf y).support :=
    Perm.mem_support_cycleOf_iff.mpr ⟨Perm.SameCycle.refl _ _, hy⟩
  refine ⟨fun n hn1 hnb h => ?_, _, by omega, hc'.2, (hcyc.pow_apply_eq hmem).mpr dvd_rfl⟩
  have := Nat.le_of_dvd (by omega) ((hcyc.pow_apply_eq hmem).mp h)
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_perm_on (Y : Finset V) (b : ℕ) (hb : 2 ≤ b) (hY : b ≤ Y.card) :
    ∃ τ : Perm V, (∀ v, τ v ∈ Y ↔ v ∈ Y) ∧ ∀ v ∈ Y, (∀ n, 1 ≤ n → n < b → (τ ^ n) v ≠ v) ∧
      ∃ n, 1 ≤ n ∧ n ≤ 2 * b - 1 ∧ (τ ^ n) v = v := by
  obtain ⟨τ₀, h₀⟩ := exists_perm_periods {v // v ∈ Y} b hb (by rw [Fintype.card_coe]; exact hY)
  refine ⟨Perm.ofSubtype τ₀, fun v => Perm.ofSubtype_apply_mem_iff_mem τ₀ v, fun v hv => ?_⟩
  have e : ∀ n, ((Perm.ofSubtype τ₀) ^ n) v = ((τ₀ ^ n) ⟨v, hv⟩ : V) := by
    intro n; rw [← map_pow, Perm.ofSubtype_apply_of_mem _ hv]
  obtain ⟨h1, n, hn1, hn2, hn3⟩ := h₀ ⟨v, hv⟩
  refine ⟨fun n hn hnb h => h1 n hn hnb (Subtype.ext ?_), n, hn1, hn2, ?_⟩
  · rw [← e]; exact h
  · rw [e, hn3]

/-- **Existence of the modified blue matching.** -/
theorem exists_rebuild [LinearOrder V] (k : ℕ) (m β₁ : Perm V) (hm : m * m = 1)
    (hβ₁ : β₁ * β₁ = 1) (hm1 : ∀ v, m v ≠ v) (h₁ : ∀ v, β₁ v ≠ v) :
    ∃ β₂ : Perm V, β₂ * β₂ = 1 ∧ (∀ v, β₂ v ≠ v) ∧ LocEq k m β₁ β₂ ∧
      ∀ v, ∃ n, 1 ≤ n ∧ n ≤ 2 * (k / 2) + 1 ∧ ((m * β₂) ^ n) v = v := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = m * β₁ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = k / 2 + 1 := ⟨_, rfl⟩
  have hmm : ∀ v, m (m v) = v := fun v => by
    have := congrArg (fun f : Perm V => f v) hm; simpa using this
  have hββ : ∀ v, β₁ (β₁ v) = v := fun v => by
    have := congrArg (fun f : Perm V => f v) hβ₁; simpa using this
  obtain ⟨Big, hBig⟩ : ∃ Big : V → Prop,
      ∀ v, Big v ↔ ∀ n, 1 ≤ n → n < b → (ρ ^ n) v ≠ v := ⟨_, fun v => Iff.rfl⟩
  have fix_m : ∀ (n : ℕ) (v : V), (ρ ^ n) (m v) = m v ↔ (ρ ^ n) v = v := by
    intro n v
    have e := rho_zpow_mul m β₁ hm hβ₁ (n : ℤ)
    rw [← hρ] at e
    have e' : (ρ ^ n) (m v) = m ((ρ ^ (-(n : ℤ))) v) := by
      have := congrArg (fun f : Perm V => f v) e
      simpa [zpow_natCast] using this
    rw [e', m.apply_eq_iff_eq, zpow_fix_iff, Int.natAbs_neg, Int.natAbs_natCast]
  have fix_ρ : ∀ (n : ℕ) (v : V), (ρ ^ n) (ρ v) = ρ v ↔ (ρ ^ n) v = v := by
    intro n v
    have : (ρ ^ n) (ρ v) = ρ ((ρ ^ n) v) := by
      rw [← Perm.mul_apply, ← Perm.mul_apply, ← pow_succ, ← pow_succ']
    rw [this, ρ.apply_eq_iff_eq]
  have Big_m : ∀ v, Big (m v) ↔ Big v := fun v => by simp only [hBig, ne_eq, fix_m]
  have Big_ρ : ∀ v, Big (ρ v) ↔ Big v := fun v => by simp only [hBig, ne_eq, fix_ρ]
  have hβρ : ∀ v, β₁ v = m (ρ v) := by
    intro v; rw [hρ, Perm.mul_apply, hmm]
  have Big_β : ∀ v, Big (β₁ v) ↔ Big v := fun v => by rw [hβρ, Big_m, Big_ρ]
  obtain ⟨Y, memY⟩ : ∃ Y : Finset V, ∀ v, v ∈ Y ↔ Big v ∧ v < m v :=
    ⟨univ.filter (fun v => Big v ∧ v < m v), fun v => by simp⟩
  have Yor : ∀ v, Big v → v ∉ Y → m v ∈ Y := by
    intro v hB hv
    have hlt : ¬ v < m v := fun h => hv ((memY v).mpr ⟨hB, h⟩)
    rw [memY, Big_m, hmm]
    exact ⟨hB, lt_of_le_of_ne (not_lt.mp hlt) (hm1 v)⟩
  have YmY : ∀ v, v ∈ Y → m v ∉ Y := by
    intro v hv hmv
    rw [memY] at hv hmv
    rw [hmm] at hmv
    exact lt_asymm hv.2 hmv.2
  have YBig : ∀ v, v ∈ Y → Big v := fun v hv => ((memY v).mp hv).1
  -- the permutation `τ` of `Y` with all cycle lengths in `[b, 2b-1]`
  obtain ⟨τ, hτY, hτ⟩ : ∃ τ : Perm V, (∀ v, τ v ∈ Y ↔ v ∈ Y) ∧
      ∀ v ∈ Y, (∀ n, 1 ≤ n → n < b → (τ ^ n) v ≠ v) ∧
        ∃ n, 1 ≤ n ∧ n ≤ 2 * b - 1 ∧ (τ ^ n) v = v := by
    by_cases hb1 : b = 1
    · exact ⟨1, fun v => Iff.rfl, fun v _ => ⟨fun n h1 h2 => by omega, 1, le_rfl, by omega, rfl⟩⟩
    by_cases hYe : ∃ v, Big v
    · obtain ⟨v₀, hv₀⟩ := hYe
      refine exists_perm_on Y b (by omega) ?_
      have Bigpow : ∀ i : ℕ, Big ((ρ ^ i) v₀) := by
        intro i
        induction i with
        | zero => simpa using hv₀
        | succ i ih => rw [pow_succ', Perm.mul_apply, Big_ρ]; exact ih
      obtain ⟨rep, repY, rep_cases⟩ : ∃ rep : V → V, (∀ w, Big w → rep w ∈ Y) ∧
          ∀ w, rep w = w ∨ rep w = m w := by
        refine ⟨fun w => if w ∈ Y then w else m w, fun w hw => ?_, fun w => ?_⟩
        · by_cases h : w ∈ Y
          · simp only [if_pos h]; exact h
          · simp only [if_neg h]; exact Yor w hw h
        · by_cases h : w ∈ Y
          · left; simp only [if_pos h]
          · right; simp only [if_neg h]
      have noII : ∀ i j : ℕ, (ρ ^ i) v₀ ≠ m ((ρ ^ j) v₀) := by
        intro i j h
        apply refl_no_fix m β₁ hm hβ₁ hm1 h₁ ((i : ℤ) + j) v₀
        have e := rho_zpow_mul m β₁ hm hβ₁ (-(i : ℤ))
        rw [neg_neg] at e
        rw [zpow_add, ← mul_assoc, ← e, ← hρ]
        simp only [Perm.mul_apply, zpow_natCast, zpow_neg]
        rw [← h, pinv_apply]
      have noI : ∀ i j : ℕ, i < j → j < b → (ρ ^ i) v₀ ≠ (ρ ^ j) v₀ := by
        intro i j hij hjb h
        apply (hBig v₀).mp hv₀ (j - i) (by omega) (by omega)
        have e : (ρ ^ j) v₀ = (ρ ^ i) ((ρ ^ (j - i)) v₀) := by
          rw [← Perm.mul_apply, ← pow_add]; congr 2; omega
        rw [e] at h
        exact ((ρ ^ i).injective h).symm
      calc b = (Finset.range b).card := (Finset.card_range b).symm
        _ ≤ Y.card := Finset.card_le_card_of_injOn (fun i => rep ((ρ ^ i) v₀))
            (fun i _ => repY _ (Bigpow i)) (by
            intro i hi j hj h
            simp only [Finset.coe_range, Set.mem_Iio] at hi hj
            dsimp only at h
            by_contra hne
            rcases rep_cases ((ρ ^ i) v₀) with e1 | e1 <;>
              rcases rep_cases ((ρ ^ j) v₀) with e2 | e2 <;> rw [e1, e2] at h
            · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
              · exact noI i j hlt hj h
              · exact noI j i hlt hi h.symm
            · exact noII i j h
            · exact noII j i h.symm
            · have h' := m.injective h
              rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
              · exact noI i j hlt hj h'
              · exact noI j i hlt hi h'.symm)
    · exact ⟨1, fun v => Iff.rfl, fun v hv => absurd ⟨v, YBig v hv⟩ hYe⟩
  have hτY' : ∀ v, τ⁻¹ v ∈ Y ↔ v ∈ Y := fun v => by rw [← hτY (τ⁻¹ v), papply_inv]
  -- the new blue involution
  obtain ⟨f, f_nb, f_Y, f_nY⟩ : ∃ f : V → V, (∀ v, ¬ Big v → f v = β₁ v) ∧
      (∀ v, v ∈ Y → f v = m (τ v)) ∧ (∀ v, Big v → v ∉ Y → f v = τ⁻¹ (m v)) := by
    refine ⟨fun v => if Big v then (if v ∈ Y then m (τ v) else τ⁻¹ (m v)) else β₁ v,
      fun v h => if_neg h, fun v hv => ?_, fun v hB hv => ?_⟩
    · simp only [if_pos (YBig v hv), if_pos hv]
    · simp only [if_pos hB, if_neg hv]
  have ff : ∀ v, f (f v) = v := by
    intro v
    by_cases hB : Big v
    · by_cases hY : v ∈ Y
      · have hw : τ v ∈ Y := (hτY v).mpr hY
        have hBw : Big (m (τ v)) := (Big_m _).mpr (YBig _ hw)
        rw [f_Y v hY, f_nY _ hBw (YmY _ hw), hmm, pinv_apply]
      · have hmv : m v ∈ Y := Yor v hB hY
        have hw : τ⁻¹ (m v) ∈ Y := (hτY' _).mpr hmv
        rw [f_nY v hB hY, f_Y _ hw, papply_inv, hmm]
    · rw [f_nb v hB, f_nb _ (fun h => hB ((Big_β v).mp h)), hββ]
  have f_ne : ∀ v, f v ≠ v := by
    intro v h
    by_cases hB : Big v
    · by_cases hY : v ∈ Y
      · rw [f_Y v hY] at h
        have hw : τ v ∈ Y := (hτY v).mpr hY
        have : m v ∈ Y := by
          have e := congrArg m h; rw [hmm] at e; rw [← e]; exact hw
        exact YmY v hY this
      · rw [f_nY v hB hY] at h
        have hw : τ⁻¹ (m v) ∈ Y := (hτY' _).mpr (Yor v hB hY)
        rw [h] at hw
        exact hY hw
    · rw [f_nb v hB] at h; exact h₁ v h
  refine ⟨⟨f, f, ff, ff⟩, Equiv.ext fun v => ff v, f_ne, ?_⟩
  obtain ⟨ρ₂, hρ₂⟩ : ∃ ρ₂ : Perm V, ρ₂ = m * (⟨f, f, ff, ff⟩ : Perm V) := ⟨_, rfl⟩
  have hρ₂f : ∀ v, ρ₂ v = m (f v) := fun v => by rw [hρ₂]; rfl
  have r_nb : ∀ v, ¬ Big v → ρ₂ v = ρ v := fun v h => by
    rw [hρ₂f, f_nb v h, hρ]; rfl
  have r_Y : ∀ v, v ∈ Y → ρ₂ v = τ v := fun v h => by rw [hρ₂f, f_Y v h, hmm]
  have r_nY : ∀ v, Big v → v ∉ Y → ρ₂ v = m (τ⁻¹ (m v)) := fun v hB h => by
    rw [hρ₂f, f_nY v hB h]
  have P1 : ∀ (n : ℕ) (v : V), ¬ Big v → (ρ₂ ^ n) v = (ρ ^ n) v := by
    intro n
    induction n with
    | zero => intro v _; rfl
    | succ n ih =>
      intro v hv
      rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply, r_nb v hv]
      exact ih _ (fun h => hv ((Big_ρ v).mp h))
  have P2 : ∀ (n : ℕ) (v : V), v ∈ Y → (ρ₂ ^ n) v = (τ ^ n) v := by
    intro n
    induction n with
    | zero => intro v _; rfl
    | succ n ih =>
      intro v hv
      rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply, r_Y v hv]
      exact ih _ ((hτY v).mpr hv)
  have P3 : ∀ (n : ℕ) (v : V), Big v → v ∉ Y → (ρ₂ ^ n) v = m (((τ⁻¹) ^ n) (m v)) := by
    intro n
    induction n with
    | zero => intro v _ _; simp [hmm]
    | succ n ih =>
      intro v hB hv
      have hw : τ⁻¹ (m v) ∈ Y := (hτY' _).mpr (Yor v hB hv)
      rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply, r_nY v hB hv,
        ih _ ((Big_m _).mpr (YBig _ hw)) (YmY _ hw), hmm]
  have inv_fix : ∀ (n : ℕ) (w : V), ((τ⁻¹) ^ n) w = w ↔ (τ ^ n) w = w := by
    intro n w; rw [inv_pow, Perm.inv_eq_iff_eq, eq_comm]
  rw [← hρ₂]
  refine ⟨?_, ?_⟩
  · intro v n hn1 hn2
    rw [← hρ, ← hρ₂]
    have hnb : n < b := by omega
    by_cases hB : Big v
    · refine iff_of_false ((hBig v).mp hB n hn1 hnb) ?_
      by_cases hY : v ∈ Y
      · rw [P2 n v hY]; exact (hτ v hY).1 n hn1 hnb
      · rw [P3 n v hB hY]
        intro h
        have e := congrArg m h
        rw [hmm, inv_fix] at e
        exact (hτ _ (Yor v hB hY)).1 n hn1 hnb e
    · rw [P1 n v hB]
  · intro v
    by_cases hB : Big v
    · by_cases hY : v ∈ Y
      · obtain ⟨n, hn1, hn2, hn3⟩ := (hτ v hY).2
        exact ⟨n, hn1, by omega, by rw [P2 n v hY]; exact hn3⟩
      · obtain ⟨n, hn1, hn2, hn3⟩ := (hτ _ (Yor v hB hY)).2
        exact ⟨n, hn1, by omega, by rw [P3 n v hB hY, (inv_fix n _).mpr hn3, hmm]⟩
    · rw [hBig] at hB
      push Not at hB
      obtain ⟨n, hn1, hn2, hn3⟩ := hB
      refine ⟨n, hn1, by omega, ?_⟩
      rw [P1 n v (fun h => (hBig v).mp h n hn1 hn2 hn3)]; exact hn3

end MO286057
