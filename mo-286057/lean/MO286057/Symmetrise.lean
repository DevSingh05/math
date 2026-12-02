/-
M1 / M2: the abstract symmetrisation lemma and the averaging step.
Pure orbit–stabiliser counting for a finite group acting on a finite set.
-/
import Mathlib

namespace MO286057
open scoped Classical
open MulAction

section OneGroup
set_option linter.unusedSectionVars false
variable (K : Type*) {X : Type*} [Group K] [Fintype K] [MulAction K X] [Fintype X]

/-- number of group elements carrying `a` to `s` -/
noncomputable def cnt (a s : X) : ℕ := (Finset.univ.filter (fun h : K => h • a = s)).card

theorem cnt_eq_of_mem {a s : X} (hs : s ∈ orbit K a) : cnt K a s = cnt K a a := by
  obtain ⟨h₀, rfl⟩ := hs
  unfold cnt
  refine Finset.card_bij' (fun h _ => h₀⁻¹ * h) (fun h _ => h₀ * h) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [mul_smul, hh, inv_smul_smul]
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [mul_smul, hh]
  · intro h _; simp
  · intro h _; simp

theorem cnt_eq_zero {a s : X} (hs : s ∉ orbit K a) : cnt K a s = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro h _ hh
  exact hs ⟨h, hh⟩

theorem cnt_symm (a s : X) : cnt K s a = cnt K a s := by
  unfold cnt
  refine Finset.card_bij' (fun h _ => h⁻¹) (fun h _ => h⁻¹) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [← hh, inv_smul_smul]
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    rw [← hh, inv_smul_smul]
  · intro h _; simp
  · intro h _; simp

/-- Averaging a function over a group orbit map: every fibre of `h ↦ h • a` has the same size. -/
theorem sum_smul_eq (a : X) (f : X → ℕ) :
    ∑ h : K, f (h • a) = cnt K a a * ∑ s with s ∈ orbit K a, f s := by
  have h1 : ∑ h : K, f (h • a) = ∑ s : X, cnt K a s * f s := by
    rw [← Finset.sum_fiberwise (Finset.univ) (fun h : K => h • a) (fun h => f (h • a))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => f s)
      (fun h hh => by rw [(Finset.mem_filter.mp hh).2])]
    simp [cnt]
  rw [h1, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · rw [cnt_eq_of_mem K hs]
  · rw [cnt_eq_zero K hs, zero_mul]

/-- orbit–stabiliser in the form used below -/
theorem card_eq_cnt_mul (a : X) :
    Fintype.card K = cnt K a a * (Finset.univ.filter (fun s => s ∈ orbit K a)).card := by
  have := sum_smul_eq K a (fun _ => 1)
  simpa using this

/-- **Symmetrisation lemma (M1), counting form.**  For any map `φ : X → X`, the number of pairs
`(u, v) ∈ K × K` with `u • φ (v • a) = b` is `|Stab a| · |Stab b|` times the number of points `s`
of the orbit of `a` whose image `φ s` lies in the orbit of `b`. -/
theorem card_pairs (φ : X → X) (a b : X) :
    (Finset.univ.filter (fun p : K × K => p.1 • φ (p.2 • a) = b)).card
      = cnt K a a * cnt K b b *
        (Finset.univ.filter (fun s => s ∈ orbit K a ∧ φ s ∈ orbit K b)).card := by
  have h1 : (Finset.univ.filter (fun p : K × K => p.1 • φ (p.2 • a) = b)).card
      = ∑ v : K, cnt K b (φ (v • a)) := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← cnt_symm, cnt, Finset.card_filter]
  rw [h1, sum_smul_eq K a (fun s => cnt K b (φ s)), mul_assoc]
  congr 1
  rw [Finset.card_filter, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ orbit K a
  · by_cases ht : φ s ∈ orbit K b
    · simp [hs, ht, cnt_eq_of_mem K ht]
    · simp [hs, ht, cnt_eq_zero K ht]
  · simp [hs]

/-- **Symmetrisation lemma (M1), probability form**: with `U, V` independent uniform on `K`,
`P(U • φ (V • a) = b) = #{s ∈ K·a : φ s ∈ K·b} / (|K·a| · |K·b|)`. -/
theorem prob_pairs (φ : X → X) (a b : X) :
    ((Finset.univ.filter (fun p : K × K => p.1 • φ (p.2 • a) = b)).card : ℚ)
        / (Fintype.card K : ℚ) ^ 2
      = ((Finset.univ.filter (fun s => s ∈ orbit K a ∧ φ s ∈ orbit K b)).card : ℚ)
        / (((Finset.univ.filter (fun s => s ∈ orbit K a)).card : ℚ)
            * ((Finset.univ.filter (fun s => s ∈ orbit K b)).card : ℚ)) := by
  have ha := card_eq_cnt_mul K a
  have hb := card_eq_cnt_mul K b
  have hK : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ha' : (cnt K a a : ℚ) * ((Finset.univ.filter (fun s => s ∈ orbit K a)).card : ℚ)
      = Fintype.card K := by exact_mod_cast ha.symm
  have hb' : (cnt K b b : ℚ) * ((Finset.univ.filter (fun s => s ∈ orbit K b)).card : ℚ)
      = Fintype.card K := by exact_mod_cast hb.symm
  have h1 : ((Finset.univ.filter (fun s => s ∈ orbit K a)).card : ℚ) ≠ 0 := by
    intro h; rw [h, mul_zero] at ha'; exact hK ha'.symm
  have h2 : ((Finset.univ.filter (fun s => s ∈ orbit K b)).card : ℚ) ≠ 0 := by
    intro h; rw [h, mul_zero] at hb'; exact hK hb'.symm
  rw [card_pairs K φ a b, div_eq_div_iff (pow_ne_zero 2 hK) (mul_ne_zero h1 h2)]
  push_cast
  rw [show ((Fintype.card K : ℚ)) ^ 2
      = ((cnt K a a : ℚ) * ((Finset.univ.filter (fun s => s ∈ orbit K a)).card : ℚ))
        * ((cnt K b b : ℚ) * ((Finset.univ.filter (fun s => s ∈ orbit K b)).card : ℚ)) from by
    rw [ha', hb']; ring]
  ring

end OneGroup

section Subgroup
variable {G X : Type*} [Group G] [Fintype G] [MulAction G X] [Fintype X] (H : Subgroup G)

/-- the double-coset histogram: points `t` of the `H`-orbit of `b` with `g⁻¹ • t` in the
`H`-orbit of `a` (this is the form used in the written proof) -/
noncomputable def hist (a b : X) (g : G) : ℕ :=
  (Finset.univ.filter (fun t : X => t ∈ orbit H b ∧ g⁻¹ • t ∈ orbit H a)).card

/-- number of pairs `(u, v) ∈ H × H` with `(u g v) • a = b` -/
noncomputable def pairs (a b : X) (g : G) : ℕ :=
  (Finset.univ.filter (fun p : H × H => ((p.1 : G) * g * (p.2 : G)) • a = b)).card

/-- **M1 for a subgroup `H ≤ G` and `g ∈ G`**:
`#{(u,v) ∈ H² : u g v a = b} = |Stab_H a| |Stab_H b| · #{t ∈ H b : g⁻¹ t ∈ H a}`. -/
theorem pairs_eq (a b : X) (g : G) :
    pairs H a b g = cnt H a a * cnt H b b * hist H a b g := by
  have h := card_pairs H (fun x : X => g • x) a b
  have e1 : pairs H a b g
      = (Finset.univ.filter (fun p : H × H => p.1 • (fun x : X => g • x) (p.2 • a) = b)).card := by
    unfold pairs
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_smul, Subgroup.smul_def]
  have e2 : hist H a b g
      = (Finset.univ.filter (fun s : X => s ∈ orbit H a ∧ g • s ∈ orbit H b)).card := by
    unfold hist
    refine Finset.card_bij' (fun t _ => g⁻¹ • t) (fun s _ => g • s) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨ht.2, by simpa using ht.1⟩
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨hs.2, by simpa using hs.1⟩
    · intro t _; simp
    · intro s _; simp
  rw [e1, e2, h]

/-- **M1, probability form** (`U, V` independent uniform on `H`):
`P(U g V a = b) = #{t ∈ H·b : g⁻¹ t ∈ H·a} / (|H·a| |H·b|)`. -/
theorem prob_eq (a b : X) (g : G) :
    (pairs H a b g : ℚ) / (Fintype.card H : ℚ) ^ 2
      = (hist H a b g : ℚ)
        / (((Finset.univ.filter (fun s : X => s ∈ orbit H a)).card : ℚ)
            * ((Finset.univ.filter (fun s : X => s ∈ orbit H b)).card : ℚ)) := by
  have ha := card_eq_cnt_mul H a
  have hb := card_eq_cnt_mul H b
  have hK : (Fintype.card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ha' : (cnt H a a : ℚ) * ((Finset.univ.filter (fun s : X => s ∈ orbit H a)).card : ℚ)
      = Fintype.card H := by exact_mod_cast ha.symm
  have hb' : (cnt H b b : ℚ) * ((Finset.univ.filter (fun s : X => s ∈ orbit H b)).card : ℚ)
      = Fintype.card H := by exact_mod_cast hb.symm
  have h1 : ((Finset.univ.filter (fun s : X => s ∈ orbit H a)).card : ℚ) ≠ 0 := by
    intro h; rw [h, mul_zero] at ha'; exact hK ha'.symm
  have h2 : ((Finset.univ.filter (fun s : X => s ∈ orbit H b)).card : ℚ) ≠ 0 := by
    intro h; rw [h, mul_zero] at hb'; exact hK hb'.symm
  rw [pairs_eq H a b g, div_eq_div_iff (pow_ne_zero 2 hK) (mul_ne_zero h1 h2)]
  push_cast
  rw [show ((Fintype.card H : ℚ)) ^ 2
      = ((cnt H a a : ℚ) * ((Finset.univ.filter (fun s : X => s ∈ orbit H a)).card : ℚ))
        * ((cnt H b b : ℚ) * ((Finset.univ.filter (fun s : X => s ∈ orbit H b)).card : ℚ)) from by
    rw [ha', hb']; ring]
  ring

/-- `U σ V` is uniform when `σ` is uniform: summing the pair counts over all `σ ∈ G`. -/
theorem sum_pairs (a b : X) :
    ∑ σ : G, pairs H a b σ = Fintype.card H ^ 2 * cnt G a b := by
  unfold pairs
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ p : H × H, (∑ σ : G, if ((p.1 : G) * σ * (p.2 : G)) • a = b then 1 else 0) = cnt G a b := by
    intro p
    rw [cnt, Finset.card_filter]
    exact Fintype.sum_equiv ((Equiv.mulLeft (p.1 : G)).trans (Equiv.mulRight (p.2 : G))) _ _
      (fun σ => by simp; congr)
  rw [Finset.sum_congr rfl (fun p _ => this p)]
  simp [sq]

/-- The output distribution: pick `σ ∈ G` uniformly, then `U, V ∈ H` uniformly and
independently, and output `U · c(σ) · V`. -/
noncomputable def mu (c : G → G) (π : G) : ℚ :=
  (∑ σ : G, ((Finset.univ.filter (fun p : H × H => (p.1 : G) * c σ * (p.2 : G) = π)).card : ℚ))
    / ((Fintype.card G : ℚ) * (Fintype.card H : ℚ) ^ 2)

theorem mu_nonneg (c : G → G) (π : G) : 0 ≤ mu H c π := by
  unfold mu; positivity

theorem mu_sum (c : G → G) : ∑ π : G, mu H c π = 1 := by
  unfold mu
  rw [← Finset.sum_div, Finset.sum_comm]
  have : ∀ σ : G, ∑ π : G,
      ((Finset.univ.filter (fun p : H × H => (p.1 : G) * c σ * (p.2 : G) = π)).card : ℚ)
        = (Fintype.card H : ℚ) ^ 2 := by
    intro σ
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (H × H)))
      (t := (Finset.univ : Finset G)) (f := fun p : H × H => (p.1 : G) * c σ * (p.2 : G))
      (fun _ _ => Finset.mem_univ _)
    have h2 : (Fintype.card (H × H) : ℚ) = (Fintype.card H : ℚ) ^ 2 := by
      rw [Fintype.card_prod]; push_cast; ring
    rw [← h2, ← Finset.card_univ, this]
    push_cast
    rfl
  rw [Finset.sum_congr rfl (fun σ _ => this σ)]
  have hG : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hK : (Fintype.card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem mu_ne_zero {c : G → G} {π : G} (h : mu H c π ≠ 0) :
    ∃ σ : G, ∃ u ∈ H, ∃ v ∈ H, π = u * c σ * v := by
  by_contra hcon
  apply h
  unfold mu
  have : ∀ σ : G, (Finset.univ.filter (fun p : H × H => (p.1 : G) * c σ * (p.2 : G) = π)) = ∅ := by
    intro σ
    rw [Finset.filter_eq_empty_iff]
    intro p _ hp
    exact hcon ⟨σ, p.1, p.1.2, p.2, p.2.2, hp.symm⟩
  simp [this]

/-- **Averaging step (M2).**  If the histogram `hist H a b` is unchanged by `c`
(`hist (c σ) = hist σ` for every `σ`), then under `mu H c` the event `π • a = b` has exactly
the probability it has under the uniform distribution on `G`. -/
theorem mu_event (c : G → G) (a b : X) (hc : ∀ σ, hist H a b (c σ) = hist H a b σ) :
    ∑ π with π • a = b, mu H c π = (cnt G a b : ℚ) / Fintype.card G := by
  unfold mu
  rw [← Finset.sum_div, Finset.sum_comm]
  have key : ∀ σ : G, ∑ π with π • a = b,
      ((Finset.univ.filter (fun p : H × H => (p.1 : G) * c σ * (p.2 : G) = π)).card : ℚ)
        = (pairs H a b σ : ℚ) := by
    intro σ
    have e : pairs H a b σ = pairs H a b (c σ) := by rw [pairs_eq, pairs_eq, hc]
    rw [e]
    unfold pairs
    have := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ.filter (fun p : H × H => ((p.1 : G) * c σ * (p.2 : G)) • a = b)))
      (t := (Finset.univ.filter (fun π : G => π • a = b)))
      (f := fun p : H × H => (p.1 : G) * c σ * (p.2 : G))
      (fun p hp => by simpa using hp)
    rw [this]
    push_cast
    refine Finset.sum_congr rfl fun π hπ => ?_
    congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    constructor
    · intro h; exact ⟨by rw [h]; exact hπ, h⟩
    · intro h; exact h.2
  rw [Finset.sum_congr rfl (fun σ _ => key σ)]
  have := sum_pairs H a b
  have hG : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hK : (Fintype.card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← Nat.cast_sum, this]
  push_cast
  field_simp

/-- For a transitive action the uniform probability of `π • a = b` is `1/|X|`. -/
theorem cnt_div_card [IsPretransitive G X] (a b : X) :
    (cnt G a b : ℚ) / Fintype.card G = 1 / Fintype.card X := by
  have hb : b ∈ orbit G a := by rw [orbit_eq_univ]; trivial
  have h := card_eq_cnt_mul G a
  have hu : (Finset.univ.filter (fun s : X => s ∈ orbit G a)) = Finset.univ := by
    rw [Finset.filter_eq_self]; intro s _; rw [orbit_eq_univ]; trivial
  rw [hu, Finset.card_univ] at h
  have hG : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [cnt_eq_of_mem G hb, h]
  have hX : (Fintype.card X : ℚ) ≠ 0 := by
    intro h0; rw [h] at hG; push_cast at hG; rw [h0, mul_zero] at hG; exact hG rfl
  have hc : (cnt G a a : ℚ) ≠ 0 := by
    intro h0; rw [h] at hG; push_cast at hG; rw [h0, zero_mul] at hG; exact hG rfl
  push_cast
  field_simp

end Subgroup
end MO286057
