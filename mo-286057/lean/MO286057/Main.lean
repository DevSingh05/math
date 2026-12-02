/-
Assembly of the main theorem.
-/
import Mathlib
import MO286057.Statement
import MO286057.Symmetrise
import MO286057.Transitive
import MO286057.Dihedral
import MO286057.Rebuild
import MO286057.Components

namespace MO286057
open Equiv MulAction

section Core
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Aut(M)`: the permutations commuting with the matching involution `m`. -/
def autGroup (m : Perm V) : Subgroup (Perm V) := Subgroup.centralizer {m}

omit [Fintype V] [DecidableEq V] in
theorem mem_autGroup {m h : Perm V} : h ∈ autGroup m ↔ m * h = h * m := by
  unfold autGroup; rw [Subgroup.mem_centralizer_iff]; simp

/-- The `Aut(M)`-orbit of an injective tuple is its red-pattern class. -/
theorem mem_orbit_aut_iff {ι : Type*} [DecidableEq ι] [Fintype ι] (m : Perm V)
    (hm2 : ∀ v, m (m v) = v) (hm1 : ∀ v, m v ≠ v) (a t : ι ↪ V) :
    t ∈ orbit (autGroup m) a ↔ ∀ i i', m (t i) = t i' ↔ m (a i) = a i' := by
  constructor
  · rintro ⟨⟨h, hh⟩, rfl⟩ i i'
    have hc : ∀ v, m (h v) = h (m v) := fun v => by
      have := congrArg (fun f : Perm V => f v) (mem_autGroup.mp hh); simpa using this
    show m (h (a i)) = h (a i') ↔ _
    rw [hc, h.apply_eq_iff_eq]
  · intro hpat
    obtain ⟨h, hc, hs⟩ := exists_centralizer_extend m hm2 hm1 a t a.injective t.injective
      (fun i i' => (hpat i i').symm) Finset.univ
    exact ⟨⟨h, mem_autGroup.mpr hc⟩, Function.Embedding.ext fun i => hs i (Finset.mem_univ _)⟩

/-- The double-coset histogram is the joint (red pattern, blue pattern) count, where the blue
involution is `g m g⁻¹`. -/
theorem hist_eq_pat {j : ℕ} (m : Perm V) (hm2 : ∀ v, m (m v) = v) (hm1 : ∀ v, m v ≠ v)
    (a b : Fin j ↪ V) (g : Perm V) :
    hist (autGroup m) a b g = (@Finset.filter _ (fun t : Fin j → V => Function.Injective t ∧
      (∀ i i', m (t i) = t i' ↔ m (b i) = b i') ∧
      ∀ i i', (g * m * g⁻¹) (t i) = t i' ↔ m (a i) = a i') (Classical.decPred _)
        Finset.univ).card := by
  classical
  unfold hist
  refine Finset.card_bij (fun t _ => ⇑t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    have ht1 := (mem_orbit_aut_iff m hm2 hm1 b t).mp ht.1
    have ht2 := (mem_orbit_aut_iff m hm2 hm1 a (g⁻¹ • t)).mp ht.2
    refine ⟨t.injective, ht1, fun i i' => ?_⟩
    rw [← ht2 i i']
    show g (m (g⁻¹ (t i))) = t i' ↔ m (g⁻¹ (t i)) = g⁻¹ (t i')
    rw [Perm.eq_inv_iff_eq]
  · intro t _ t' _ h; exact DFunLike.coe_injective h
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine ⟨⟨t, ht.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(mem_orbit_aut_iff m hm2 hm1 b ⟨t, ht.1⟩).mpr ht.2.1,
      (mem_orbit_aut_iff m hm2 hm1 a (g⁻¹ • (⟨t, ht.1⟩ : Fin j ↪ V))).mpr fun i i' => ?_⟩
    rw [← ht.2.2 i i']
    show m (g⁻¹ (t i)) = g⁻¹ (t i') ↔ g (m (g⁻¹ (t i))) = t i'
    rw [Perm.eq_inv_iff_eq]

omit [Fintype V] [DecidableEq V] in
theorem conj_invol {m : Perm V} (hm : m * m = 1) (g : Perm V) :
    (g * m * g⁻¹) * (g * m * g⁻¹) = 1 := by
  rw [show (g * m * g⁻¹) * (g * m * g⁻¹) = g * (m * m) * g⁻¹ by group, hm]; group

omit [Fintype V] [DecidableEq V] in
theorem conj_fpf {m : Perm V} (hm1 : ∀ v, m v ≠ v) (g : Perm V) (v : V) :
    (g * m * g⁻¹) v ≠ v := by
  intro h
  apply hm1 (g⁻¹ v)
  simp only [Perm.mul_apply] at h
  exact Perm.eq_inv_iff_eq.mpr h

/-- A fixed-point-free involution has cycle type `2, 2, …, 2`. -/
theorem cycleType_invol (σ : Perm V) (hσ : σ * σ = 1) (h1 : ∀ v, σ v ≠ v) :
    σ.cycleType = Multiset.replicate (Fintype.card V / 2) 2 := by
  have hall : ∀ n ∈ σ.cycleType, n = 2 := by
    intro n hn
    have h2 := Perm.two_le_of_mem_cycleType hn
    have hd : n ∣ 2 := (Perm.dvd_of_mem_cycleType hn).trans
      (orderOf_dvd_of_pow_eq_one (by rw [pow_two, hσ]))
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hrep := Multiset.eq_replicate_of_mem hall
  have hsum := Perm.sum_cycleType σ
  have hsupp : σ.support = Finset.univ := by
    ext v; simp [Perm.mem_support, h1 v]
  rw [hsupp, Finset.card_univ, hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
  rw [hrep]
  congr 1
  omega

/-- Any two fixed-point-free involutions are conjugate. -/
theorem exists_conj (m β : Perm V) (hm : m * m = 1) (hβ : β * β = 1) (hm1 : ∀ v, m v ≠ v)
    (hβ1 : ∀ v, β v ≠ v) : ∃ g : Perm V, g * m * g⁻¹ = β := by
  have : IsConj m β := by
    rw [Perm.isConj_iff_cycleType_eq, cycleType_invol m hm hm1, cycleType_invol β hβ hβ1]
  exact isConj_iff.mp this

/-- **Core theorem** (involution form, arbitrary finite linearly ordered vertex type):
for a fixed-point-free involution `m` there is a probability weight on `Perm V` which is exactly
`k`-tuple-uniform and such that for every outcome `π` every cycle of `m · (π m π⁻¹)` has length
at most `2⌊k/2⌋ + 1`. -/
theorem core [LinearOrder V] (k : ℕ) (m : Perm V) (hm : m * m = 1) (hm1 : ∀ v, m v ≠ v) :
    ∃ μ : Perm V → ℚ, IsProbabilityWeight μ ∧ TupleUniform k μ ∧
      ∀ π, μ π ≠ 0 → ∀ v, ∃ n, 1 ≤ n ∧ n ≤ 2 * (k / 2) + 1 ∧
        ((m * (π * m * π⁻¹)) ^ n) v = v := by
  have hm2 : ∀ v, m (m v) = v := fun v => by
    have := congrArg (fun f : Perm V => f v) hm; simpa using this
  have ex : ∀ σ : Perm V, ∃ g : Perm V, LocEq k m (σ * m * σ⁻¹) (g * m * g⁻¹) ∧
      ∀ v, ∃ n, 1 ≤ n ∧ n ≤ 2 * (k / 2) + 1 ∧ ((m * (g * m * g⁻¹)) ^ n) v = v := by
    intro σ
    obtain ⟨β₂, h2, h2', hloc, hsmall⟩ :=
      exists_rebuild k m (σ * m * σ⁻¹) hm (conj_invol hm σ) hm1 (conj_fpf hm1 σ)
    obtain ⟨g, rfl⟩ := exists_conj m β₂ hm h2 hm1 h2'
    exact ⟨g, hloc, hsmall⟩
  choose c hcloc hcsmall using ex
  refine ⟨mu (autGroup m) c, ⟨mu_nonneg _ c, mu_sum _ c⟩, ?_, ?_⟩
  · intro j hj a b
    have hc : ∀ σ, hist (autGroup m) a b (c σ) = hist (autGroup m) a b σ := by
      intro σ
      rw [hist_eq_pat m hm2 hm1, hist_eq_pat m hm2 hm1]
      have := hist_pattern_eq (ι := Fin j) hm (conj_invol hm σ) (conj_invol hm (c σ)) hm1
        (conj_fpf hm1 σ) (conj_fpf hm1 (c σ)) (hcloc σ) (by simpa using hj)
        (fun i i' => m (a i) = a i') (fun i i' => m (b i) = b i')
      convert this.symm
    have := Equiv.Perm.isMultiplyPretransitive V j
    have e := mu_event (autGroup m) c a b hc
    rw [cnt_div_card, Fintype.card_embedding_eq, Fintype.card_fin] at e
    rw [← e]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact Function.Embedding.ext h
    · intro h i; rw [← h]; rfl
  · intro π hπ v
    obtain ⟨σ, u, hu, w, hw, rfl⟩ := mu_ne_zero _ hπ
    have hu' := mem_autGroup.mp hu
    have hw' := mem_autGroup.mp hw
    have e0 : w * m * w⁻¹ = m := by rw [← hw', mul_inv_cancel_right]
    have e1 : u * c σ * w * m * (u * c σ * w)⁻¹ = u * (c σ * m * (c σ)⁻¹) * u⁻¹ := by
      calc u * c σ * w * m * (u * c σ * w)⁻¹
          = u * c σ * (w * m * w⁻¹) * (c σ)⁻¹ * u⁻¹ := by group
        _ = u * (c σ * m * (c σ)⁻¹) * u⁻¹ := by rw [e0]; group
    have e2 : m * (u * (c σ * m * (c σ)⁻¹) * u⁻¹) = u * (m * (c σ * m * (c σ)⁻¹)) * u⁻¹ := by
      calc m * (u * (c σ * m * (c σ)⁻¹) * u⁻¹)
          = (m * u) * (c σ * m * (c σ)⁻¹) * u⁻¹ := by group
        _ = (u * m) * (c σ * m * (c σ)⁻¹) * u⁻¹ := by rw [hu']
        _ = u * (m * (c σ * m * (c σ)⁻¹)) * u⁻¹ := by group
    obtain ⟨n, hn1, hn2, hn3⟩ := hcsmall σ (u⁻¹ v)
    refine ⟨n, hn1, hn2, ?_⟩
    rw [e1, e2, conj_pow, Perm.mul_apply, Perm.mul_apply, hn3, papply_inv]

end Core

/-- **Main theorem** (MathOverflow 286057 (a)), exactly as stated in `Statement.lean`. -/
theorem main : MainStatement := by
  intro k N _ _ _ M hM
  choose f hf using hM
  have hadjf : ∀ v, M.Adj v (f v) := fun v => (hf v).1
  have huniq : ∀ v y, M.Adj v y → y = f v := fun v => (hf v).2
  have ff : ∀ v, f (f v) = v := fun v => (huniq (f v) v (hadjf v).symm).symm
  obtain ⟨m, hmf⟩ : ∃ m : Perm (Fin N), ∀ v, m v = f v := ⟨⟨f, f, ff, ff⟩, fun _ => rfl⟩
  have hm : m * m = 1 := Equiv.ext fun v => by rw [Perm.mul_apply, hmf, hmf, ff]; rfl
  have hm1 : ∀ v, m v ≠ v := fun v h => by
    have := hadjf v; rw [← hmf, h] at this; exact M.irrefl this
  obtain ⟨μ, hμ, hU, hC⟩ := core k m hm hm1
  refine ⟨μ, hμ, hU, fun π hπ c => ?_⟩
  have hadj : ∀ x y, (M ⊔ M.map π.toEmbedding).Adj x y → y = m x ∨ y = (π * m * π⁻¹) x := by
    intro x y h
    rw [SimpleGraph.sup_adj] at h
    rcases h with h | h
    · left; rw [hmf]; exact huniq x y h
    · right
      rw [SimpleGraph.map_adj] at h
      obtain ⟨x', y', hxy, rfl, rfl⟩ := h
      show π y' = π (m (π⁻¹ (π x')))
      rw [pinv_apply, hmf, huniq x' y' hxy]
  have := component_bound (M ⊔ M.map π.toEmbedding) m (π * m * π⁻¹) hm (conj_invol hm π) hadj
    (2 * (k / 2) + 1) (hC π hπ) c
  omega

end MO286057

#print axioms MO286057.main
#print axioms MO286057.core
#print axioms MO286057.prob_eq
#print axioms MO286057.mu_event
#print axioms MO286057.hist_pattern_eq
#print axioms MO286057.exists_rebuild
#print axioms MO286057.component_bound
