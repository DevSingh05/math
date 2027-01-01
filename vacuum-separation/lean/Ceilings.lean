import Category
import Mathlib.Topology.Baire.CompleteMetrizable

section CeilingsPart

/-!
# Restricted comparisons and slow distinguishability

An arbitrarily long list of ceilings is compatible with all comparison
conditions if only finitely many ceilings constrain each local perturbation
and the comparisons are attainable by these perturbations. A separate
diagonal argument defeats countably many flat bounds with one noise scale.
-/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace VacuumRate.Ceilings

variable {ι κ P Y : Type*} [TopologicalSpace P] [Zero P] [TopologicalSpace Y]

/-- Directed agreement makes every ceiling outside a finite set automatic
on a common parameter neighborhood. The remaining tests persist by continuity. -/
theorem strict {F : ι → P → ℝ} {c : ι → ℝ} {S : Set ι}
    (hs : S.Finite) (hc : ∀ i ∈ S, ContinuousAt (F i) 0)
    (h0 : ∀ i ∈ S, F i 0 < c i)
    (ha : ∀ᶠ p in 𝓝 (0:P), ∀ i ∉ S, F i p < c i) :
    ∀ᶠ p in 𝓝 (0:P), ∀ i, F i p < c i := by
  have he : ∀ᶠ p in 𝓝 (0:P), ∀ i ∈ S, F i p < c i :=
    hs.eventually_all.mpr fun i hi => (hc i hi).eventually (gt_mem_nhds (h0 i hi))
  filter_upwards [he,ha] with p hp hp' i
  by_cases hi : i ∈ S
  · exact hp i hi
  · exact hp' i hi

/-- Convert perturbations giving the comparison arbitrarily close to zero
into the needed relative closure property on the strict set. -/
theorem attainable {φ : P → Y} {A G : Set Y} {q : ι → Y → ℝ} {c : ι → ℝ}
    (hφ : ContinuousAt φ 0) (hnear : ∃ᶠ p in 𝓝 (0:P), φ p ∈ A ∩ G)
    (hq : ∀ i, Continuous (q i)) (h0 : ∀ i, q i (φ 0) < c i)
    {S : Set ι} (hs : S.Finite)
    (ha : ∀ᶠ p in 𝓝 (0:P), ∀ i ∉ S, q i (φ p) < c i) :
    φ 0 ∈ closure ({y ∈ A | ∀ i, q i y < c i} ∩ G) := by
  have he := strict (F := fun i p => q i (φ p)) hs
    (fun i _ => (hq i).continuousAt.comp hφ) (fun i _ => h0 i) ha
  apply mem_closure_iff.mpr
  intro U hU hu
  obtain ⟨p,⟨hp,hg⟩,h,hp'⟩ :=
    (hnear.and_eventually (he.and (hφ.eventually (hU.eventually_mem hu)))).exists
  exact ⟨φ p,hp',⟨hp,h⟩,hg⟩

/-- A dense comparison on the strict set stays dense on its closure.
The common witness need only meet the strict set. -/
theorem restricted [IsCompletelyMetrizableSpace Y] [Countable κ]
    {q : ι → Y → ℝ} {c : ι → ℝ} {D W : Set Y} {G : κ → Set Y}
    (hq : ∀ i, Continuous (q i)) (hd : ∀ y ∈ D, ∀ i, q i y ≤ c i)
    (hw : IsOpen W) (hne : (W ∩ D).Nonempty)
    (ho : ∀ j, IsOpen (G j)) (hmove : ∀ j, D ⊆ closure (D ∩ G j)) :
    ∃ y ∈ W, (∀ i, q i y ≤ c i) ∧ ∀ j, y ∈ G j := by
  let _ : IsCompletelyMetrizableSpace (closure D) :=
    isClosed_closure.isCompletelyMetrizableSpace
  let H : κ → Set (closure D) := fun j => Subtype.val ⁻¹' G j
  have hopen : ∀ j, IsOpen (H j) := fun j => (ho j).preimage continuous_subtype_val
  have hdense : ∀ j, Dense (H j) := by
    intro j
    apply dense_iff_inter_open.mpr
    intro U hu hU
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨x,hx⟩ := hU
    have hx' := closure_minimal (hmove j) isClosed_closure x.property
    obtain ⟨y,hy,hD,hG⟩ := mem_closure_iff.mp hx' V hV hx
    exact ⟨⟨y,subset_closure hD⟩,hy,hG⟩
  have h := dense_iInter_of_isOpen hopen hdense
  obtain ⟨w,hw',hd'⟩ := hne
  obtain ⟨y,hy,hy'⟩ := h.inter_open_nonempty (Subtype.val ⁻¹' W)
    (hw.preimage continuous_subtype_val) ⟨⟨w,subset_closure hd'⟩,hw'⟩
  refine ⟨y,hy,?_,fun j => mem_iInter.mp hy' j⟩
  intro i
  exact closure_minimal (fun z hz => hd z hz i)
    (isClosed_le (hq i) continuous_const) y.property

/-- Make the order of flatness grow with the index. Use only those
orders whose tail bound has already become valid for every earlier row. -/
theorem diagonal {f : ℕ → ℕ → ℝ} (hf : ∀ i, Flat (f i)) :
    ∃ d : ℕ → ℕ, Monotone d ∧ Tendsto d atTop atTop ∧
      ∀ i, ∀ᶠ n in atTop, |f i n| ≤ time n ^ (d n + 1) := by
  have hrow (k : ℕ) :
      ∃ N, ∀ n ≥ N, ∀ i ≤ k, |f i n| ≤ time n ^ (k+1) := by
    apply eventually_atTop.mp
    exact (Set.finite_Iic k).eventually_all.mpr fun i _ => hf i (k+1)
  choose N hN using hrow
  let A (n : ℕ) := (Finset.range (n+1)).filter (fun k => N k ≤ n)
  have mem (k n : ℕ) : k ∈ A n ↔ k ≤ n ∧ N k ≤ n := by simp [A]
  let d (n : ℕ) := (A n).sup id
  have hmono : Monotone d := by
    intro m n h
    apply Finset.sup_mono
    intro k hk
    obtain ⟨ha,hb⟩ := (mem k m).mp hk
    exact (mem k n).mpr ⟨ha.trans h,hb.trans h⟩
  have ht : Tendsto d atTop atTop := by
    apply tendsto_atTop.2
    intro i
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop (N i)] with n hi h'
    exact Finset.le_sup (f := id) ((mem i n).mpr ⟨hi,h'⟩)
  refine ⟨d,hmono,ht,fun i => ?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop i),eventually_ge_atTop (N 0)] with n hi h'
  have hne : (A n).Nonempty := ⟨0,(mem 0 n).mpr ⟨Nat.zero_le _,h'⟩⟩
  have hmem : d n ∈ A n := by simpa [d] using Finset.sup_mem_of_nonempty (f := id) hne
  exact hN (d n) n ((mem _ n).mp hmem).2 i hi

/-- One positive decreasing noise standard deviation beats every power,
yet every row of the countable family has an eventual geometric bound
after division by this noise. -/
theorem adverse_noise {f : ℕ → ℕ → ℝ} (hf : ∀ i, Flat (f i)) :
    ∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧ Antitone σ ∧ Flat σ ∧ Beats σ ∧
      ∀ i, ∀ᶠ n in atTop, |f i n| ≤ time n * σ n := by
  obtain ⟨d,hm,ht,hd⟩ := diagonal hf
  let σ (n : ℕ) := time n ^ d n
  have hp (n : ℕ) : 0 < σ n := pow_pos (time_pos _) _
  have hσ : Flat σ := by
    intro k
    filter_upwards [ht.eventually (eventually_ge_atTop k)] with n hn
    rw [abs_of_pos (hp n)]
    exact pow_le_pow_of_le_one (time_pos _).le (time_le_one _) hn
  refine ⟨σ,hp,?_,hσ,?_,?_⟩
  · intro i j hij
    have htime : time j ≤ time i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    exact (pow_le_pow_left₀ (time_pos j).le htime (d j)).trans
      (pow_le_pow_of_le_one (time_pos i).le (time_le_one i) (hm hij))
  · intro k N
    obtain ⟨n,hn,hlt,hb⟩ := ((eventually_ge_atTop N).and
      ((time_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).and (hσ (k+1)))).exists
    rw [abs_of_pos (hp n),pow_succ] at hb
    exact ⟨n,hn,hb.trans_lt (mul_lt_of_lt_one_right (pow_pos (time_pos _) _) hlt)⟩
  · intro i
    filter_upwards [hd i] with n hn
    rw [pow_succ,mul_comm] at hn
    exact hn

#print axioms strict
#print axioms attainable
#print axioms restricted
#print axioms diagonal
#print axioms adverse_noise
end VacuumRate.Ceilings

end
end CeilingsPart
