import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
The exchange in one prime band and the measure comparison used in Moving.tex.
All other bands and the outer factor of the layer are absorbed in q.
The higher retained primes form H.
-/

namespace PrimeExchange

open Finset MeasureTheory
open scoped ENNReal

/-- The numerator and denominator satisfy the rules of this band.
The retained subset K has exactly m elements. Some member divides the
numerator, and no prime from the higher bands divides the numerator. -/
def Valid (P H : Finset ℕ) (m q : ℕ) (z : ℕ × ℕ) : Prop :=
  z.1 < z.2 ∧ (∀ r ∈ H, ¬r ∣ z.1) ∧
    ∃ K : Finset ℕ, K ⊆ P ∧ K.card = m ∧
      z.2 = (∏ p ∈ K, p) * q ∧ ∃ p ∈ K, p ∣ z.1

/-- For a fixed point of the circle, f gives its distance to each centre. -/
def Covered (f : ℝ → ℝ) (R : ℝ) (z : ℕ × ℕ) : Prop :=
  f (z.1 / (z.2 : ℝ)) * (z.2 : ℝ)^2 < R

/-- A common rescaling of both entries preserves the centre. If the new
denominator is at most twice as large, fourfold dilation suffices. -/
theorem dilate {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) {R : ℝ}
    {u p b n : ℕ} (hu : 0 < u) (hp : 0 < p) (hn : 0 < n)
    (hle : u ≤ 2 * p) (hc : Covered f R (p*b,p*n)) :
    Covered f (4 * R) (u*b,u*n) := by
  have cancel (s : ℕ) (hs : 0 < s) :
      ((s*b : ℕ) : ℝ) / ((s*n : ℕ) : ℝ) = (b : ℝ) / n := by
    push_cast
    field_simp
  unfold Covered at hc ⊢
  simp only [cancel p hp, cancel u hu] at hc ⊢
  have hsq : ((u*n : ℕ) : ℝ)^2 ≤ 4 * ((p*n : ℕ) : ℝ)^2 := by
    have ht : ((u*n : ℕ) : ℝ) ≤ 2 * ((p*n : ℕ) : ℝ) := by
      exact_mod_cast (show u*n ≤ 2*(p*n) by rw [← mul_assoc]; gcongr)
    nlinarith [sq_nonneg (((u*n : ℕ) : ℝ) - 2*((p*n : ℕ) : ℝ)),
      mul_nonneg (sub_nonneg.mpr ht)
        (show 0 ≤ 2 * ((p*n : ℕ) : ℝ) + ((u*n : ℕ) : ℝ) by positivity)]
  linarith [mul_le_mul_of_nonneg_left hsq (hf ((b : ℝ) / n))]

/-- Each covered pair has at least one plus the omission count distinct
partners, including itself, which satisfy all the rules and cover the
same point after fourfold dilation. -/
theorem exchange {P H : Finset ℕ} {m q : ℕ} {z : ℕ × ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hh : ∀ r ∈ H, Nat.Prime r)
    (hband : ∀ u ∈ P, ∀ p ∈ P, u ≤ 2 * p) (hsep : Disjoint H P)
    {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) {R : ℝ}
    (hz : Valid P H m q z) (hc : Covered f R z) :
    ∃ W : Finset (ℕ × ℕ), W.card = P.card - m + 1 ∧
      ∀ w ∈ W, Valid P H m q w ∧ Covered f (4 * R) w := by
  rcases z with ⟨a,d⟩
  rcases hz with ⟨had,hhi,K,hsub,hcard,hd,p,hpK,hpa⟩
  change a < d at had
  change d = (∏ v ∈ K, v) * q at hd
  change p ∣ a at hpa
  obtain ⟨b,rfl⟩ := hpa
  let n := (∏ v ∈ K.erase p, v) * q
  have hdn : d = p*n := by
    dsimp [n]
    rw [hd, ← mul_assoc, mul_comm p, prod_erase_mul _ _ hpK]
  clear hd
  subst d
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at had)
  have hbn : b < n := lt_of_mul_lt_mul_left' had
  let U := insert p (P \ K)
  have hU : U.card = P.card - m + 1 := by
    dsimp [U]
    rw [card_insert_of_notMem (by simp [hpK]), card_sdiff_of_subset hsub,hcard]
  have inj : Function.Injective (fun u : ℕ => (u*b,u*n)) := by
    intro u v huv
    exact Nat.eq_of_mul_eq_mul_right hn (congrArg Prod.snd huv)
  refine ⟨U.image (fun u => (u*b,u*n)), (card_image_of_injective U inj).trans hU, ?_⟩
  intro w hw
  rcases mem_image.mp hw with ⟨u,hu,rfl⟩
  have hus : u ∈ P ∧ u ∉ K.erase p := by
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨hsub hpK, notMem_erase _ _⟩
    · obtain ⟨huP,huK⟩ := mem_sdiff.mp hu
      exact ⟨huP, fun h => huK (mem_erase.mp h).2⟩
  have hu0 := (hp u hus.1).pos
  refine ⟨?_,dilate hf hu0 (hp p (hsub hpK)).pos hn (hband u hus.1 p (hsub hpK)) hc⟩
  refine ⟨Nat.mul_lt_mul_of_pos_left hbn hu0, ?_, insert u (K.erase p), ?_, ?_, ?_, ?_⟩
  · intro r hr hdiv
    rcases (hh r hr).dvd_mul.mp hdiv with hru | hrb
    · have he := (Nat.prime_dvd_prime_iff_eq (hh r hr) (hp u hus.1)).mp hru
      exact disjoint_left.mp hsep hr (he ▸ hus.1)
    · exact hhi r hr (dvd_mul_of_dvd_right hrb p)
  · exact insert_subset hus.1 ((erase_subset _ _).trans hsub)
  · rw [card_insert_of_notMem hus.2, card_erase_of_mem hpK, ← hcard]
    have := card_pos.mpr ⟨p,hpK⟩
    omega
  · change u*n = _
    rw [prod_insert hus.2, mul_assoc]
  · exact ⟨u,mem_insert_self _ _,dvd_mul_right u b⟩

/-- A pointwise multiplicity lower bound controls the measure of a union. -/
theorem cover_measure {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (I : Finset ι) (E : ι → Set α) (B : Set α) (k : ℕ)
    (hB : MeasurableSet B) (hE : ∀ i ∈ I, MeasurableSet (E i))
    (h : ∀ x ∈ B, ∃ W : Finset ι, W ⊆ I ∧ k ≤ W.card ∧ ∀ i ∈ W, x ∈ E i) :
    (k : ℝ≥0∞) * μ B ≤ ∑ i ∈ I, μ (E i) := by
  have hm (i) (hi : i ∈ I) : Measurable ((E i).indicator (1 : α → ℝ≥0∞)) :=
    measurable_const.indicator (hE i hi)
  have hmB : Measurable (B.indicator (1 : α → ℝ≥0∞)) :=
    measurable_const.indicator hB
  have hp (x) : (k : ℝ≥0∞) * B.indicator (1 : α → ℝ≥0∞) x ≤
      ∑ i ∈ I, (E i).indicator (1 : α → ℝ≥0∞) x := by
    by_cases hx : x ∈ B
    · obtain ⟨W,hW,hn,hw⟩ := h x hx
      rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      calc
        (k : ℝ≥0∞) ≤ (W.card : ℝ≥0∞) := by exact_mod_cast hn
        _ = ∑ i ∈ W, (E i).indicator (1 : α → ℝ≥0∞) x := by
          rw [sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))
            (fun i hi => Set.indicator_of_mem (hw i hi) (1 : α → ℝ≥0∞))]
          simp
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hW (fun _ _ _ => bot_le)
    · simp [Set.indicator_of_notMem hx]
  have hi := lintegral_mono (μ := μ) hp
  rw [lintegral_const_mul _ hmB, lintegral_indicator_one hB,
      lintegral_finsetSum _ hm] at hi
  exact hi.trans_eq (sum_congr rfl (fun i hi => lintegral_indicator_one (hE i hi)))

/-- In a finite list containing every valid pair, the union of the narrow
arcs costs at most the sum of the enlarged arc measures divided by one
plus the number of missing primes. -/
theorem exchange_measure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {P H : Finset ℕ} {m q : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hh : ∀ r ∈ H, Nat.Prime r)
    (hband : ∀ u ∈ P, ∀ p ∈ P, u ≤ 2 * p) (hsep : Disjoint H P)
    (I : Finset (ℕ × ℕ)) (hI : ∀ z, Valid P H m q z → z ∈ I)
    (f : α → ℝ → ℝ) (hf : ∀ x t, 0 ≤ f x t) (R : ℝ)
    (hE : ∀ z ∈ I, MeasurableSet {x | Covered (f x) (4*R) z})
    (hB : MeasurableSet {x | ∃ z, Valid P H m q z ∧ Covered (f x) R z}) :
    ((P.card - m + 1 : ℕ) : ℝ≥0∞) *
      μ {x | ∃ z, Valid P H m q z ∧ Covered (f x) R z} ≤
      ∑ z ∈ I, μ {x | Covered (f x) (4*R) z} := by
  apply cover_measure μ I (fun z => {x | Covered (f x) (4*R) z}) _ _ hB hE
  rintro x ⟨z,hz,hx⟩
  obtain ⟨W,hW,hw⟩ := exchange hp hh hband hsep (hf x) hz hx
  exact ⟨W, fun w hv => hI w (hw w hv).1, hW.ge, fun w hv => (hw w hv).2⟩

end PrimeExchange

#print axioms PrimeExchange.exchange
#print axioms PrimeExchange.cover_measure

#print axioms PrimeExchange.exchange_measure
