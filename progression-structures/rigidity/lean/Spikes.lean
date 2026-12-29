import Mathlib.Tactic

/-!
Finite estimates for the proof of large steps forced by multiplicative prediction.
The cyclic order is given by the positive gaps between consecutive points.
-/
namespace ForcedSteps
open Finset

/-- Two independent real samples in an interval of diameter D. -/
theorem pair_variance {ι : Type*} (I : Finset ι) (x : ι → ℝ) (D : ℝ)
    (h : ∀ i ∈ I, ∀ j ∈ I, x i - x j ≤ D) :
    (∑ i ∈ I, ∑ j ∈ I, (x i - x j)^2) ≤ (I.card:ℝ)^2 * D^2 / 2 := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp
  obtain ⟨r, hr, hmin⟩ := exists_min_image I x hI
  let z (i : ι) := x i - x r - D/2
  have bound (i : ι) (hi : i ∈ I) : z i ^ 2 ≤ D^2/4 := by
    dsimp [z]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hmin i hi)) (sub_nonneg.mpr (h i hi r hr))]
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (D^2/2 - 2*(z i * z j)) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      rw [show x i - x j = z i - z j by dsimp [z]; ring]
      nlinarith [bound i hi, bound j hj]
    _ = (I.card:ℝ)^2 * D^2 / 2 - 2*(∑ i ∈ I, z i)^2 := by
      rw [sq (∑ i ∈ I, z i), sum_mul_sum]
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]
      ring
    _ ≤ _ := sub_le_self _ (by positivity)

/-- The tangent inequality for reciprocal squares, with denominators cleared. -/
theorem tangent {x m k : ℝ} (hx : 0 < x) (hm : 0 ≤ m) (hk : 0 < k) :
    3*m^2*k - 2*m^3*x ≤ k^3 * (1/x^2) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [show 0 ≤ (m*x-k)^2*(2*m*x+k) by positivity]

variable {m : ℕ} [NeZero m]

/-- Clockwise arc to the kth successor, using gaps indexed modulo m. -/
def arc (g : ZMod m → ℝ) (k : ℕ) (i : ZMod m) : ℝ :=
  ∑ j ∈ range k, g (i+j)

/-- At each fixed offset, the cyclic shift permutes the gap indices. -/
theorem arc_sum (g : ZMod m → ℝ) (hs : ∑ i, g i = 1) (k : ℕ) :
    ∑ i, arc g k i = (k:ℝ) := by
  unfold arc
  rw [sum_comm]
  have tr (j : ℕ) : ∑ i : ZMod m, g (i+j) = 1 := by
    rw [← hs]
    exact Fintype.sum_equiv (Equiv.addRight (j : ZMod m)) _ _ (fun _ => rfl)
  simp [tr]

theorem inverse_squares (g : ZMod m → ℝ) (hp : ∀ i, 0 < g i)
    (hs : ∑ i, g i = 1) {k : ℕ} (hk : 0 < k) :
    (m:ℝ)^3/k^2 ≤ ∑ i, 1/(arc g k i)^2 := by
  have pos (i : ZMod m) : 0 < arc g k i :=
    sum_pos (fun _ _ => hp _) ⟨0, mem_range.mpr hk⟩
  have pk : 0 < (k:ℝ) := by exact_mod_cast hk
  have aux := sum_le_sum (s := univ)
    (fun i _ => tangent (pos i) (Nat.cast_nonneg m) pk)
  rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    ← mul_sum, arc_sum g hs, ← mul_sum] at aux
  apply le_of_mul_le_mul_left _ pk
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [aux]

theorem clipped (g : ZMod m → ℝ) (hp : ∀ i, 0 < g i)
    (hs : ∑ i, g i = 1) {k : ℕ} (hk : 0 < k) {T : ℝ} (hT : 0 < T) :
    (m:ℝ)^3/k^2 - (m:ℝ)^3/T^2 ≤
      ∑ i : ZMod m, if arc g k i ≤ T/m then 1/(arc g k i)^2 else 0 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have each (i : ZMod m) :
      1/(arc g k i)^2 ≤
      (if arc g k i ≤ T/m then 1/(arc g k i)^2 else 0) + (m:ℝ)^2/T^2 := by
    split_ifs with h
    · exact le_add_of_nonneg_right (by positivity)
    · have h' := lt_of_not_ge h
      have hs' := pow_le_pow_left₀ (by positivity) h'.le 2
      rw [zero_add, show (m:ℝ)^2/T^2 = 1/(T/m)^2 by field_simp]
      exact one_div_le_one_div_of_le (by positivity) hs'
  have hh := sum_le_sum (s := univ) fun i _ => each i
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hh
  rw [sub_le_iff_le_add, show (m:ℝ)^3/T^2 = m*((m:ℝ)^2/T^2) by ring]
  exact (inverse_squares g hp hs hk).trans hh

omit [NeZero m] in
/-- Distinct clockwise arcs of fewer than half the points cannot be reversals. -/
theorem unique_pair {i j : ZMod m} {k l L : ℕ}
    (hk : k ∈ Icc 1 L) (hl : l ∈ Icc 1 L) (hL : 2*L < m)
    (h : (i = j ∧ i+k = j+l) ∨ (i = j+l ∧ i+k = j)) :
    k = l ∧ i = j := by
  rw [mem_Icc] at hk hl
  rcases h with ⟨hi, h'⟩ | ⟨hi, h'⟩
  · subst j
    have hc : (k : ZMod m) = l := add_left_cancel h'
    have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt (by omega : k < m),
        ZMod.val_natCast_of_lt (by omega : l < m)] at hv
    exact ⟨hv, rfl⟩
  · rw [hi, add_assoc, ← Nat.cast_add] at h'
    have hc : ((l+k : ℕ) : ZMod m) = 0 :=
      add_left_cancel (h'.trans (add_zero j).symm)
    have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt (by omega : l+k < m), ZMod.val_zero] at hv
    omega

/-- Absolute difference of the original labels of the endpoints. -/
def diff (a : ZMod m → ℕ) (p : ℕ × ZMod m) : ℕ :=
  max (a p.2) (a (p.2+p.1)) - min (a p.2) (a (p.2+p.1))

/-- Each original label difference d occurs at most m-d times. -/
theorem multiplicity (a : ZMod m → ℕ) (ha : ∀ i, a i < m) (hinj : Function.Injective a)
    {L : ℕ} (hL : 2*L < m) (d : ℕ) :
    #{p ∈ (Icc 1 L ×ˢ (univ : Finset (ZMod m))) | diff a p = d} ≤ m-d := by
  let low (p : ℕ × ZMod m) := min (a p.2) (a (p.2+p.1))
  rw [← card_range (m-d)]
  apply card_le_card_of_injOn low
  · intro p hp
    have e := (mem_filter.mp hp).2
    rw [mem_coe, mem_range]
    unfold low
    unfold diff at e
    have h₁ := ha p.2
    have h₂ := ha (p.2+p.1)
    omega
  · rintro ⟨k,i⟩ hp ⟨l,j⟩ hq h
    have hp' := mem_filter.mp hp
    have hq' := mem_filter.mp hq
    have hk : k ∈ Icc 1 L := (mem_product.mp hp'.1).1
    have hl : l ∈ Icc 1 L := (mem_product.mp hq'.1).1
    have ep := hp'.2
    have eq := hq'.2
    dsimp [diff] at ep eq
    dsimp [low] at h
    have e : (a i = a j ∧ a (i+k) = a (j+l)) ∨ (a i = a (j+l) ∧ a (i+k) = a j) := by
      omega
    have hh : (i = j ∧ i+k = j+l) ∨ (i = j+l ∧ i+k = j) :=
      e.imp (fun t => ⟨hinj t.1, hinj t.2⟩) (fun t => ⟨hinj t.1, hinj t.2⟩)
    obtain ⟨rfl, rfl⟩ := unique_pair hk hl hL hh
    rfl

/-- The finite tapered estimate for all successor orders at once.
The hypothesis on w charges only the arcs of length at most T/m. -/
theorem tapered (a : ZMod m → ℕ) (ha : ∀ i, a i < m) (hinj : Function.Injective a)
    (g : ZMod m → ℝ) (hp : ∀ i, 0 < g i) (hs : ∑ i, g i = 1)
    {L : ℕ} (hL : 2*L < m) {T : ℝ} (hT : 0 < T)
    (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d)
    (h : ∀ k ∈ Icc 1 L, ∀ i, arc g k i ≤ T/m → 1/(arc g k i)^2 ≤ w (diff a (k,i))) :
    (m:ℝ)^3 * ((∑ k ∈ Icc 1 L, 1/(k:ℝ)^2) - L/T^2) ≤
    ∑ d ∈ range m, ((m:ℝ) - d)*w d := by
  let S := Icc 1 L ×ˢ (univ : Finset (ZMod m))
  have maps (p : ℕ × ZMod m) (_ : p ∈ S) : diff a p ∈ range m := by
    rw [mem_range]
    unfold diff
    have h₁ := ha p.2
    have h₂ := ha (p.2+p.1)
    omega
  calc
    _ = ∑ k ∈ Icc 1 L, ((m:ℝ)^3/k^2 - (m:ℝ)^3/T^2) := by
      rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          mul_sub, mul_sum]
      simp only [← mul_div_assoc, mul_one]
      ring
    _ ≤ ∑ p ∈ S, w (diff a p) := by
      unfold S
      rw [sum_product]
      refine sum_le_sum fun k hk => (clipped g hp hs (mem_Icc.mp hk).1 hT).trans ?_
      refine sum_le_sum fun i _ => ?_
      split_ifs with he
      · exact h k hk i he
      · exact hw _
    _ ≤ _ := by
      rw [← sum_fiberwise_of_maps_to maps]
      refine sum_le_sum fun d hd => ?_
      have c := multiplicity a ha hinj hL d
      calc
        _ = ∑ _p ∈ S with diff a _p = d, w d := by
          exact sum_congr rfl fun p he => congrArg w (mem_filter.mp he).2
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (hw d)
          rw [← Nat.cast_sub (mem_range.mp hd).le]
          exact_mod_cast c

end ForcedSteps
#print axioms ForcedSteps.pair_variance
#print axioms ForcedSteps.tangent
#print axioms ForcedSteps.arc_sum
#print axioms ForcedSteps.inverse_squares
#print axioms ForcedSteps.clipped
#print axioms ForcedSteps.unique_pair
#print axioms ForcedSteps.multiplicity
#print axioms ForcedSteps.tapered
