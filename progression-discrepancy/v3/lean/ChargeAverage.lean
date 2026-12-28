import ChargeStrip

namespace ChargeTernary
noncomputable section
open ChargeWeights Lanes Finset
open Weighted (q3)

/-- Averaged ternary inequality with arbitrary maps into the retained
    times. For the first split take total coefficient w A₁/W₁. For
    each of the remaining three splits take the empty set of products. -/
theorem row {τ ι : Type*} (T : Finset τ) (hT : T.Nonempty) (x y z : τ → ℝ)
    {w δ γ u : ℝ} (hw : 1 ≤ w) (d : valid w δ γ)
    (hx : ∀ t ∈ T, 0 ≤ x t ∧ x t ≤ 1) (hy : ∀ t ∈ T, 0 ≤ y t ∧ y t ≤ 1)
    (hz : ∀ t ∈ T, 0 ≤ z t ∧ z t ≤ 1)
    (hs : ∀ t ∈ T, u ≤ (x+y+z) t ∧ (x+y+z) t ≤ u+q3)
    (I : Finset ι) (a : ι → ℝ) (l r : ι → τ → τ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hγ : ∑ i ∈ I, a i = γ)
    (hl : ∀ i ∈ I, ∀ t ∈ T, l i t ∈ T)
    (hr : ∀ i ∈ I, ∀ t ∈ T, r i t ∈ T) :
    4/3*(var T x + var T y + var T z + w*var T (x+y+z) +
      avg T (fun t => ∑ i ∈ I, a i *
        Chords.gain ((x+y+z) (l i t)) ((x+y+z) t) ((x+y+z) (r i t))) -
      δ*avg T (cap ∘ (x+y+z))) ≤ ternary w δ := by
  obtain ⟨v,hv⟩ := products (ι:=ι) d u
  have hbound (t : τ) (ht : t ∈ T) :
      (x t-v/3)^2+(y t-v/3)^2+(z t-v/3)^2+w*((x+y+z) t-v)^2 +
        (∑ i ∈ I, a i*Chords.gain ((x+y+z) (l i t)) ((x+y+z) t) ((x+y+z) (r i t))) -
        δ*(cap ∘ (x+y+z)) t ≤ ternary w δ / (4/3) := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4/3)).mpr
    rw [mul_comm]
    exact hv (x t) (y t) (z t) (hx t ht) (hy t ht) (hz t ht) (hs t ht)
      I a (fun i => (x+y+z) (l i t)) (fun i => (x+y+z) (r i t)) ha hγ
      (fun i hi => hs _ (hl i hi t ht)) (fun i hi => hs _ (hr i hi t ht))
  have hp : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr hT
  have h₀ : 0 ≤ w := by linarith
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ)<4/3)]
  have hv' := add_le_add (add_le_add (add_le_add (min_center T hT x (v/3))
    (min_center T hT y (v/3))) (min_center T hT z (v/3)))
      (mul_le_mul_of_nonneg_left (min_center T hT (x+y+z) v) h₀)
  refine (sub_le_sub (add_le_add hv' le_rfl) le_rfl).trans ?_
  unfold avg
  rw [← add_div, ← add_div, ← mul_div_assoc, ← add_div, ← add_div, ← mul_div_assoc,
      ← sub_div, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm _ (T.card:ℝ)]
  simpa only [sum_const, nsmul_eq_mul] using (sum_le_sum hbound)

end
end ChargeTernary
