import Prefix

/-!
# Excluding an atom on a test intersection

The ratio theorem supplies a finite limit for the aggregate test error.
This module uses it to exclude an atom without interchanging an infinite sum
and a limit. The finite approximation to each open set need not be uniform
in mass, only included in the indicated set at each stage.
-/

open MeasureTheory Set Filter Topology PiNat
namespace Exclusion
abbrev Bits := ℕ → Bool

theorem avoids {μ σ : Measure Bits} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {O : Set Bits} {U G : ℕ → Set Bits} {A : ℕ → ℕ → Set Bits}
    {p : ℕ → ℝ} {x : Bits} {M L : ℝ}
    (hp : ∀ n, 0 < p n) (hG : ∀ i, IsOpen (G i))
    (hA : ∀ n i, MeasurableSet (A n i) ∧ A n i ⊆ (O ∩ G i) ∩ U n)
    (hs : HasSum (fun i => μ.real (O ∩ G i)) M)
    (ht : Tendsto (fun n => (M - ∑ i ∈ Finset.range n, μ.real (A n i)) / p n)
      atTop (𝓝 L))
    (hc : ∀ l, Tendsto (fun n => μ.real ((O \ U n) ∩ cylinder x l) / p n)
      atTop (𝓝 (σ.real (cylinder x l))))
    (hx : 0 < σ.real {x}) :
    x ∉ ⋂ i, G i := by
  intro h
  obtain ⟨r, hr⟩ := exists_nat_gt (L / σ.real {x})
  let S := ⋂ i ∈ Finset.range r, G i
  have hsx : x ∈ S := mem_iInter₂.mpr fun i _ => mem_iInter.mp h i
  have ho : IsOpen S := isOpen_biInter_finset fun i _ => hG i
  obtain ⟨V,⟨z,l,rfl⟩,hz,hu⟩ :=
    (isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hsx ho
  have hsub : cylinder x l ⊆ S := (mem_cylinder_iff_eq.mp hz).symm ▸ hu
  have hlim : (r : ℝ) * σ.real (cylinder x l) ≤ L := by
    apply le_of_tendsto_of_tendsto ((hc l).const_mul (r : ℝ)) ht
    filter_upwards [eventually_ge_atTop r] with n hn
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (hp n).le
    let gap := fun i => μ.real (O ∩ G i) - μ.real (A n i)
    have hgap (i : ℕ) : 0 ≤ gap i :=
      sub_nonneg.mpr (measureReal_mono ((hA n i).2.trans inter_subset_left))
    calc
      _ = ∑ _i ∈ Finset.range r, μ.real ((O \ U n) ∩ cylinder x l) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range r, gap i := by
        apply Finset.sum_le_sum
        intro i hi
        unfold gap
        rw [← measureReal_sdiff ((hA n i).2.trans inter_subset_left) (hA n i).1]
        refine measureReal_mono ?_
        exact fun _ hy => ⟨⟨hy.1.1, mem_iInter₂.mp (hsub hy.2) i hi⟩,
          fun e => hy.1.2 ((hA n i).2 e).2⟩
      _ ≤ ∑ i ∈ Finset.range n, gap i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun i _ _ => hgap i
      _ ≤ _ := by
        unfold gap
        rw [Finset.sum_sub_distrib]
        have he := hs.summable.sum_le_tsum (Finset.range n) (fun i _ => measureReal_nonneg)
        exact sub_le_sub (he.trans_eq hs.tsum_eq) le_rfl
  have hpt : σ.real {x} ≤ σ.real (cylinder x l) :=
    measureReal_mono (singleton_subset_iff.mpr (self_mem_cylinder x l))
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg r)).trans hlim))
    ((div_lt_iff₀ hx).mp hr)

#print axioms Exclusion.avoids
end Exclusion
