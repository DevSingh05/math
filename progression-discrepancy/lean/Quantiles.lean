import Visits

namespace Quantiles
open Finset
variable {ι : Type}

/-- A cut leaving little mass above, but sufficient mass at and above. -/
theorem choose (I : Finset ι) (p : ι → ℝ) (H : ι → ℤ)
    (hne : I.Nonempty) (h1 : ∑ i ∈ I, p i = 1)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ b : ℤ, (∑ i ∈ I with b < H i, p i) < r ∧
      r ≤ ∑ i ∈ I with b ≤ H i, p i := by
  classical
  let J := I.image H
  let A := J.filter (fun b => r ≤ ∑ i ∈ I with b ≤ H i, p i)
  have hn : A.Nonempty := by
    obtain ⟨i,hi,hmin⟩ := I.exists_min_image H hne
    refine ⟨H i,mem_filter.mpr ⟨mem_image_of_mem _ hi,?_⟩⟩
    rwa [filter_true_of_mem hmin,h1]
  let b := A.max' hn
  have hb : b ∈ A := max'_mem _ _
  refine ⟨b,?_,(mem_filter.mp hb).2⟩
  by_contra! h
  have hu : (I.filter fun i => b < H i).Nonempty := by
    by_contra! he
    rw [he,sum_empty] at h
    exact (not_le.mpr hr) h
  obtain ⟨j,hj,hmin⟩ := exists_min_image _ H hu
  have hq := (mem_filter.mp hj).2
  have he : (I.filter fun i => b < H i) = (I.filter fun i => H j ≤ H i) := by
    ext i
    simp only [mem_filter]
    exact ⟨fun hi => ⟨hi.1,hmin i (mem_filter.mpr hi)⟩,fun hi => ⟨hi.1, hq.trans_le hi.2⟩⟩
  have hA : H j ∈ A := by
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hj).1,?_⟩
    rwa [he] at h
  exact (not_le.mpr hq) (le_max' A _ hA)


theorem rectangle (I : Finset ι) (p : ι → ℝ) (H : ι → ℤ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (b R : ℤ) :
    (∑ i ∈ I with H i < b-R, p i) * (∑ j ∈ I with b ≤ H j, p j) ≤
      ∑ i ∈ I, ∑ j ∈ I, if R < H j - H i then p i*p j else 0 := by
  simp only [sum_filter,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have hh := mul_nonneg (hp i hi) (hp j hj)
  split_ifs <;> first | omega | simp_all

theorem tails {low high top r : ℝ} (hl : 0 ≤ low) (ht : top < r)
    (hr : 0 < r) (hh : r ≤ high) (hp : low*high ≤ r^2) :
    low + top ≤ 2*r := by
  have h := mul_le_mul_of_nonneg_left hh hl
  have h' : low ≤ r := le_of_mul_le_mul_right (by nlinarith) hr
  linarith

theorem averaging (I : Finset ι) (r : ι → ℝ) (hr : ∀ i ∈ I, 0 ≤ r i) :
    (∑ i ∈ I, Real.sqrt (r i))^2 ≤ (I.card:ℝ) * ∑ i ∈ I, r i := by
  have b := Visits.cs I (fun i => Real.sqrt (r i))
  have he : ∑ i ∈ I, (Real.sqrt (r i))^2 = ∑ i ∈ I, r i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hr i hi)
  rwa [he] at b
end Quantiles
