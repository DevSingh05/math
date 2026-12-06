import OMAStatements.S_oeis_a330445

namespace KotesovecTransform
open PowerSeries OMA.S_oeis_a330445

def b (j : ℕ) : ℚ := ∑ d ∈ j.divisors, (-1 : ℚ)^(d+1)

theorem regroup (n : ℕ) :
    a n = (n.factorial : ℚ) * ∑ j ∈ Finset.Icc 1 n,
      (b j / j) * coeff n ((exp ℚ - 1)^j) := by
  let I := Finset.Icc 1 n
  let P := I ×ˢ I
  let U := exp ℚ - 1
  let g := fun v : ℕ × ℕ => v.1*v.2
  let f := fun v : ℕ × ℕ => ((-1 : ℚ)^(v.2+1)/(g v : ℕ)) * coeff n (U^(g v))
  have hf : ∑ v ∈ P, f v = ∑ v ∈ P.filter (fun v => g v ∈ I), f v := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v hv hnot
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hv
    have hpos := Nat.mul_pos (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h2).1
    have hg : n < g v := by
      by_contra! hle
      exact hnot (Finset.mem_filter.mpr ⟨hv, Finset.mem_Icc.mpr ⟨hpos,hle⟩⟩)
    have horder := le_order_pow_of_constantCoeff_eq_zero (g v)
      (show constantCoeff U = 0 by simp [U,constantCoeff_exp])
    have hc := coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast hg) horder)
    simp [f,hc]
  have fiber (j : ℕ) (hj : j ∈ I) : P.filter (fun v => g v = j) = j.divisorsAntidiagonal := by
    ext v
    constructor
    · intro hv
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hv).2,by
        have := (Finset.mem_Icc.mp hj).1; omega⟩
    · intro hv
      obtain ⟨he,hj0⟩ := Nat.mem_divisorsAntidiagonal.mp hv
      have h₁ := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hv
      have h₂ := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hv
      have hjn := (Finset.mem_Icc.mp hj).2
      have h₃ : v.1 ≤ j := Nat.le_of_dvd (by omega) (he ▸ dvd_mul_right _ _)
      have h₄ : v.2 ≤ j := Nat.le_of_dvd (by omega) (he ▸ dvd_mul_left _ _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,he⟩
  unfold a
  congr 1
  simp only [map_sum, coeff_C_mul]
  change (∑ k ∈ I, ∑ m ∈ I, ((-1 : ℚ)^(m+1)/((k:ℚ)*m))*coeff n (U^(k*m))) = _
  calc
    _ = ∑ v ∈ P, f v := by simp [P,Finset.sum_product,f,g]
    _ = _ := hf
    _ = ∑ j ∈ I, ∑ v ∈ P.filter (fun v => g v = j), f v :=
      (Finset.sum_fiberwise_eq_sum_filter P I g f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [fiber j hj]
      calc
        _ = ∑ v ∈ j.divisorsAntidiagonal,
            (-1:ℚ)^(v.2+1) * ((coeff n (U^j))/(j:ℚ)) := by
          apply Finset.sum_congr rfl
          intro v hv
          have he : g v = j := (Nat.mem_divisorsAntidiagonal.mp hv).1
          simp only [f,he]
          ring
        _ = _ := by
          rw [← Finset.sum_mul, Nat.sum_divisorsAntidiagonal' (fun _ m => (-1:ℚ)^(m+1))]
          unfold b
          ring

#print axioms regroup
end KotesovecTransform
