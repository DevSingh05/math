import Mathlib.Tactic

/-! Separation of the delayed powers, the linear correction, and
the finite selection used with the vertical coordinate. -/
namespace TwoCoordinates

theorem disjoint_band {s u w L t : ℝ} (hs : 0 < s) (hl : 1 < L)
    (hu : -L*s < u) (hw : w < -s) (ht : L ≤ t) : w*t < u := by
  nlinarith [mul_le_mul_of_nonpos_left ht (show w ≤ 0 by linarith)]

theorem shift_block {K : Type*} [Field K] (A B F C x t z : K) :
    A*z+F*x - C*t*(B*x) = A*(z-C*x)+(F+A*C)*x-t*(C*B)*x := by
  ring

theorem first_source {i a b j : ℤ} {p : ℕ}
    (lo : (p:ℤ) ∣ b) (hi : ¬ (p:ℤ) ∣ i*a) :
    ¬ (p:ℤ) ∣ i*a+j*b := by
  intro h
  have key := dvd_sub h (dvd_mul_of_dvd_right lo j)
  exact hi (by simpa using key)

/-- If two source exponents collided modulo the final power, a
specified difference would vanish modulo it. -/
theorem mod_collision {e u w z v b : ℤ} (h : e ∣ u*b+z-(w*b+v))
    (hz : e ∣ z) (hv : e ∣ v) : e ∣ (u-w)*b := by
  have he : (u-w)*b = u*b+z-(w*b+v)-(z-v) := by ring
  rw [he]
  exact dvd_sub h (dvd_sub hz hv)

theorem no_source_return {l p u : ℤ} {H k : ℕ}
    (cop : IsCoprime l p)
    (bound : ∀ i : ℕ, 0 < i → i ≤ H → ¬ p^k ∣ u*(l^i-1))
    {a b : ℕ} (hab : a < b) (short : b-a ≤ H) :
    ¬p^k ∣ u*l^b-u*l^a := by
  intro h
  have eq : u*l^b-u*l^a = l^a*(u*(l^(b-a)-1)) := by
    rw [show l^b = l^a*l^(b-a) by rw [← pow_add, Nat.add_sub_of_le hab.le]]
    ring
  rw [eq] at h
  apply bound _ (Nat.sub_pos_of_lt hab) short
  have hc : IsCoprime (p^k) (l^a) := cop.symm.pow_left.pow_right
  exact hc.dvd_of_dvd_mul_left h

/-- A finite number of irreducible components cannot carry
arbitrarily many pairwise different phases. -/
theorem too_many_phases {ι α : Type*} [Fintype ι] {s : ℕ}
    (tag : Fin (s+1) → ι) (phase : Fin (s+1) → α)
    (h : ∀ i j, tag i = tag j → phase i = phase j)
    (inj : Function.Injective phase) (hc : Fintype.card ι ≤ s) : False := by
  have ht : Function.Injective tag := fun i j e => inj (h i j e)
  have b := Fintype.card_le_of_injective tag ht
  rw [Fintype.card_fin] at b
  omega

/-- The choice of an intermediate valuation rate uses both sides
of a strict weighted average. -/
theorem straddle {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (v : ℝ)
    (avg : ∑ i ∈ s, w i * (a i - v) = 0)
    (ne : ∃ i ∈ s, a i ≠ v) :
    (∃ i ∈ s, a i < v) ∧ (∃ i ∈ s, v < a i) := by
  obtain ⟨i,hi,ht⟩ := ne
  constructor
  · by_contra! h
    have p := Finset.sum_pos' (s := s) (f := fun j => w j * (a j - v))
      (fun j hj => mul_nonneg (hw j hj).le (sub_nonneg.mpr (h j hj)))
      ⟨i,hi,mul_pos (hw i hi) (sub_pos.mpr ((h i hi).lt_of_ne ht.symm))⟩
    exact p.ne' avg
  · by_contra! h
    have p := Finset.sum_pos' (s := s) (f := fun j => -(w j * (a j - v)))
      (fun j hj => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw j hj).le
        (sub_nonpos.mpr (h j hj))))
      ⟨i,hi,neg_pos.mpr (mul_neg_of_pos_of_neg (hw i hi)
        (sub_neg.mpr ((h i hi).lt_of_ne ht)))⟩
    rw [Finset.sum_neg_distrib,avg,neg_zero] at p
    exact (lt_irrefl _) p

#print axioms disjoint_band
#print axioms shift_block
#print axioms first_source
#print axioms mod_collision
#print axioms no_source_return
#print axioms too_many_phases
#print axioms straddle
end TwoCoordinates
