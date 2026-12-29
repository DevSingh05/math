import Mathlib.Tactic

/-! Finite estimates in "How often can a long sign block have a near copy?".
The inverse theorem for convolution and the measure theory are not formalized. -/

namespace Returns

theorem parent {q v w r : ℝ} (hr : 0 < r) (hq : |q| < r/2)
    (hv : |v| < r/2) (hw : |w| ≤ 1/2) : |v + q*w| < r := by
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left hw (abs_nonneg q)]

theorem descendant {q U r w : ℝ} (hu : 0 < U)
    (hq : 0 < q) (hs : q < r*U) (hw : |w| ≤ 1/U^2) : |q*w| < r/U := by
  rw [abs_mul, abs_of_pos hq]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw hq.le)
  field_simp
  linarith

variable {ι : Type*}

theorem transition (s : Finset ι) (mass marked : ι → ℝ) {p a : ℝ}
    (ha : 0 ≤ a)
    (h : p * ∑ i ∈ s, mass i ≤ ∑ i ∈ s, mass i * marked i) :
    ∑ i ∈ s, mass i * (1 - a * marked i) ≤
      (1 - a * p) * ∑ i ∈ s, mass i := by
  simp_rw [mul_sub, mul_one, mul_left_comm (mass _) a]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left h ha]

theorem firstHit (s t : Finset ι) (h : t.card < s.card) :
    ∃ i ∈ s, i ∉ t := by
  by_contra! fail
  exact (not_lt.mpr <| Finset.card_le_card
    (show s ⊆ t from fun i hi ↦ fail i hi)) h

/-- A path can meet a required increment at every level even when
    the choice of the next node depends on the entire prefix. -/
theorem treePath (occupied : ℕ → ι → Prop) (score : ℕ → ι → ℝ)
    (gain : ℕ → ℝ) (n : ℕ)
    (start : ∃ i, occupied 0 i ∧ 0 ≤ score 0 i)
    (step : ∀ k < n, ∀ i, occupied k i →
      ∃ j, occupied (k+1) j ∧ score k i + gain k ≤ score (k+1) j) :
    ∃ i, occupied n i ∧ ∑ k ∈ Finset.range n, gain k ≤ score n i := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    obtain ⟨i, hi, hvi⟩ := ih fun k hk ↦ step k (by omega)
    obtain ⟨j, hj, hvj⟩ := step n n.lt_succ_self i hi
    refine ⟨j, hj, ?_⟩
    rw [Finset.sum_range_succ]
    exact (add_le_add_left hvi _).trans hvj

theorem path {p D l : ℝ} (hl : 1 ≤ l) (hd : 1 ≤ D) (hp : 0 < p)
    (s : Finset ι) (marks : ι → ℝ) (count : ℝ)
    (many : l/3 ≤ s.card) (each : ∀ i ∈ s, p*D/16 ≤ marks i)
    (twice : ∑ i ∈ s, marks i ≤ 2 * count)
    (rare : count ≤ p*(D*l + 1)/1000) : False := by
  have hall := Finset.sum_le_sum each
  rw [Finset.sum_const, nsmul_eq_mul] at hall
  have hh : 1 ≤ D*l := one_le_mul_of_one_le_of_one_le hd hl
  nlinarith [mul_le_mul_of_nonneg_left hh hp.le,
    mul_le_mul_of_nonneg_right many (show 0 ≤ p*D/16 by positivity)]

theorem aliasBound (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, (a i + b i)^2 ≤ 2*((∑ i ∈ s, (a i)^2) + ∑ i ∈ s, (b i)^2) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (a i - b i)]

theorem shiftedBound (s : Finset ι) (a b : ι → ℝ)
    (equal : ∑ i ∈ s, (a i)^2 = ∑ i ∈ s, (b i)^2) :
    ∑ i ∈ s, a i * b i ≤ ∑ i ∈ s, (a i)^2 := by
  have h : ∑ i ∈ s, 2 * (a i * b i) ≤ ∑ i ∈ s, ((a i)^2 + (b i)^2) :=
    Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (a i - b i)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  linarith

/-- Absolute values of the entries of a projection and of the sum
    of rank-one operators, in a common orthonormal basis. -/
theorem projectionHS (s : Finset ι) (p b : ι → ℝ) {mass r : ℝ}
    (mass0 : 0 ≤ mass)
    (traceBound : mass ≤ ∑ i ∈ s, p i * b i)
    (rankBound : ∑ i ∈ s, (p i)^2 ≤ r) :
    mass^2 ≤ r * ∑ i ∈ s, (b i)^2 := by
  apply (pow_le_pow_left₀ mass0 traceBound 2).trans
  apply (Finset.sum_mul_sq_le_sq_mul_sq s p b).trans
  exact mul_le_mul_of_nonneg_right rankBound (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Fourth moments to a bound on the sum of squared inner products. -/
theorem differenceFourth (s : Finset ι) (a : ι → ℝ) {n c : ℝ}
    (count : (s.card : ℝ) = n^2)
    (moment : ∑ i ∈ s, (a i)^4 ≤ n*c) :
    (∑ i ∈ s, (a i)^2)^2 ≤ n^3*c := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1:ℝ))
    (fun i ↦ (a i)^2)
  simp only [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
    count, ← pow_mul] at h
  have hb := mul_le_mul_of_nonneg_left moment (sq_nonneg n)
  norm_num at h
  exact h.trans (hb.trans_eq (by ring))

theorem projectionCount {n r a b c : ℝ}
    (hn : 0 < n) (ha : 0 ≤ a)
    (first : a*n^2 ≤ r*b) (second : b^2 ≤ n^3*c) :
    a^2*n ≤ r^2*c := by
  have hsq := pow_le_pow_left₀ (by positivity) first 2
  have hmul := mul_le_mul_of_nonneg_left second (sq_nonneg r)
  apply le_of_mul_le_mul_left _ (show 0 < n^3 by positivity)
  nlinarith

theorem growth (κ : ℝ) (h : 0 < κ) :
    2*(κ/2) + (2 + κ/2)*(1/2 - κ) < 1 - κ/2 := by
  nlinarith [sq_nonneg κ]

theorem packing (r e : ℝ) (he : 0 < e) (hr : 0 < r)
    (h : 4*r^2*e^2 ≤ r + 2*r*(r-1)*e^2) : r ≤ 1/(2*e^2) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*e^2)).mpr
  apply le_of_mul_le_mul_left _ hr
  nlinarith [mul_nonneg hr.le (sq_nonneg e)]

#print axioms parent
#print axioms descendant
#print axioms transition
#print axioms firstHit
#print axioms treePath
#print axioms path
#print axioms aliasBound
#print axioms shiftedBound
#print axioms projectionHS
#print axioms differenceFourth
#print axioms projectionCount
#print axioms growth
#print axioms packing

end Returns
