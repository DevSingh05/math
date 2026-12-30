import Mathlib.Tactic

/-! Finite steps of the common-delay argument. The conditional product
approximation and the spectral and ergodic estimates are inputs. -/
namespace MovingRows
open Finset

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

theorem origin (n d j a : ℕ) :
    a + (n+j)*d = (a+n*d) + j*d := by ring

theorem no_overlap {D n d e i j : ℕ} (hde : d < e)
    (he : e < 2*D) (hi : i < D) (hn : 2*D^2 ≤ n) :
    (n+i)*d < (n+j)*e := by
  have h1 : i*d < 2*D^2 := by
    rw [show 2*D^2 = D*(2*D) by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt hi (hde.trans he)
  have h2 := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hde)
  nlinarith

theorem loss {a z θ b t : ℝ}
    (hb : 0 ≤ b) (htheta : 0 < θ)
    (h : a ≤ b * Real.sqrt (z*t)) (hm : z*t ≤ θ^2) : a ≤ b*θ :=
  h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨htheta.le,hm⟩) hb)

theorem square_average (p : ι → ℝ) :
    (∑ i, p i)^2 ≤ (Fintype.card ι:ℝ) * ∑ i, (p i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) p

theorem discarded (mass cost : ι → ℝ) (h : ∀ i, 0 ≤ mass i)
    (le : ∀ i, mass i ≤ cost i) :
    (∑ i, mass i)^2 ≤ (Fintype.card ι:ℝ) * ∑ i, (cost i)^2 := by
  have e := sum_le_sum (s := univ) (fun i _ => le i)
  have hp := sum_nonneg (s := univ) (fun i _ => h i)
  exact (pow_le_pow_left₀ hp e 2).trans (square_average _)

theorem heavy {u v r b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : Real.sqrt b ≤ Real.sqrt u + Real.sqrt v)
    (hb : 0 ≤ b) (hs : u+v ≤ r) :
    b ≤ r + 2*Real.sqrt u*Real.sqrt v := by
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt hb,add_sq,Real.sq_sqrt hu,Real.sq_sqrt hv] at h2
  linarith

theorem atom_bound (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hs : ∀ i ∈ s, p i ≤ a)
    {m : ℕ} (hm : m ≤ s.card) :
    ∏ i, p i ≤ a^m := by
  classical
  calc
    _ ≤ ∏ i, if i ∈ s then a else (1:ℝ) := by
      refine prod_le_prod (fun i _ => hp i) (fun i _ => ?_)
      split_ifs with hi
      · exact hs i hi
      · exact h1 i
    _ = a^s.card := by simp
    _ ≤ _ := pow_le_pow_of_le_one ha ha1 hm

omit [Fintype Ω] in
theorem union_cost (s : Finset Ω) (p : Ω → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ w ∈ s, p w ≤ r)
    {M : ℕ} (hm : s.card ≤ M) :
    ∑ w ∈ s, p w ≤ M*r := by
  calc
    _ ≤ ∑ _w ∈ s, r := sum_le_sum h
    _ = s.card*r := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hr

theorem joint_variance (p : Ω → ℝ) (u : ι → Ω → ℝ)
    (diag : ∀ i, ∑ w, p w * u i w * u i w ≤ 1)
    (cross : ∀ i j, i ≠ j → ∑ w, p w * u i w * u j w = 0) :
    (∑ w, p w * (∑ i, u i w)^2) ≤ (Fintype.card ι:ℝ) := by
  classical
  calc
    _ = ∑ i, ∑ j, ∑ w, p w * u i w * u j w := by
      simp only [sq,← mul_assoc, mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro w _
      ring
    _ ≤ ∑ _i : ι, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [sum_eq_single i]
      · exact diag i
      · exact fun j _ h => cross i j h.symm
      · simp
    _ = _ := by simp

theorem count_loss (s : Finset Ω) (p m : Ω → ℝ)
    (hp : ∀ w, 0 ≤ p w) {z v : ℝ}
    (small : ∀ w ∈ s, m w ≤ -z) (hz : 0 ≤ z)
    (var : ∑ w, p w*(m w)^2 ≤ v) :
    (∑ w ∈ s, p w) * z^2 ≤ v := by
  rw [sum_mul]
  refine (sum_le_sum (s:=s) (g:=fun w => p w*(m w)^2) ?_).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun w _ _ => mul_nonneg (hp w) (sq_nonneg _))).trans var)
  intro w hw
  apply mul_le_mul_of_nonneg_left _ (hp w)
  nlinarith [small w hw]

theorem good_rows {g e r n θ : ℝ} (hr : r ≤ g+e+θ*n)
    (he : e ≤ θ*n) : r-2*θ*n ≤ g := by linarith

theorem count_successes [DecidableEq ι] (x : ι → ℝ)
    (good : Finset ι) (θ δ : ℝ)
    (hx : ∀ i, x i ≤ 1)
    (lower : 2*δ*Fintype.card ι ≤ ∑ i, x i)
    (bad : ∑ i ∈ goodᶜ, x i ≤ θ*Fintype.card ι)
    (hθ : 0 ≤ θ) :
    (2*δ-2*θ)*Fintype.card ι ≤
      ((good.filter fun i => θ ≤ x i).card : ℝ) := by
  classical
  have g : ∑ i ∈ good, x i ≤
      ((good.filter fun i => θ ≤ x i).card : ℝ) + θ * Fintype.card ι := by
    have a : ∑ i ∈ good, x i ≤ ∑ i ∈ good, ((if θ ≤ x i then (1:ℝ) else 0)+θ) := by
      apply sum_le_sum
      intro i _
      split_ifs with hi <;> linarith [hx i]
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul,mul_one] at a
    have c : (good.card:ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ good
    linarith [mul_le_mul_of_nonneg_left c hθ]
  rw [← sum_add_sum_compl good] at lower
  linarith

theorem overlap_exponent {δ γ ε : ℝ} (hd : δ ≤ 1/2) (hg : 0 < γ)
    (he : 5*γ < ε) :
    2*δ-ε < (2*δ-3*γ)*(1-γ) := by
  nlinarith

theorem product_exponent {ξ γ : ℝ} (hx : 0 < ξ)
    (hg : 0 < γ) (he : 20*γ < ξ) :
    1-ξ/2 < (1-ξ/4-3*γ)*(1-γ) := by
  nlinarith

theorem trimmed_mass {p q : ℝ} (h : 2*q < p) :
    p ≤ 2*(p-q) := by linarith

theorem trim_total (p q : Ω → ℝ) :
    ∑ j, (if 2*q j < p j then p j else 0) ≤
      2 * ∑ j, max (p j-q j) 0 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  split_ifs with hi
  · exact (trimmed_mass hi).trans (by gcongr; exact le_max_left _ _)
  · positivity

theorem once {d e h k D : ℕ} (hd : d.Prime) (he : e.Prime)
    (hle : D ≤ d) (hk : k < D) (hkp : 0 < k)
    (equality : h*d = k*e) : d = e ∧ h = k := by
  have hdv : d ∣ k*e := equality ▸ (dvd_mul_left d h)
  have hnd : ¬ d ∣ k := fun hh => hk.not_ge (hle.trans (Nat.le_of_dvd hkp hh))
  have e1 := (Nat.prime_dvd_prime_iff_eq hd he).mp ((hd.dvd_mul.mp hdv).resolve_left hnd)
  exact ⟨e1, mul_right_cancel₀ he.ne_zero (by rwa [e1] at equality)⟩

#print axioms once
#print axioms count_successes
#print axioms overlap_exponent
#print axioms product_exponent
#print axioms trimmed_mass
#print axioms trim_total

#print axioms origin
#print axioms no_overlap
#print axioms loss
#print axioms square_average
#print axioms discarded
#print axioms heavy
#print axioms atom_bound
#print axioms union_cost
#print axioms joint_variance
#print axioms count_loss
#print axioms good_rows
end MovingRows
