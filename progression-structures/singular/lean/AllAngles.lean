import Mathlib.Tactic

/-! Finite calculations for smooth matrix products over arbitrary irrational
rotations. The estimates on spectral measures and the limiting argument are
separate from these declarations. -/

namespace AllAngles
open Finset

/-- Changing the angle gives errors growing at most linearly in the factor
index. The corresponding product error is quadratic. -/
theorem change_angle {R : Type*} [SeminormedRing R]
    (a b p q : ℕ → R) (hp : p 0 = q 0)
    (step : ∀ j, p (j+1) = a j * p j) (step' : ∀ j, q (j+1) = b j * q j)
    (ha : ∀ j, ‖a j‖ ≤ 1) (hq : ∀ j, ‖q j‖ ≤ 1)
    (E : ℝ) (he : 0 ≤ E) (err : ∀ j, ‖a j-b j‖ ≤ j*E) (n : ℕ) :
    ‖p n-q n‖ ≤ (n:ℝ)^2*E := by
  induction n with
  | zero => simp [hp]
  | succ n ih =>
    rw [step, step', show a n*p n-b n*q n = a n*(p n-q n)+(a n-b n)*q n by noncomm_ring]
    apply le_trans (norm_add_le _ _)
    have h1 := (norm_mul_le (a n) (p n-q n)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ha n)).trans ih)
    have h2 := (norm_mul_le (a n-b n) (q n)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hq n)).trans (err n))
    push_cast
    nlinarith [show 0 ≤ n*E by positivity]

theorem scale {n q M q' : ℝ} (hq : 0 < q) (hp : 0 < q') (hn : 0 ≤ n)
    (h : n ≤ q*M) : n^2/(q*q') ≤ M^2/(q'/q) := by
  rw [div_div_eq_mul_div]
  field_simp
  nlinarith [pow_le_pow_left₀ hn h 2]

/-- Variation on a rectangle in terms of derivative costs integrated
along both axes and the mixed term, in a finite-difference version. -/
theorem rectangle (G : ℕ → ℕ → ℝ) (i j : ℕ) :
    G i j = G 0 0 +
      ∑ a ∈ range i, (G (a+1) 0 - G a 0) +
      ∑ b ∈ range j, (G 0 (b+1) - G 0 b) +
      ∑ a ∈ range i, ∑ b ∈ range j,
        ((G (a+1) (b+1) - G a (b+1)) - (G (a+1) b - G a b)) := by
  have pair (a : ℕ) : ∑ b ∈ range j,
      ((G (a+1) (b+1) - G a (b+1)) - (G (a+1) b - G a b)) =
      (G (a+1) j-G a j)-(G (a+1) 0-G a 0) := by
    exact sum_range_sub (fun b => G (a+1) b-G a b) j
  simp_rw [pair]
  rw [sum_sub_distrib (f := fun a => G (a+1) j-G a j),
      sum_range_sub (fun a => G a j), sum_range_sub (fun a => G a 0),
      sum_range_sub (G 0)]
  ring

theorem cusp_cost {ι : Type*} (I : Finset ι) (mass visits : ι → ℝ)
    {c ρ D B : ℝ} (hp : 0 < c) (hr : 0 < ρ) (hd : 0 < D)
    (hm : ∀ i ∈ I, 0 ≤ mass i)
    (hv : ∀ i ∈ I, c*ρ^2*D ≤ visits i)
    (cost : ∑ i ∈ I, mass i * visits i ≤ B*ρ^4*D) :
    ∑ i ∈ I, mass i ≤ B*ρ^2/c := by
  have H : (∑ i ∈ I, mass i)*(c*ρ^2*D) ≤ B*ρ^4*D := by
    rw [sum_mul]
    exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hv i hi) (hm i hi)).trans cost
  apply le_of_mul_le_mul_right _ (show 0 < c*ρ^2*D by positivity)
  rw [show B*ρ^2/c * (c*ρ^2*D) = B*ρ^4*D by field_simp]
  exact H

/-- The cell weights can be summed before counting monotone pieces. -/
theorem active_sum {ι ι' : Type*} (I : Finset ι) (J : Finset ι')
    (w : ι → ℝ) (cost : ι → ι' → ℝ) (B ε : ℝ)
    (he : 0 ≤ ε) (hw : ∑ i ∈ I, w i ≤ B)
    (hc : ∀ i ∈ I, ∀ j ∈ J, cost i j ≤ ε * w i) :
    (∑ i ∈ I, ∑ j ∈ J, cost i j) ≤ (J.card:ℝ)*ε*B := by
  rw [sum_comm]
  apply le_trans (b := ∑ _j ∈ J, ε * B)
  · exact sum_le_sum fun j hj => by
      have ht := sum_le_sum (fun i hi => hc i hi j hj)
      rw [← mul_sum] at ht
      exact ht.trans (mul_le_mul_of_nonneg_left hw he)
  · simp only [sum_const, nsmul_eq_mul, mul_assoc, le_refl]

/-- Transfer of concentration by smoothing twice. -/
theorem transfer {good σF σquiet νquiet νlarger ε tail : ℝ}
    (hgood : 1-ε-tail ≤ good) (htransfer : good ≤ σF+2*ε)
    (hsplit : σF ≤ σquiet+tail)
    (hback : σquiet ≤ νquiet+2*ε)
    (hnoise : νquiet ≤ νlarger+tail) :
    1-5*ε-3*tail ≤ νlarger := by linarith

/-- Greedy packing of low-cost forward intervals. A later selected
interval begins only after the preceding one ends. -/
theorem greedy (f : ℕ → ℝ) (g : ℕ → ℝ) (h : ℕ) (hh : 0 < h)
    (e : ℝ) (he : 0 ≤ e) (hg : ∀ j, 0 ≤ g j) (hf : ∀ j, f j ≤ g j)
    (low : ∀ j, 0 < f j → ∑ k ∈ range h, g (j+k) ≤ e*h)
    (a n : ℕ) :
    ∑ k ∈ range n, f (a+k) ≤ e*(n+h : ℝ) := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp only [range_zero, sum_empty]
      positivity
    by_cases ha : 0 < f a
    · have left := low a ha
      by_cases hs : h ≤ n
      · have short := ih (n-h) (by omega) (a+h)
        have s := sum_le_sum (s := range h) (fun j _ => hf (a+j))
        have cast : ((n-h:ℕ):ℝ) = (n:ℝ)-h := Nat.cast_sub hs
        rw [cast] at short
        conv_lhs => rw [show n = h + (n-h) by omega, sum_range_add]
        simp_rw [← Nat.add_assoc]
        linarith
      · have sub : (∑ k ∈ range n, f (a+k)) ≤ ∑ k ∈ range h, g (a+k) :=
          (sum_le_sum fun j _ => hf (a+j)).trans
            (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => hg _))
        linarith [show 0 ≤ e*n by positivity]
    · obtain ⟨l,rfl⟩ : ∃ l, n = 1 + l := ⟨n-1, by omega⟩
      rw [sum_range_add]
      simp only [sum_range_one, Nat.add_zero, ← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
      linarith [ih l (by omega) (a+1)]

theorem choose_gap {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    let γ := (1-δ/2)/2
    let η := δ/32
    0 < γ ∧ γ < 1/2 ∧ (1-δ)*(1-γ)+6*η < 1/2 := by
  dsimp
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith [sq_nonneg δ]

theorem gap_budget {g q p n d C ε γ : ℝ} (hd : 0 ≤ 1-d) (hd' : d ≥ 0)
    (hp : p ≤ (1-d)*(n-g)+C)
    (hg : q ≤ ε*n) (hc : C+2 ≤ ε*n)
    (h : γ*n-2 ≤ g) :
    p+q ≤ (1-d)*(1-γ)*n+2*ε*n := by
  linarith [mul_le_mul_of_nonneg_left h hd]

/-- For a random finite label and finitely many coordinates, the
conditional-information estimates imply the entropy bound. The input
identities use finite partitions. -/
theorem coordinates {s : ℕ} (whole remaining D : ℝ)
    (conditional drop : Fin s → ℝ) (h : 0 < s) (hr : 0 ≤ remaining)
    (chain : whole = remaining + ∑ i, drop i)
    (est : ∀ i, drop i ≤ conditional i - remaining + D) :
    whole ≤ ∑ i, conditional i + (s:ℝ)*D := by
  have hz := Finset.sum_le_sum (s := Finset.univ) (fun i _ => est i)
  rw [sum_add_distrib, sum_sub_distrib] at hz
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
  have hs : (1:ℝ) ≤ s := by exact_mod_cast h
  nlinarith

/-- From an entropy bound on a conditional law via a small list of
bins, allowing a small exceptional mass. -/
theorem rare {mass badCost goodCost flag : ℝ}
    (hm : 0 ≤ mass)
    (hb : 0 ≤ goodCost) (hf : flag ≤ 1) :
    flag + (1-mass)*goodCost + mass*badCost ≤ 1 + goodCost + mass*badCost := by
  nlinarith

#print axioms coordinates
#print axioms rare
#print axioms change_angle
#print axioms scale
#print axioms rectangle
#print axioms cusp_cost
#print axioms active_sum
#print axioms transfer
#print axioms greedy
#print axioms choose_gap
#print axioms gap_budget
end AllAngles
