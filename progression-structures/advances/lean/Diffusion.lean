import Mathlib.Tactic

/-! Selected finite parts of the local convolution and lattice estimates.
The inverse theorem and analytic arguments remain separate. -/

open Finset
namespace LocalDiffusion
variable {ι : Type*}

/-- The fraction left after excluding a large number of failed transitions. -/
theorem block_markov (s : Finset ι) (p fail : ι → ℝ) (bad : Finset ι)
    {t : ℝ} (ht : 0 < t) (hbs : bad ⊆ s)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hf : ∀ i ∈ s, 0 ≤ fail i)
    (he : ∑ i ∈ s, p i * fail i ≤ t / 2 * ∑ i ∈ s, p i)
    (hb : ∀ i ∈ bad, t ≤ fail i) :
    2 * ∑ i ∈ bad, p i ≤ ∑ i ∈ s, p i := by
  have h : t * ∑ i ∈ bad, p i ≤ ∑ i ∈ s, p i * fail i := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ bad, p i * fail i := sum_le_sum fun i hi => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hb i hi) (hp i (hbs hi))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hbs fun i hi _ =>
        mul_nonneg (hp i hi) (hf i hi)
  apply le_of_mul_le_mul_left _ ht
  linarith

/-- The bound for one unbranched parent in the original tree. -/
theorem four_children (s : Finset ι) (p : ι → ℝ) {c a : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hn : s.card ≤ 4)
    (h : ∀ i ∈ s, p i ≤ a * c) :
    ∑ i ∈ s, p i ≤ (4 * a) * c := by
  have h' := sum_le_sum h
  rw [sum_const, nsmul_eq_mul] at h'
  have hcard : (s.card : ℝ) ≤ 4 := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_right hcard (mul_nonneg ha hc)]

/-- For any prescribed set of restrictions on successive generations,
a mass loss at each restricted generation accumulates multiplicatively. -/
theorem tree_mass (weight : ℕ → ℝ) (cut : ℕ → Bool) (n : ℕ)
    {r : ℝ} (hr : 0 ≤ r) (h0 : weight 0 ≤ 1)
    (hstep : ∀ j < n, weight (j+1) ≤
      weight j * (if cut j then r else 1)) :
    weight n ≤ r ^ ((range n).filter (fun j => cut j)).card := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have h := ih (fun j hj => hstep j (by omega))
    apply (hstep n n.lt_succ_self).trans
    cases hcut : cut n with
    | false => simpa [range_add_one, filter_insert, hcut] using h
    | true =>
      have hn : n ∉ (range n).filter (fun j => cut j) := by simp
      simp only [range_add_one, filter_insert, hcut, if_true, card_insert_of_notMem hn, pow_succ]
      exact mul_le_mul_of_nonneg_right h hr

/-- Base-two exponents in the inverse-theorem contradiction. The number
of choices of exceptional sets costs one bit per block. -/
theorem tree_exponent {θ δ a D l : ℝ}
    (ht : 0 < θ) (hδ : δ < a*θ/4) (hD : 0 < D)
    (hsize : 8 + 8*θ ≤ a*D*θ) (hl : 0 < l) :
    l + (2-a*D)*(θ*l) < -δ*(D*l) := by
  have h := mul_lt_mul_of_pos_right hδ hD
  have h' := mul_lt_mul_of_pos_right
    (show 1 + (2-a*D)*θ < -δ*D by linarith) hl
  linarith

/-- The norm after folding an ordinary convolution onto the cyclic grid. -/
theorem folding (s : Finset ι) (x y : ι → ℝ) :
    ∑ i ∈ s, (x i + y i)^2 ≤
    2 * (∑ i ∈ s, (x i)^2 + ∑ i ∈ s, (y i)^2) := by
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i-y i)]

/-- Either a power has already reached the target or every step
reduces its energy by the stated factor. -/
theorem iterate_energy (E : ℕ → ℝ) {a r : ℝ} (n : ℕ)
    (hr : 0 ≤ r) (h0 : E 0 ≤ 1)
    (hm : ∀ j < n, E (j+1) ≤ E j)
    (drop : ∀ j < n, a < E j → E (j+1) ≤ r * E j) :
    E n ≤ a ∨ E n ≤ r^n := by
  induction n with
  | zero => exact Or.inr (by simpa using h0)
  | succ n ih =>
    by_cases h : E n ≤ a
    · exact Or.inl ((hm n n.lt_succ_self).trans h)
    · have h' := (ih (fun j hj => hm j (by omega))
        (fun j hj => drop j (by omega))).resolve_left h
      right
      rw [pow_succ']
      exact (drop n n.lt_succ_self (lt_of_not_ge h)).trans
        (mul_le_mul_of_nonneg_left h' hr)

/-- Disjointness of bumps about two different primitive rational directions. -/
theorem distinct_slopes {x y u v t Q β : ℝ}
    (hQ : 0 < Q) (hx : 0 < x) (hu : 0 < u) (hβ : β < 1/2)
    (hxQ : x ≤ Q) (huQ : u ≤ Q)
    (hp : |y+x*t| ≤ β/Q) (hr : |v+u*t| ≤ β/Q) :
    |x*v-u*y| < 1 := by
  have h₁ : x * |v+u*t| ≤ β := calc
    _ ≤ Q * |v+u*t| := mul_le_mul_of_nonneg_right hxQ (abs_nonneg _)
    _ ≤ β := by linarith [(le_div_iff₀ hQ).mp hr]
  have h₂ : u * |y+x*t| ≤ β := calc
    _ ≤ Q * |y+x*t| := mul_le_mul_of_nonneg_right huQ (abs_nonneg _)
    _ ≤ β := by linarith [(le_div_iff₀ hQ).mp hp]
  rw [show x*v-u*y=x*(v+u*t)-u*(y+x*t) by ring]
  apply lt_of_le_of_lt (abs_sub _ _)
  rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos hu]
  linarith

theorem frequency_budget (m : ℝ) (hm : 0 < m) :
    m/1000 - (m/4)/25 < -m/125 := by linarith

theorem derivative_budget {q r n : ℝ}
    (hq : 0 < q) (hr : 19/20*q ≤ r)
    (hmin : q/2 ≤ n) (hmax : n ≤ 21/10*q) :
    (n-3*r)/6 ≤ -q/12 ∧ -n/6 ≤ -q/12 := by constructor <;> linarith

/-- A short lattice vector forces every possible local sum into one cusp. -/
theorem short_vector {q a b u τ r : ℝ} (ha : |a| < τ) (hq : |q| < τ)
    (hu : |u| ≤ r) (hb : b = a+q*u) :
    |b| < (1+r)*τ := by
  rw [hb]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul]
  linarith [mul_le_mul hq.le hu (abs_nonneg _) ((abs_nonneg _).trans ha.le)]

theorem rescale {q R t a p u : ℝ} (hR : 0 < R)
    (ht : t = a + u/R^2) :
    R*(q*t-p) = R*(q*a-p)+(q/R)*u := by
  rw [ht]
  field_simp
  ring

theorem contradiction {a β m K e : ℝ}
    (hb : 0 < β) (hK : K*β < a/2) (he : e ≤ a*β/2)
    (low : a*β-e ≤ m) (up : m ≤ K*β^2) : False := by
  linarith [mul_lt_mul_of_pos_right hK hb]

#print axioms block_markov
#print axioms four_children
#print axioms tree_mass
#print axioms tree_exponent
#print axioms folding
#print axioms iterate_energy
#print axioms distinct_slopes
#print axioms frequency_budget
#print axioms derivative_budget
#print axioms short_vector
#print axioms rescale
#print axioms contradiction
end LocalDiffusion
