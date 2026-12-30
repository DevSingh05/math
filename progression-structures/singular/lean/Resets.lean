import Mathlib.Tactic

/-! Finite steps in the return obstruction.
Real variables U,V denote inverse square roots of cell lengths.
The arithmetic estimates do not formalize the spectral or
entropy calculations giving the bounds used as hypotheses. -/
open Finset
namespace Resets

theorem separate {a b d e : ℤ} (hd : 0 < d) (he : 0 < e)
    (h : a*e ≠ b*d) :
    (1:ℝ) ≤ |(a:ℝ)/d-b/e| *(d:ℝ)*e := by
  have z : (1:ℝ) ≤ |(a:ℝ)*e-b*d| := by
    have hp : (0:ℤ) < |a*e-b*d| := abs_pos.mpr (sub_ne_zero.mpr h)
    exact_mod_cast (show (1:ℤ) ≤ |a*e-b*d| from by omega)
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have hep : (0:ℝ) < e := by exact_mod_cast he
  calc
    (1:ℝ) ≤ |(a:ℝ)*e-b*d| := z
    _ = |((a:ℝ)/d-b/e)*d*e| := by
      congr 1
      field_simp
    _ = _ := by rw [abs_mul, abs_mul, abs_of_pos hdp, abs_of_pos hep]

theorem disjoint_bands {u v r : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hv : 2*u ≤ v) : 3*r*u/4 < r*v/2 := by
  nlinarith

theorem overlap {a b u v r : ℝ} (hu : 0 < u) (hr : 0 < r)
    (hv : u ≤ v) (sep : 1 ≤ |a-b| * (r*u) * (r*v))
    (same : |a-b| * u^2 ≤ 1) :
    1 + r^2*(v/u)^2 ≤ 2*r^2*(v/u)^2 := by
  have hvpos : 0 < v := hu.trans_le hv
  have h : u ≤ r^2*v := by
    have hl := mul_le_mul_of_nonneg_right sep hu.le
    have hs := mul_le_mul_of_nonneg_right same (show 0 ≤ r^2*v by positivity)
    linarith only [hl,hs]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hu.le,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ r^2 * v by positivity)]

theorem pair_cost {m r : ℝ} (budget : m*r^2 ≤ 2) (hm : 0 ≤ m) :
    2*m*r^2 + 4*m^2*r^4 ≤ 20 := by
  have h0 : 0 ≤ m*r^2 := by positivity
  have h := mul_self_le_mul_self h0 budget
  nlinarith only [h,budget]

theorem cover_cost {a p s : ℝ} (ha : 0 ≤ a) (hap : a ≤ p)
    (h : p^2 ≤ 20*s) : a^2/20 ≤ s := by
  nlinarith [mul_self_le_mul_self ha hap]

theorem cusp_sum {c r m : ℝ} (budget : m*r^2 ≤ 2) :
    m*c^2*r^4 ≤ 2*c^2*r^2 := by
  nlinarith only [mul_le_mul_of_nonneg_right budget
    (show 0 ≤ c^2*r^2 by positivity)]

theorem mark_gap {a p q c : ℝ} (hc : 0 ≤ c) (ha : a ≤ 1/2)
    (hp : c*(1-a) ≤ p) (hq : q ≤ c/4) : c/4 ≤ p-q := by
  nlinarith

theorem occupied_budget {m v h b d k : ℝ}
    (hm : 0 ≤ m) (hd' : d ≤ 1/2)
    (hb : 0 ≤ b) (hk : 0 ≤ k)
    (lo : m/2-b ≤ h)
    (hi : h ≤ (1-d)*(m-v)+k) :
    v-m/2+d*m/2 ≤ 2*(k+b) := by
  apply le_of_mul_le_mul_left _ (show 0 < 1-d by linarith)
  nlinarith only [lo,hi,mul_nonneg (sq_nonneg d) hm,
    mul_nonneg (show 0 ≤ 1-2*d by linarith) (add_nonneg hk hb)]

theorem density {p d a : ℝ} (hd' : d < 1)
    (ha : a ≤ d/4) (hi : 1/2 ≤ (1-p)*(1-d)+a) :
    p ≤ 1/2 - d/4 := by
  apply le_of_mul_le_mul_left _ (show 0 < 1-d by linarith)
  nlinarith [sq_nonneg d]

theorem threshold {b t : ℝ} (hb : 0 < b) (hb' : b < 1) (ht : 1 < t)
    (bound : t ≤ (1+b)/(1-b)) :
    1/2 ≤ b*t/((1+b)*(t-1)) := by
  have bd := (le_div_iff₀ (by linarith : 0 < 1-b)).mp bound
  have ht1 : 0 < t-1 := by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

theorem gain {b t a c e : ℝ} (hb : 0 < b) (ht : 1 < t)
    (ha : 0 ≤ a) (hc : a ≤ c) (he : 0 ≤ e)
    (bound : c ≤ t*a+e) :
    min 1 (b/(t-1)) * (c-a) - e ≤ min (b*a) (c-a) := by
  let w := min 1 (b/(t-1))
  have h1 : w ≤ 1 := min_le_left _ _
  have h0 : 0 ≤ w := le_min (by norm_num) (by
    have hx : 0 < t-1 := by linarith
    positivity)
  have h2 : w*(t-1) ≤ b :=
    (le_div_iff₀ (by linarith : 0 < t-1)).mp (min_le_right _ _)
  change w * (c-a) - e ≤ _
  apply le_min
  · nlinarith [mul_le_mul_of_nonneg_right h2 ha,
      mul_le_mul_of_nonneg_left bound h0, mul_le_mul_of_nonneg_right h1 he]
  · nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ c-a by linarith)]

theorem power_weight {b t : ℝ} (hb : 0 < b) (ht : 1 < t) :
    (min 1 (b/(t-1)) + b)/(1+b) =
      min 1 (b*t/((1+b)*(t-1))) := by
  have ht' : 0 < t-1 := by linarith
  have h : 0 < (1+b)*(t-1) := by positivity
  by_cases h1 : 1 ≤ b/(t-1)
  · have q := (le_div_iff₀ ht').mp h1
    rw [min_eq_left h1,min_eq_left ((le_div_iff₀ h).mpr (by linarith))]
    exact div_self (by linarith)
  · have q := (div_le_iff₀ ht').mp (le_of_not_ge h1)
    rw [min_eq_right (le_of_not_ge h1),
        min_eq_right ((div_le_iff₀ h).mpr (by linarith))]
    field_simp
    ring

theorem return_telescope (r : ℕ → ℝ) (h0 : r 0 = 0)
    {a : ℝ} (h : ∀ j, r (j+1) ≤ r j + a) (n : ℕ) :
    r n ≤ n*a := by
  induction n with
  | zero => simp [h0]
  | succ j ih => rw [Nat.cast_succ]; linarith [h j]

theorem sign_mass {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (a-b)^2 ≤ 2*|a-b| := by
  have hn := abs_nonneg (a-b)
  nlinarith [sq_abs (a-b),abs_sub a b]

theorem entropy_sum (H : ℕ → ℝ) (h k s : ℕ)
    (p : ℝ) (step : ∀ j, H (j+h)-H j ≤ p) :
    H (s+k*h)-H s ≤ k*p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ]
    linarith [step (s+k*h)]

theorem blocks_cost {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (c : ι → ℝ) (b : ι → ℝ) (L D : ℝ)
    (good : ∀ i ∈ s, p i ≤ L*c i+D*b i) :
    ∑ i ∈ s, p i ≤ L*∑ i ∈ s, c i + D*∑ i ∈ s, b i := by
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum good

theorem clipped {A I D L N : ℝ}
    (low : N*L ≤ A) (loss : A-I ≤ D) (small : 2*D ≤ N*L) :
    N*(L/2) ≤ I := by linarith

theorem internal {ι : Type*} (s : Finset ι) (score : ι → ℝ) {E N : ℝ}
    (hn : 0 < N) (he : 0 < E) (hs : (s.card : ℝ) ≤ N)
    (cost : N*E ≤ ∑ i ∈ s, (score i)^2) :
    ∃ i ∈ s, E/4 < (score i)^2 := by
  by_contra! fail
  have h := sum_le_sum fail
  rw [sum_const, nsmul_eq_mul] at h
  nlinarith

/-- Squared contraction in the four-quarter construction, with
t = cos² of the half angle. -/
theorem quarter_factor {t : ℝ} (ht : 0 ≤ t) : 4*t^2*(1-t) ≤ 16/27 := by
  nlinarith only [mul_nonneg (sq_nonneg (3*t-2))
    (show 0 ≤ 3*t+1 by linarith)]

theorem opposite_halves (a b c d : ℤ) (hc : c = -a) (hd : d = -b) :
    a+b+c+d = 0 := by omega

theorem many_returns {q h n r : ℕ}
    (h0 : r ≤ (n/(4*h*q)+1)*(2*q)) :
    2*h*r ≤ n + 4*h*q := by
  have bound := Nat.div_mul_le_self n (4*h*q)
  nlinarith only [bound, Nat.mul_le_mul_left (2*h) h0]

/-- If the operating intervals cover half of the depths,
the remaining loss has to fit in the logarithmic error. -/
theorem critical {a m v d C e b : ℝ}
    (hc : 0 < C)
    (hd : d = a/C^2) (cost : v-m/2 + d*m/2 ≤ e)
    (covered : m/2-v ≤ b) :
    a*m ≤ (2*e+2*b)*C^2 := by
  have h : d*m ≤ 2*e+2*b := by linarith
  rw [hd, div_mul_eq_mul_div] at h
  exact (div_le_iff₀ (by positivity)).mp h

theorem overlap_count {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (q : ι → ι → ℝ) (r : ℝ)
    (one : ∀ i ∈ s, p i ≤ 2*r^2)
    (two : ∀ i ∈ s, ∀ j ∈ s, q i j ≤ 4*r^4)
    (budget : (s.card : ℝ)*r^2 ≤ 2) :
    (∑ i ∈ s, p i) + ∑ i ∈ s, ∑ j ∈ s, q i j ≤ 20 := by
  apply le_trans (add_le_add (sum_le_sum one)
    (sum_le_sum (fun i hi => sum_le_sum (two i hi))))
  simp only [sum_const, nsmul_eq_mul]
  nlinarith only [pair_cost budget (by positivity)]

#print axioms critical
#print axioms overlap_count
#print axioms quarter_factor
#print axioms opposite_halves
#print axioms many_returns
#print axioms separate
#print axioms disjoint_bands
#print axioms overlap
#print axioms pair_cost
#print axioms cover_cost
#print axioms cusp_sum
#print axioms mark_gap
#print axioms occupied_budget
#print axioms density
#print axioms threshold
#print axioms gain
#print axioms power_weight
#print axioms return_telescope
#print axioms sign_mass
#print axioms entropy_sum
#print axioms blocks_cost
#print axioms clipped
#print axioms internal
end Resets
