import Mathlib.Tactic

/-! Selected algebraic and rank inequalities from the resonance argument. -/
namespace DyadicLevel

theorem difference {a b c d u v : ℚ} (hu : c + d*u ≠ 0) (hv : c + d*v ≠ 0) :
    (a+b*u)/(c+d*u) - (a+b*v)/(c+d*v) =
      (b*c-a*d)*(u-v)/((c+d*u)*(c+d*v)) := by
  rw [div_sub_div _ _ hu hv]
  congr 1
  ring

theorem persistence (g a : ℕ → ℕ) (n s : ℕ) (hs : 0 < s)
    (init : a n = s) (step : ∀ j ≥ n, a j = s → a (j+1) = s)
    (div : ∀ j ≥ n, g j ∣ a j) (growth : ∃ j ≥ n, s < g j) :
    False := by
  have atLevel (k : ℕ) : a (n+k) = s := by
    induction k with
    | zero => exact init
    | succ k ih => exact step (n+k) (by omega) ih
  obtain ⟨j, hj, hgt⟩ := growth
  have eq : a j = s := by simpa [Nat.add_sub_of_le hj] using atLevel (j-n)
  exact (Nat.not_le_of_gt hgt) (Nat.le_of_dvd hs (eq ▸ div j hj))

open Finset

theorem separate {l r : ℕ} (hr : ¬ l ∣ r) (k : ℕ) :
    ¬ l ∣ r * (∑ i ∈ range (k+1), l^i) := by
  intro h
  rw [sum_range_succ',pow_zero,mul_add,mul_one] at h
  have hp : l ∣ r * (∑ i ∈ range k, l^(i+1)) := by
    apply dvd_mul_of_dvd_right
    exact dvd_sum fun i _ => dvd_pow_self _ (by omega)
  exact hr ((Nat.dvd_add_right hp).mp h)

theorem choose_end {L d e : ℕ} (hl : 2 ≤ L)
    (h : d+e+L ≤ 3*(L-1)) : d < L-1 ∨ e < L-1 := by omega

theorem resonance {L d p : ℕ} (hp : 0 < p) (hd : p < d) (he : d < L-1)
    (h : (L:ℤ)-1 ∣ (d:ℤ)-2*p) : d = 2*p := by
  by_contra hn
  have ht : 0 < |(d:ℤ)-2*p| := abs_pos.mpr (by omega)
  have hdiv : (L:ℤ)-1 ∣ |(d:ℤ)-2*p| := by
    rcases le_total 0 ((d:ℤ)-2*p) with hv | hv
    · rw [abs_of_nonneg hv]; exact h
    · rw [abs_of_nonpos hv]; exact dvd_neg.mpr h
  have bound := Int.le_of_dvd ht hdiv
  have ub : |(d:ℤ)-2*p| < L-1 := abs_lt.mpr (by constructor <;> omega)
  exact (not_le_of_gt ub) bound

theorem hankel {C k m n b r : ℕ}
    (m_eq : n < 3*m+3) (gap : (6*b+2)*(k+1)+3 < n)
    (lower : k*(m-2*b) ≤ r) (upper : r ≤ C*n+1) :
    k ≤ 3*C := by
  by_contra! bad
  have a := Nat.mul_le_mul_right n (show k ≥ 3*C+1 by omega)
  have b' := Nat.mul_le_mul_left k (show n ≤ 3*m+2 by omega)
  have f := Nat.mul_le_mul_left (3*k) (show m ≤ m-2*b+2*b by omega)
  nlinarith only [a,b',f,lower,upper,gap, Nat.zero_le b]


/-- Exact transformation of the collapsing update after the
two successive displacements have been removed. -/
theorem recenter {a b c d X Y Z : ℚ} (ha : a ≠ 0)
    (hy : Y ≠ 0) (h : a + b * X * Z ≠ 0) :
    (c+d*X*Z)/(Y*(a+b*X*Z)) =
      c/(Y*a) - ((b*c-a*d)*X*Z/(Y*a^2))/(1+(b*X/a)*Z) := by
  have hd : 1+(b*X/a)*Z = (a+b*X*Z)/a := by field_simp
  rw [hd,div_div_eq_mul_div]
  have ht : c/(Y*a) - (c+d*X*Z)/(Y*(a+b*X*Z)) =
      ((b*c-a*d)*X*Z/(Y*a^2)*a)/(a+b*X*Z) := by
    rw [div_sub_div _ _ (mul_ne_zero hy ha) (mul_ne_zero hy h),
      div_mul_eq_mul_div, div_div]
    apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hy ha) (mul_ne_zero hy h)) (mul_ne_zero (mul_ne_zero hy (pow_ne_zero 2 ha)) h)).mpr
    ring
  linarith only [ht]

/-- The matrix of the inverse update composed with the affine one. -/
theorem compare_maps {E D L P q Z : ℚ} :
    ((q*Z+P)-L) = q*Z+(P-L) ∧
    q*D-E*((q*Z+P)-L) = (-q*E)*Z+(q*D-E*(P-L)) := by
    constructor <;> ring

/-- Conjugation by an affine map, in homogeneous coordinates.
In particular its upper-right term has at most two translation factors. -/
theorem conjugate (u t a b c d X Y : ℚ) :
    let A := (1+a)*(u*X+t*Y)+b*Y
    let B := c*(u*X+t*Y)+(1+d)*Y
    A-t*B = u*(1+a-c*t)*X+(b+(a-d)*t-c*t^2)*Y ∧
    u*B = u^2*c*X + u*(1+d+c*t)*Y := by
    dsimp
    constructor <;> ring

/-- The cost of conjugating a lower-left perturbation by two translations
is still strictly positive at the resonant degree. -/
theorem positive_gap {L p : ℚ} (hl : 0 < L) (hp : 2*p < L) :
    0 < 1 - 2 * (p/L) := by
  rw [sub_pos, ← mul_div_assoc, div_lt_one hl]
  exact hp

/-- Equality at the first negative coefficient rules out a multiplier
of absolute value greater than one once its finitely many terms are small. -/
theorem first_negative {ι : Type*} (s : Finset ι) (v : ι → ℚ)
    (hsmall : ∀ i ∈ s, |v i| ≤ 1 / (s.card+1:ℚ)) :
    |∑ i ∈ s, v i| < 1 := by
  calc
    _ ≤ ∑ i ∈ s, |v i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _i ∈ s, 1 / (s.card+1:ℚ) := sum_le_sum hsmall
    _ = (s.card:ℚ)/(s.card+1:ℚ) := by simp [div_eq_mul_inv]
    _ < _ := (div_lt_one (by positivity)).mpr (by linarith)

theorem two_places {b v t : ℚ} (hb : b ≠ 0) (j h : ℕ) :
    v*b^(j+h) = -t ↔ v*b^j = -t/b^h := by
  rw [eq_div_iff (pow_ne_zero h hb),pow_add,← mul_assoc]

end DyadicLevel

#print axioms DyadicLevel.difference
#print axioms DyadicLevel.persistence
#print axioms DyadicLevel.separate
#print axioms DyadicLevel.choose_end
#print axioms DyadicLevel.resonance
#print axioms DyadicLevel.hankel
#print axioms DyadicLevel.recenter
#print axioms DyadicLevel.compare_maps
#print axioms DyadicLevel.conjugate
#print axioms DyadicLevel.positive_gap
#print axioms DyadicLevel.first_negative
#print axioms DyadicLevel.two_places
