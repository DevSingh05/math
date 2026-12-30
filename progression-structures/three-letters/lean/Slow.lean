import Mathlib.Tactic

/-! The slow-coordinate update and the surviving negative coefficients. -/
namespace SlowCoordinate

variable {K : Type*} [Field K]

def bracket (a b : K × K) : K := a.1*b.2 - a.2*b.1

def apply2 (p q r s : K) (x : K × K) : K × K :=
  (p*x.1 + q*x.2, r*x.1+s*x.2)

theorem transform (p q r s : K) (x y : K × K) :
    bracket (apply2 p q r s x) (apply2 p q r s y) =
          (p*s-q*r)*bracket x y := by
  unfold bracket apply2
  ring

def cr (a b c d : K × K) :=
    (bracket a c * bracket b d) / (bracket a d * bracket b c)

/-- Invariance is stated with homogeneous coordinates to include infinity. -/
theorem cross_ratio {p q r s : K} (det : p*s-q*r ≠ 0) (a b c d : K × K) :
    cr (apply2 p q r s a) (apply2 p q r s b)
       (apply2 p q r s c) (apply2 p q r s d) = cr a b c d := by
  simp only [cr, transform]
  rw [mul_mul_mul_comm (p*s-q*r) (bracket a c),
      mul_mul_mul_comm (p*s-q*r) (bracket a d)]
  exact mul_div_mul_left _ _ (mul_ne_zero det det)

/-- A fixed nonzero Laurent exponent cannot be divisible by all powers. -/
theorem exponent_zero {b : ℕ} (hb : 1 < b) {j : ℤ}
    (h : ∀ n : ℕ, (b:ℤ)^n ∣ j) : j = 0 := by
  by_contra hn
  obtain ⟨n, hlt⟩ := pow_unbounded_of_one_lt j.natAbs hb
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr (h n))
  simp only [Int.natAbs_pow, Int.natAbs_natCast] at hle
  exact hlt.not_ge hle

/-- The transport equations intertwine the horizontal gauge
and the vertical update at consecutive levels. -/
theorem gauge {G : Type*} [Group G] (m h g d u : G)
    (he : m*h = g*d) : g⁻¹*(m*u) = d*(h⁻¹*u) := by
  have ha : m = g*d*h⁻¹ := by rw [← he]; group
  rw [ha]
  group

/-- The error in the finite conjugating product is the error of the
last factor multiplied on both sides by the preceding terms. -/
theorem conjugation_error {R : Type*} [Ring R] (x y z : R) :
    x*y*z-x*z = x*(y-1)*z := by noncomm_ring

theorem linear_update {u v x a : K} (ha : a ≠ 0) :
    a*(x + -u/a) + u + v = a*x + v := by
  field_simp
  ring

theorem disjoint {r s t d : ℝ} (hd : 1 < d) (hs : s < -r)
    (ht : -d*r < t) : d*s < t := by
  nlinarith

theorem ratio_cancellation {a b c w : K} (hb : b ≠ 0) (hw : w ≠ 0) :
    (a*c*w)/(b*w) = a*c/b := by
  field_simp

/-- Compare the two consecutive appearances of a single negative term. -/
theorem remove_vertical (m u v l b : ℤ) (n : ℕ)
    (h : m ∣ u*l^n+v*b^n) (h' : m ∣ u*l^(n+1)+v*b^(n+1)) :
    m ∣ u*(l-b)*l^n := by
  have eq : u*(l-b)*l^n = u*l^(n+1)+v*b^(n+1)-b*(u*l^n+v*b^n) := by ring
  rw [eq]
  exact dvd_sub h' (dvd_mul_of_dvd_right h b)

theorem source_separation {u v l b : ℚ} {i j k m : ℕ}
    (h1 : u*l^i = v*b^j) (h2 : u*l^(i+k) = v*b^(j+m))
    (hx : u*l^i ≠ 0) : l^k = b^m := by
  apply mul_left_cancel₀ hx
  rw [mul_assoc, ← pow_add, h2, pow_add, ← mul_assoc, ← h1]

theorem survives {a : K} (ha : a ≠ 0) (c : ℕ → K) (h0 : c 0 = 1)
    (h : ∀ j, c (j+1) = a*c j) (n : ℕ) : c n ≠ 0 := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [h]; exact mul_ne_zero ha ih

theorem contradiction {a : K} (ha : a ≠ 0) (c : ℕ → K) (h0 : c 0 = 1)
    (h : ∀ j, c (j+1) = a*c j) {b : ℕ} (hb : 1 < b)
    {k : ℤ} (hk : k ≠ 0)
    (support : ∀ j, c j ≠ 0 → (b:ℤ)^j ∣ k) : False :=
  hk (exponent_zero hb fun j => support j (survives ha c h0 h j))

#print axioms transform
#print axioms cross_ratio
#print axioms exponent_zero
#print axioms gauge
#print axioms conjugation_error
#print axioms linear_update
#print axioms disjoint
#print axioms ratio_cancellation
#print axioms remove_vertical
#print axioms source_separation
#print axioms survives
#print axioms contradiction
end SlowCoordinate
