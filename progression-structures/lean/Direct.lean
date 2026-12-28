import Mathlib.Tactic

/-! The algebraic end of the prime-two obstruction for singular directions. -/
namespace SingularLimit

section Ring
variable {R : Type*} [CommRing R] [IsDomain R]

/-- If an integral column has a unit entry, a proportional integral
column is an integral multiple of it, after cancelling a common factor. -/
theorem integral_scalar {ι : Type*} {a b : ι → R} {j : R} (hj : j ≠ 0)
    (hu : ∃ i, IsUnit (b i))
    (hw : ∀ i k, a i * (j*b k) = a k * (j*b i)) :
    ∃ c : R, ∀ i, a i = c*b i := by
  obtain ⟨k, hk⟩ := hu
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hk
  refine ⟨a k * d, fun i => ?_⟩
  have h : a i * b k = a k * b i := by
    apply mul_left_cancel₀ hj
    linear_combination hw i k
  calc
    a i = a i * b k * d := by rw [mul_assoc,hd,mul_one]
    _ = a k * d * b i := by rw [h]; ring

/-- If J is nonzero modulo the prime p, the quotient by J has no p torsion. -/
theorem strip_prime {p J f : R} (hp : Prime p) (hn : ¬p ∣ J)
    (h : J ∣ p*f) : J ∣ f := by
  obtain ⟨g,hg⟩ := h
  have hd : p ∣ J*g := by rw [← hg]; exact dvd_mul_right _ _
  obtain ⟨t,ht⟩ := (hp.dvd_or_dvd hd).resolve_left hn
  refine ⟨t, mul_left_cancel₀ hp.ne_zero ?_⟩
  rw [hg, ht]; ring

theorem strip_power {p J f : R} (hp : Prime p) (hn : ¬p ∣ J) (n : ℕ)
    (h : J ∣ p^n*f) : J ∣ f := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
      rw [pow_succ', mul_assoc] at h
      exact ih (strip_prime hp hn h)

/-- R(Mb) is a nonzero scalar plus a multiple of J in one coordinate. -/
theorem force_factor {p J c r y u : R} (hp : Prime p) (hn : ¬p ∣ J)
    (n : ℕ) (hu : IsUnit u) (hr : r = p^n*u + J*y) (h : J ∣ c*r) : J ∣ c := by
  rw [hr,mul_add] at h
  have hsub := dvd_sub h (dvd_mul_of_dvd_right (dvd_mul_right J y) c)
  rw [add_sub_cancel_right,← mul_assoc,mul_comm c] at hsub
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hu
  have hdiv := dvd_mul_of_dvd_left hsub w
  rw [mul_assoc, hw,mul_one] at hdiv
  exact strip_power hp hn n hdiv
end Ring

section Residue
variable {k : Type*} [CommRing k] [IsDomain k]

/-- Modulo two the quotient J/Y loses exactly one Y-factor. -/
theorem order_contradiction {Y b a : k} (hy : Y ≠ 0) (hn : ¬IsUnit Y)
    (hb : IsUnit b) (d : ℕ) (h : Y^(d+1) ∣ a) (ha : a = Y^d*b) : False := by
  obtain ⟨u,hu⟩ := h
  rw [ha,pow_succ,mul_assoc] at hu
  have e := mul_left_cancel₀ (pow_ne_zero d hy) hu
  rw [e] at hb
  exact hn (isUnit_of_mul_isUnit_left hb)
end Residue

#print axioms integral_scalar
#print axioms strip_prime
#print axioms strip_power
#print axioms force_factor
#print axioms order_contradiction
end SingularLimit
