import Direct

namespace SingularLimit

/-- A quantitative version of stripping powers in the quotient by J.
The errors reduce to a multiple of p in the quotient. -/
theorem strip_error {R : Type*} [CommRing R] [IsDomain R] {p J c r y u x : R}
    (hp : Prime p) (hn : ¬p ∣ J) (n : ℕ) (hu : IsUnit u)
    (hr : r = p^n*u + J*y) (h : J ∣ c*r + p^(n+1)*x) :
    ∃ t, J ∣ c + p*t := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨x*v, ?_⟩
  have hi : J ∣ p^n*(c+p*(x*v)) := by
    have hd := dvd_sub h (dvd_mul_of_dvd_right (dvd_mul_right J y) c)
    rw [hr,pow_succ] at hd
    refine (dvd_mul_of_dvd_left hd v).trans ?_
    apply dvd_of_eq
    linear_combination c*p^n*hv
  exact strip_power hp hn n hi

#print axioms strip_error
end SingularLimit
