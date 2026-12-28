import Mathlib.Tactic

/-!
The two-form case of the simultaneous obstruction.
The spectral summability and lower bound on the joint totient ratio
outside the exceptional set are inputs.
-/
namespace AffinePatterns

theorem determinant {a b c d n p : ℤ} (hx : p ∣ a*n+b) (hy : p ∣ c*n+d) :
    p ∣ a*d-c*b := by
  have h := dvd_sub (dvd_mul_of_dvd_right hy a) (dvd_mul_of_dvd_right hx c)
  rw [show a*d-c*b = a*(c*n+d)-c*(a*n+b) by ring]
  exact h

theorem pair_cost {A B u v L C : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hjoint : 1 ≤ C*L*u*v) (hsave : L ≤ A*B) :
    2 ≤ C * ((A*u)^2 + (B*v)^2) := by
  have hmul := mul_le_mul_of_nonneg_left hsave
    (show 0 ≤ C*u*v by positivity)
  have hsq := mul_nonneg hC (sq_nonneg (A*u-B*v))
  linarith

theorem pair_mass {A B u v L w : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hjoint : ∀ i, 1 ≤ C*L i*u i*v i)
    (hsave : ∀ i, L i ≤ A i*B i)
    (hx : Summable (fun i => w i * (A i*u i)^2))
    (hy : Summable (fun i => w i * (B i*v i)^2)) :
    Summable w := by
  refine Summable.of_nonneg_of_le hw ?_ ((hx.add hy).mul_left C)
  intro i
  have h := pair_cost hC (hu i) (hv i) (hjoint i) (hsave i)
  have hm := mul_le_mul_of_nonneg_left h (hw i)
  linarith [hw i]

end AffinePatterns

#print axioms AffinePatterns.determinant
#print axioms AffinePatterns.pair_mass
