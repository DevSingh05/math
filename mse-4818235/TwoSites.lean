import Mathlib

/-! Algebraic part of the two-site calculation. The assumptions are the
first-hit identities obtained by the strong Markov property. -/
namespace PrimeAxis

theorem both_sites {a b d left right : ℝ}
    (hd : 0 ≤ d) (ha : a = left + right*d) (hb : b = right + left*d) :
    left*d + right*d = (a+b)*d/(1+d) := by
  rw [ha, hb]
  field_simp
  ring

theorem covariance {a b d : ℝ} (hd : 0 ≤ d) :
    (a+b)*d/(1+d) - a*b = b*d + a*(d-b) - (a+b)*d^2/(1+d) := by
  field_simp
  ring

theorem main_term {c p q : ℝ} (hp : 0 < p) (hq : p < q) :
    c/q*(c/(q-p)) + c/p*(c/(q-p)-c/q) = 2*c^2/(q*(q-p)) := by
  have h : 0 < q-p := by linarith
  have hq' : 0 < q := by linarith
  field_simp
  ring

#print axioms both_sites
#print axioms covariance
#print axioms main_term
end PrimeAxis
