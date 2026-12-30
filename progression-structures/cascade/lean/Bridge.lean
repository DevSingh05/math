import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Roots

/-! Finite algebra for the two paths in "The cost of recording all the walks".
We work over arbitrary fields, including characteristic two. -/
namespace HeightPaths
open Polynomial Finset

variable {K : Type*} [Field K]

theorem remove_factor (A : K[X]) {r n : ℕ} (hr : 0 < r)
    (h : X ^ n ∣ A * (X ^ r - 1)) : X ^ n ∣ A := by
  apply X_pow_dvd_iff.mpr
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    have e := X_pow_dvd_iff.mp h d hd
    rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow'] at e
    by_cases hr' : r ≤ d
    · rw [if_pos hr', ih (d-r) (by omega) (by omega), zero_sub] at e
      exact neg_eq_zero.mp e
    · rw [if_neg hr', zero_sub] at e
      exact neg_eq_zero.mp e

theorem vanishing (A : K[X]) (S : Finset K)
    (hsize : A.natDegree < S.card) (h : ∀ z ∈ S, A.eval z = 0) :
    A = 0 := by
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero A
      (f := fun z : ↥S => z.val) Subtype.val_injective (fun z => h _ z.property) ?_
  simpa using hsize

theorem factor_degree (r : ℕ) : ((X ^ r - 1) : K[X]).natDegree = r := by
  simpa using (natDegree_X_pow_sub_C (n := r) (r := (1 : K)))

/-- U,V encode the prefixes and P,Q the later loops. Any set of
    sufficiently many distinct roots of the cross product suffices. -/
theorem bridge (U V P Q : K[X]) (a b r s n : ℕ)
    (hr : 0 < r) (hs : 0 < s) (ha : n ≤ a) (hb : n ≤ b)
    (hU : U.natDegree < a) (hV : V.natDegree < b)
    (hP : P.natDegree < r) (hQ : Q.natDegree < s)
    (S : Finset K) (size : max a b + r + s ≤ S.card)
    (roots : ∀ z ∈ S, ((U-V)*(X^r-1)*(X^s-1) -
        (X^a*(P*(X^s-1)) - X^b*(Q*(X^r-1)))).eval z = 0) :
    ∀ j < n, U.coeff j = V.coeff j := by
  have hc : ((U-V)*(X^r-1)*(X^s-1)) = X^a*(P*(X^s-1)) - X^b*(Q*(X^r-1)) := by
    apply sub_eq_zero.mp
    apply vanishing _ S _ roots
    have h1 := natDegree_sub_le U V
    have h2 := natDegree_mul_le (p := U - V) (q := X ^ r - 1)
    have h3 := natDegree_mul_le (p := (U-V)*(X^r-1)) (q := X ^ s - 1)
    have h4 := natDegree_mul_le (p := P) (q := X ^ s - 1)
    have h5 := natDegree_mul_le (p := Q) (q := X ^ r - 1)
    have h6 := natDegree_mul_le (p := X ^ a) (q := P*(X^s-1))
    have h7 := natDegree_mul_le (p := X ^ b) (q := Q*(X^r-1))
    have h8 := natDegree_sub_le (X^a*(P*(X^s-1))) (X^b*(Q*(X^r-1)))
    simp only [factor_degree, natDegree_X_pow] at h2 h3 h4 h5 h6 h7
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (by omega)
  have e : X ^ n ∣ (U-V)*(X^r-1)*(X^s-1) := by
    rw [hc]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ ha) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ hb) _)
  intro j hj
  have c := X_pow_dvd_iff.mp (remove_factor _ hr (remove_factor _ hs e)) j hj
  exact sub_eq_zero.mp ((coeff_sub _ _ _).symm.trans c)

/-- Crude loss when an entire group of d-th roots is omitted. -/
theorem retained {D a b r s N e : ℕ} (hN : D^2 ≤ 32*N) (he : 1000*e ≤ D)
    (ha : a+r ≤ D^2 / 100) (hb : b+s ≤ D^2 / 100) :
    max a b + r + s ≤ N - 6*e*D := by
  have : 1000*e*D ≤ D^2 := by nlinarith [Nat.mul_le_mul_right D he]
  rw [Nat.mul_assoc 1000 e D] at this
  rw [Nat.mul_assoc 6 e D]
  omega

/-- The two pairs of later labels eliminate the common initial reading. -/
theorem eliminate {R : Type*} [CommRing R] (x A B D U V P Q : R) (a b r s : ℕ)
    (ha : x^a * B = A+U) (hb : x^b * D = A+V)
    (hp : P = (x^r-1)*B) (hq : Q = (x^s-1)*D) :
    (U-V)*(x^r-1)*(x^s-1) - (x^a*(P*(x^s-1)) - x^b*(Q*(x^r-1))) = 0 := by
  rw [hp, hq]
  linear_combination -(x^r-1)*(x^s-1)*ha + (x^r-1)*(x^s-1)*hb

/-- A path of all plus signs contributes zero to the cross product. -/
theorem all_plus (U V P Q : ℤ[X]) (a b r s : ℕ)
    (hu : (X-1)*U = X^a-1) (hv : (X-1)*V = X^b-1)
    (hp : (X-1)*P = X^r-1) (hq : (X-1)*Q = X^s-1) :
    (U-V)*(X^r-1)*(X^s-1) - (X^a*(P*(X^s-1)) - X^b*(Q*(X^r-1))) = 0 := by
  have hx : (X-1 : ℤ[X]) ≠ 0 := by
    intro h
    have e := congrArg (eval (0 : ℤ)) h
    simp at e
  apply mul_left_cancel₀ hx
  linear_combination (X^r-1)*(X^s-1)*hu - (X^r-1)*(X^s-1)*hv -
    X^a*(X^s-1)*hp + X^b*(X^r-1)*hq

/-- Dividing the signed relation by two on each row gives bit roots. -/
theorem bit_root [CharP K 2] (d : ℕ) (z : K) (hz : z ^ d = 1)
    (F G : ℤ[X]) (eq : F = (-2 : ℤ) • G)
    (row : ∀ j, (4 : ℤ) ∣ (F %ₘ (X^d-1)).coeff j) :
    (G.map (Int.castRingHom K)).eval z = 0 := by
  have e : ((G %ₘ (X^d-1)).map (Int.castRingHom K)) = 0 := by
    ext j
    rw [coeff_map, coeff_zero]
    change (((G %ₘ (X^d-1)).coeff j : ℤ) : K) = 0
    apply (CharP.intCast_eq_zero_iff K 2 _).mpr
    specialize row j
    rw [eq, smul_modByMonic, coeff_smul, smul_eq_mul] at row
    norm_num
    omega
  have hdiv := modByMonic_add_div G (X^d-1)
  rw [← hdiv, Polynomial.map_add, e, zero_add, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, eval_mul, eval_sub,
    eval_pow, eval_X, eval_one, hz, sub_self, zero_mul]

/-- Once the exceptional mass and length are each at most δ/4,
    the predictor count forces a quadratic list. -/
theorem list_cost (δ m c e t : ℝ) (hc : 0 < c)
    (he : e ≤ δ/4) (ht : t ≤ δ/4) (ok : δ ≤ c*m + e + t) :
    δ/(2*c) ≤ m := by
  rw [div_le_iff₀ (by positivity : 0 < 2*c)]
  linarith

#print axioms eliminate
#print axioms all_plus
#print axioms bit_root
#print axioms list_cost
#print axioms remove_factor
#print axioms vanishing
#print axioms factor_degree
#print axioms bridge
#print axioms retained
end HeightPaths
