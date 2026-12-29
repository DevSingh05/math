import Mathlib.Tactic

/-! Finite determinant and order calculations for the two-dimensional lift. -/
namespace IrreducibleGrowth

/-- Two independent rows recover both coordinates after multiplication
by their determinant. -/
theorem recover {a b c d x y q : ℤ} (h : q ∣ a*x+b*y) (k : q ∣ c*x+d*y) :
    q ∣ (a*d-b*c)*x ∧ q ∣ (a*d-b*c)*y := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := k
  constructor
  · refine ⟨d*r-b*s, ?_⟩
    linear_combination d*hr-b*hs
  · refine ⟨a*s-c*r, ?_⟩
    linear_combination a*hs-c*hr

theorem tail_limit {a b c d x y q k : ℤ}
    (h : q ∣ a*x+b*y) (j : q ∣ c*x+d*y)
    (g : ℤ) (hg' : g ≠ 0)
    (hq : k*g ∣ q) (u v : ℤ) (hbez : u*x + v*y = g) :
    k ∣ (a*d-b*c) := by
  obtain ⟨h1,h2⟩ := recover h j
  have t : q ∣ (a*d-b*c)*g := by
    rw [← hbez, mul_add, mul_left_comm _ u, mul_left_comm _ v]
    exact dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 v)
  obtain ⟨w,hw⟩ := hq.trans t
  refine ⟨w,mul_right_cancel₀ hg' ?_⟩
  linear_combination hw

theorem propagated {g : ℕ → ℤ} (h : ∀ j, 2*g j ∣ g (j+1)) (i k : ℕ) :
    2^k*g i ∣ g (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_dvd_mul_left 2 ih).trans (h (i+k))

theorem no_unbounded_delays (D : ℤ) (hd : D ≠ 0)
    {k : ℕ} (hh : (2:ℤ)^k ∣ D) : 2^k ≤ D.natAbs := by
  have t := Int.natAbs_dvd_natAbs.mpr hh
  simpa using Nat.le_of_dvd (Int.natAbs_pos.mpr hd) t

theorem det_scales (a b c d x y z w : ℤ) :
    (a*x+b*y)*(c*z+d*w)-(c*x+d*y)*(a*z+b*w) =
         (a*d-b*c)*(x*w-y*z) := by ring

theorem det_lattice (a b c d y z : ℤ) {v : ℤ}
    (hv : a*y+b*z = v*y) (hw : c*y+d*z = v*z) :
    (a*d-b*c-v*(a+d)+v^2)*y = 0 := by
  linear_combination (d-v)*hv-b*hw

/-- A vector and its image under a commuting action belong to the
same sublattice. -/
theorem index_forces_size {index mult delta : ℤ}
    (hd : delta ≠ 0) (hm : mult ≠ 0) (h : index ∣ mult^2*delta) :
    index ≤ mult^2*|delta| := by
  have hp : 0 < |mult^2*delta| := abs_pos.mpr (by simp [hm, hd])
  have hh : index ∣ |mult^2*delta| := by rwa [dvd_abs]
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)] at hp hh
  exact Int.le_of_dvd hp hh

/-- Equality of wedge orders forces positive loss in both directions. -/
theorem split_order {a b r : ℕ} (ha : 0 < a) (h : 2*b+r = a+r) :
    0 < b ∧ 0 < a-b := by omega

theorem kernel_separation {V : Type*} [AddCommGroup V]
    (M J : V →+ V) (inj : ∀ x, M (M x) = 0 → M x = 0)
    (image : ∀ x, J x = 0 → ∃ y, M y = x)
    (w : V) (h : M w = 0) (k : J w = 0) : w = 0 := by
  obtain ⟨y, rfl⟩ := image w k
  exact inj y h

theorem prime_lead {p D C A : ℝ} (hp : 0 < p) (hc : 0 ≤ C)
    (hh : 16*C^2 < p) (h : p^2 < A) (ha : A ≤ 4*p*D) :
    C*Real.sqrt p < D := by
  have h1 : 4*C < Real.sqrt p := by
    nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg p]
  have h2 : p < 4*D := by nlinarith
  nlinarith [Real.sq_sqrt hp.le,
    mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr hp)]

#print axioms recover
#print axioms tail_limit
#print axioms propagated
#print axioms no_unbounded_delays
#print axioms det_scales
#print axioms det_lattice
#print axioms index_forces_size
#print axioms split_order
#print axioms kernel_separation
#print axioms prime_lead
end IrreducibleGrowth
