import Mathlib.Tactic

/-! # The recurrence and exact lifting used in the seed orbit argument -/
namespace Orbit

section Algebra
variable {R : Type*} [CommRing R]

def U (a b : R) : ℕ → R
| 0 => 0
| 1 => 1
| n+2 => a*U a b (n+1) - b*U a b n

theorem closed_form (x y : R) (n : ℕ) :
    (x-y)*U (x+y) (x*y) n = x^n - y^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more n h k =>
    rw [U]
    linear_combination (x+y)*k - x*y*h

/-- If U_h vanishes, a solution of the recurrence is multiplied by
the same scalar after h steps, independently of the initial values. -/
theorem shift (a b : R) (f : ℕ → R)
    (hf : ∀ n, f (n+2) = a*f (n+1) - b*f n) (n h : ℕ) :
    f (n+h+1) = U a b (h+1) * f (n+1) - b*U a b h * f n := by
  induction h using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U, hf]
  | more h x y =>
    have h1 : U a b (h+2+1) = a * U a b (h+2) - b * U a b (h+1) := rfl
    have h2 : U a b (h+2) = a * U a b (h+1) - b * U a b h := rfl
    rw [show n+(h+2)+1 = n+(h+1)+2 by omega, hf, y, Nat.add_assoc n h 1 |>.symm, x, h1, h2]
    ring

theorem scalar_shift {a b : R} (f : ℕ → R)
    (hf : ∀ n, f (n+2) = a*f (n+1) - b*f n)
    (n h : ℕ) (hz : U a b (h+1) = 0) :
    f (n+(h+1)) = -b*U a b h*f n := by
  rw [← Nat.add_assoc,shift a b f hf,hz]
  ring

theorem repeated_zero {a b : R} (h : ℕ) (hz : U a b (h+1) = 0) (j : ℕ) :
    U a b ((h+1)*j) = 0 := by
  induction j with
  | zero => simp [U]
  | succ j ih =>
    rw [Nat.mul_succ,scalar_shift (U a b) (fun _ => rfl) _ _ hz, ih, mul_zero]

theorem no_zero {a b : R} [Nontrivial R] (h p : ℕ)
    (hp : 0 < p) (rel : (h+1).Coprime p) (per : Function.Periodic (U a b) p) :
    U a b (h+1) ≠ 0 := by
  intro hz
  obtain ⟨j,k,hjk⟩ : ∃ j k : ℕ, (h+1)*j = 1+k*p := by
    by_cases hlarge : 1 < p
    · obtain ⟨j,_,hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime rel hlarge
      have e := Nat.mod_add_div ((h+1)*j) p
      rw [hj, Nat.mul_comm p] at e
      exact ⟨j,_,e.symm⟩
    · have : p=1 := by omega
      exact ⟨1,h,by rw [this, mul_one,mul_one]; omega⟩
  have eq := repeated_zero h hz j
  rw [hjk, ← smul_eq_mul, per.nsmul k 1, U] at eq
  exact one_ne_zero eq

end Algebra

section Lifting

/-- k is the modular inverse of the scale factor, including the
common denominator. A bound on differences lifts entire fibres. -/
theorem collision {q k x y u v : ℤ}
    (hx : q ∣ u-k*x) (hy : q ∣ v-k*y)
    (hc : q ∣ x-y) (hs : (u-v).natAbs < q.natAbs) : u = v := by
  apply sub_eq_zero.mp
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ?_ hs
  have hd := dvd_add (dvd_sub hx hy) (dvd_mul_of_dvd_right hc k)
  rw [show (u-k*x)-(v-k*y)+k*(x-y)=u-v by ring] at hd
  exact hd

open Finset

/-- Any rational coefficients cancelling on modular fibres cancel
on the exact fibres of the lifted exponent. The map between the
two sets of fibres need not be injective. -/
theorem lift_groups {ι : Type*} [Fintype ι]
    (x u : ι → ℤ) (c : ι → ℚ) (q k : ℤ)
    (hx : ∀ i, q ∣ u i - k * x i)
    (hs : ∀ i j, (u i - u j).natAbs < q.natAbs)
    (hz : ∀ r : ℤ, (∑ i : ι, if x i % q = r then c i else 0) = 0) :
    ∀ w : ℤ, (∑ i : ι, if u i = w then c i else 0) = 0 := by
  classical
  intro w
  let B := univ.filter (fun i => u i = w)
  let T := B.image (fun i => x i % q)
  calc
    _ = ∑ i : ι, ∑ r ∈ T, if x i % q = r then c i else 0 := by
      refine sum_congr rfl ?_
      intro i _
      have he : x i % q ∈ T ↔ u i = w := by
        constructor
        · intro h
          obtain ⟨j,hj,hh⟩ := mem_image.mp h
          have hd : q ∣ x j - x i := by
            have e := Int.emod_add_mul_ediv (x j) q
            have f := Int.emod_add_mul_ediv (x i) q
            refine ⟨x j / q - x i / q, ?_⟩
            rw [mul_sub]
            omega
          rw [← collision (hx j) (hx i) hd (hs j i)]
          exact (mem_filter.mp hj).2
        · intro h
          exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
      simp [he]
    _ = 0 := by
      rw [sum_comm]
      exact sum_eq_zero (fun r _ => hz r)

end Lifting

#print axioms closed_form
#print axioms shift
#print axioms scalar_shift
#print axioms repeated_zero
#print axioms no_zero
#print axioms collision
#print axioms lift_groups
end Orbit
