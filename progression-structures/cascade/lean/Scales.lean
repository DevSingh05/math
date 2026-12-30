import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Polynomial part of "The cost of recording all the walks".
The input to the chain argument is a family of finite sets
of distinct roots with stated cardinality bounds. -/
namespace WalkRecords
open Finset Polynomial

noncomputable def den (q : ℕ) : ℂ[X] := X ^ q - 1

theorem den_degree (q : ℕ) : (den q).natDegree = q := by
  simpa [den] using (natDegree_X_pow_sub_C (n := q) (r := (1 : ℂ)))

theorem den_nonzero {q : ℕ} (h : 0 < q) : den q ≠ 0 := by
  intro he
  have hq := den_degree q
  rw [he, natDegree_zero] at hq
  omega

theorem telescope (z : ℂ) (x h : ℕ → ℂ) (q : ℕ)
    (step : ∀ i < q, z * h (i + 1) = h i + x i) :
    ∑ i ∈ range q, z ^ i * x i = z ^ q * h q - h 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ih fun i hi => step i (by omega), pow_succ, mul_assoc,
      step q (by omega)]
    ring

theorem interpolate {p r : ℂ[X]} {q t : ℕ}
    (hp : p.natDegree < q) (hr : r.natDegree < t)
    (S : Finset ℂ) (hsize : q + t ≤ S.card)
    (matchData : ∀ z ∈ S, ∃ a : ℂ, p.eval z = (z ^ q - 1) * a ∧
                                     r.eval z = (z ^ t - 1) * a) :
    p * den t = r * den q := by
  apply sub_eq_zero.mp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun z : ↥S => z.val) Subtype.val_injective ?_ ?_
  · intro z
    obtain ⟨a, ha, hb⟩ := matchData z.val z.property
    simp only [den, eval_sub, eval_mul, eval_pow, eval_X, eval_one, ha, hb]
    ring
  · rw [Fintype.card_coe]
    refine lt_of_lt_of_le (lt_of_le_of_lt (natDegree_sub_le _ _) ?_) hsize
    apply max_lt
    · exact lt_of_le_of_lt (natDegree_mul_le.trans (by rw [den_degree])) (by omega)
    · exact lt_of_le_of_lt (natDegree_mul_le.trans (by rw [den_degree])) (by omega)

theorem compose {p r s : ℂ[X]} {q t u : ℕ}
    (ht : 0 < t) (hpr : p * den t = r * den q) (hrs : r * den u = s * den t) :
    p * den u = s * den q := by
  apply mul_right_cancel₀ (den_nonzero ht)
  linear_combination (den u) * hpr + (den q) * hrs

theorem transport {p r : ℂ[X]} {q t : ℕ} (ht : 0 < t)
    (hpr : p * den t = r * den q) (z : ℂ) (hz : z ^ q = 1)
    (hclosed : z ^ t = 1 → r.eval z = 0) : p.eval z = 0 := by
  by_cases hzt : z ^ t = 1
  · have h1 := congrArg (fun f : ℂ[X] => f.derivative.eval z) hpr
    simp only [den, derivative_mul, derivative_sub, derivative_one, derivative_X_pow,
      eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one,
      hz, hzt, hclosed hzt, sub_self, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at h1
    have zne : z ≠ 0 := by
      intro e
      rw [e, zero_pow ht.ne'] at hzt
      exact zero_ne_one hzt
    exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero
      (Nat.cast_ne_zero.mpr ht.ne') (pow_ne_zero _ zne))
  · have h1 := congrArg (fun f : ℂ[X] => f.eval z) hpr
    simp only [den, eval_sub, eval_mul, eval_X, eval_pow, eval_one, hz, sub_self, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hzt)

theorem no_chain (L : ℕ) (p : ℕ → ℂ[X]) (q : ℕ → ℕ)
    (positive : ∀ i, 0 < q i)
    (degree : ∀ i, (p i).natDegree < q i)
    (start : p 0 ≠ 0)
    (points : ℕ → Finset ℂ)
    (large : ∀ i < L, q i + q (i+1) ≤ (points i).card)
    (coherent : ∀ i < L, ∀ z ∈ points i, ∃ a : ℂ,
        (p i).eval z = (z ^ q i - 1) * a ∧
        (p (i+1)).eval z = (z ^ q (i+1) - 1) * a)
    (closure : ∀ z : ℂ, z ^ q 0 = 1 → z ^ q L = 1 → (p L).eval z = 0) :
    False := by
  have chain : ∀ i ≤ L, p 0 * den (q i) = p i * den (q 0) := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      exact compose (positive i) (ih (by omega))
        (interpolate (degree i) (degree (i+1)) (points i)
          (large i (by omega)) (coherent i (by omega)))
  have hn := positive 0
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (q 0) := by
    by_cases h : q 0 = 1
    · exact ⟨1, by rw [h]; simp⟩
    · refine ⟨Complex.exp (2 * ↑Real.pi * Complex.I * (↑(1 : ℕ) / ↑(q 0))),
        (Complex.isPrimitiveRoot_iff _ _ hn.ne').mpr ?_⟩
      exact ⟨1, by omega, Nat.coprime_one_left _, rfl⟩
  apply start
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun z : ↥(nthRootsFinset (q 0) (1 : ℂ)) => z.val)
    Subtype.val_injective ?_ ?_
  · intro z
    have h := (mem_nthRootsFinset hn _).mp z.property
    exact transport (positive L) (chain L le_rfl) z h (closure z h)
  · rw [Fintype.card_coe, hz.card_nthRootsFinset]
    exact degree 0


noncomputable def block (x : ℕ → ℂ) (q : ℕ) : ℂ[X] :=
  ∑ j ∈ range q, C (x j) * X ^ j

theorem block_degree (x : ℕ → ℂ) {q : ℕ} (hq : 0 < q) :
    (block x q).natDegree < q := by
  refine lt_of_le_of_lt (b := q - 1) ?_ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' := mem_range.mp hj
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, natDegree_X_pow]
  omega

theorem block_nonzero (x : ℕ → ℂ) (hx : x 0 ≠ 0) {q : ℕ} (hq : 0 < q) :
    block x q ≠ 0 := by
  have he : (block x q).eval 0 = x 0 := by
    rcases q with _ | q
    · omega
    clear hq
    induction q with
    | zero => simp [block]
    | succ q ih =>
      unfold block at *
      rw [sum_range_succ, eval_add, ih, eval_mul, eval_pow, eval_X,
        zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero]
  intro h
  exact hx (he.symm.trans (by rw [h, eval_zero]))

noncomputable def reading (h : ℕ → ℂ) (d : ℕ) (z : ℂ) (i : ℕ) :=
  ∑ j ∈ range d, z ^ j * h (i + j)

theorem advance (x h : ℕ → ℂ) (d : ℕ) (z : ℂ) (hz : z ^ d = 1)
    (i : ℕ) (step : h (i + d) = h i + x i) :
    z * reading h d z (i + 1) = reading h d z i + x i := by
  have e := sum_range_succ (fun j => z ^ j * h (i + j)) d
  rw [sum_range_succ', hz, step, one_mul, pow_zero, Nat.add_zero, one_mul] at e
  unfold reading
  rw [mul_sum]
  have hsum : ∑ j ∈ range d, z * (z ^ j * h (i + 1 + j))
      = ∑ j ∈ range d, z ^ (j + 1) * h (i + (j + 1)) := by
    apply sum_congr rfl
    intro j _
    rw [pow_succ', ← mul_assoc, show i + 1 + j = i + (j + 1) by omega]
  rw [hsum]
  linear_combination e

theorem record (x h : ℕ → ℂ) (q d : ℕ) (z : ℂ) (hz : z ^ d = 1)
    (step : ∀ i, h (i + d) = h i + x i)
    (same : ∀ j < d, h (q + j) = h j) :
    (block x q).eval z = (z ^ q - 1) * reading h d z 0 := by
  have back : reading h d z q = reading h d z 0 := by
    apply sum_congr rfl
    intro j hj
    rw [same j (mem_range.mp hj), Nat.zero_add]
  have e := telescope z x (reading h d z) q fun i _ => advance x h d z hz i (step i)
  rw [back] at e
  rw [block, eval_finsetSum, sub_mul, one_mul, ← e]
  apply sum_congr rfl
  intro j _
  rw [eval_mul, eval_pow, eval_X, eval_C, mul_comm]

/-- The endpoint cross-check for any list of nested height records.
    The sets of roots and their sizes can be supplied separately. -/
theorem incompatible (x : ℕ → ℂ) (hx : x 0 ≠ 0)
    (h : ℕ → ℕ → ℂ) (step : ∀ d > 0, ∀ i, h d (i + d) = h d i + x i)
    (L : ℕ) (D q : ℕ → ℕ) (positive : ∀ i, 0 < q i)
    (nested : ∀ i < L, D i ≤ D (i+1))
    (last : q 0 ≤ D L)
    (points : ℕ → Finset ℂ)
    (orders : ∀ i < L, ∀ z ∈ points i, ∃ d, 0 < d ∧ d ≤ D i ∧ z ^ d = 1)
    (large : ∀ i < L, q i + q (i+1) ≤ (points i).card)
    (returns : ∀ i ≤ L, ∀ d > 0, d ≤ D i → ∀ j < d, h d (q i + j) = h d j) :
    False := by
  refine no_chain L (fun i => block x (q i)) q positive
    (fun i => block_degree x (positive i)) (block_nonzero x hx (positive 0))
    points large ?_ ?_
  · intro i hi z hz
    obtain ⟨d, hd, hdi, hdZ⟩ := orders i hi z hz
    exact ⟨reading (h d) d z 0, record x (h d) (q i) d z hdZ (step d hd)
        (returns i (by omega) d hd hdi),
      record x (h d) (q (i+1)) d z hdZ (step d hd)
        (returns (i+1) hi d hd (hdi.trans (nested i hi)))⟩
  · intro z hz hZ
    rw [record x (h (q 0)) (q L) (q 0) z hz (step (q 0) (positive 0))
      (returns L le_rfl (q 0) (positive 0) last), hZ, sub_self, zero_mul]

#print axioms block_degree
#print axioms block_nonzero
#print axioms advance
#print axioms record
#print axioms incompatible
#print axioms den_degree
#print axioms den_nonzero
#print axioms telescope
#print axioms interpolate
#print axioms compose
#print axioms transport
#print axioms no_chain
end WalkRecords
