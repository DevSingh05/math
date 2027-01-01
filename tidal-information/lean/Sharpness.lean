import FiveReadings
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat

section SharpPart

/-!
# Sharpness of five fixed times for two unknown axes

Two symmetric trace-free quadratic signals have at most four coincidences
for each pair of unit axes. Conversely, every prescribed list of four
times in (0,1/100) has a pair of unit axes giving the same readings.
The two axes may differ. These are signal models.
-/
open AxisSamples Set Polynomial Filter Topology
noncomputable section
namespace AxisSharp

def left (t : ℝ) : Coeff ℝ :=
  ![![t^4, 0, 1/2], ![0, t^4, t/2], ![1/2, t/2, -2*t^4]]

def right (t : ℝ) : Coeff ℝ :=
  ![![0, 0, -(t^2)/2], ![0, 0, -(t^3)/2], ![-(t^2)/2, -(t^3)/2, 0]]

def valid (Q : Coeff ℝ) : Prop := (∀ i j, Q i j = Q j i) ∧ (∑ i, Q i i) = 0

theorem trace_free (t : ℝ) : valid (left t) ∧ valid (right t) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [Fin.sum_univ_three]
    change (t^4 + t^4 + -2*t^4) = 0
    ring
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [Fin.sum_univ_three]
    change (0+0+0 : ℝ) = 0
    ring

def lead (z : Vector ℝ) := z 0 ^ 2 + z 1 ^ 2 - 2 * z 2 ^ 2

theorem gap (z w : Vector ℝ) (t : ℝ) :
    quad (left t) z - quad (right t) w =
      z 0 * z 2 + z 1 * z 2 * t + w 0 * w 2 * t^2 + w 1 * w 2 * t^3 + lead z * t^4 := by
  simp only [quad,Fin.sum_univ_three,lead]
  change (t^4*z 0*z 0 + 0*z 0*z 1 + 1/2*z 0*z 2 +
    (0*z 1*z 0 + t^4*z 1*z 1 + t/2*z 1*z 2) +
    (1/2*z 2*z 0 + t/2*z 2*z 1 + -2*t^4*z 2*z 2)) -
    (0*w 0*w 0 + 0*w 0*w 1 + -(t^2)/2*w 0*w 2 +
    (0*w 1*w 0 + 0*w 1*w 1 + -(t^3)/2*w 1*w 2) +
    (-(t^2)/2*w 2*w 0 + -(t^3)/2*w 2*w 1 + 0*w 2*w 2)) = _
  ring

/-- The first axis realizes arbitrary constant and linear coefficients
after normalizing the leading coefficient to one. -/
theorem first_axis (a b : ℝ) :
    ∃ z : Vector ℝ, unit z ∧ lead z ≠ 0 ∧ (lead z)^2 ≤ 4 ∧
      z 0 * z 2 = lead z * a ∧ z 1 * z 2 = lead z * b := by
  let q := a^2+b^2
  have hq : 0 ≤ q := by unfold q; positivity
  let d := Real.sqrt (1+8*q)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d^2 = 1+8*q := Real.sq_sqrt (by positivity)
  have hd' : 0 < 1+d := by positivity
  let r := -4 / (1+d)
  have hr : r ≠ 0 := div_ne_zero (by norm_num) hd'.ne'
  have he : r^2 * q - 2 = r := by
    unfold r
    field_simp
    nlinarith only [hd2]
  let N := Real.sqrt (1+r^2*q)
  have hN : 0 < N := Real.sqrt_pos_of_pos (by positivity)
  have hN2 : N^2 = 1+r^2*q := Real.sq_sqrt (by positivity)
  let z : Vector ℝ := ![r*a/N, r*b/N, 1/N]
  have hunit : unit z := by
    change (r*a/N)^2 + (r*b/N)^2 + (1/N)^2 = 1
    field_simp
    unfold q at hN2
    nlinarith only [hN2]
  have hL : lead z = r/N^2 := by
    change (r*a/N)^2 + (r*b/N)^2 - 2*(1/N)^2 = r/N^2
    field_simp
    unfold q at he
    nlinarith only [he]
  refine ⟨z,hunit,by rw [hL]; exact div_ne_zero hr (pow_ne_zero _ hN.ne'),?_,?_,?_⟩
  · have hv : -2 ≤ lead z ∧ lead z ≤ 1 := by
      unfold unit at hunit
      unfold lead
      constructor <;> nlinarith [sq_nonneg (z 0),sq_nonneg (z 1),sq_nonneg (z 2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hv.2)]
  · rw [hL]
    change r*a/N * (1/N) = r/N^2 * a
    ring
  · rw [hL]
    change r*b/N * (1/N) = r/N^2 * b
    ring

/-- The second axis fills a disk of radius one half in its two
coefficient slots. -/
theorem second_axis (x y : ℝ) (h : x^2+y^2 ≤ 1/4) :
    ∃ w : Vector ℝ, unit w ∧ w 0 * w 2 = x ∧ w 1 * w 2 = y := by
  let d := Real.sqrt (1-4*(x^2+y^2))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d^2 = 1-4*(x^2+y^2) := Real.sq_sqrt (by linarith)
  let u := (1+d)/2
  have hu : 0 < u := by unfold u; positivity
  have he : x^2+y^2+u^2 = u := by unfold u; nlinarith only [hd2]
  let b := Real.sqrt u
  have hb : 0 < b := Real.sqrt_pos_of_pos hu
  have hb2 : b^2 = u := Real.sq_sqrt hu.le
  refine ⟨![x/b,y/b,b],?_,?_,?_⟩
  · change (x/b)^2 + (y/b)^2 + b^2 = 1
    rw [div_pow,div_pow,hb2]
    field_simp
    nlinarith only [he]
  · exact div_mul_cancel₀ x hb.ne'
  · exact div_mul_cancel₀ y hb.ne'

theorem realize (a b c d : ℝ) (h : c^2+d^2 ≤ 1/16) :
    ∃ z w : Vector ℝ, unit z ∧ unit w ∧ lead z ≠ 0 ∧
      ∀ t, quad (left t) z - quad (right t) w =
        lead z * (a + b*t + c*t^2 + d*t^3 + t^4) := by
  obtain ⟨z,hz,hne,hle,ha,hb⟩ := first_axis a b
  have hdisk : (lead z * c)^2 + (lead z * d)^2 ≤ 1/4 := by
    rw [mul_pow, mul_pow, ← mul_add]
    have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg (lead z))
    linarith
  obtain ⟨w,hw,hc,hd⟩ := second_axis _ _ hdisk
  refine ⟨z,w,hz,hw,hne,fun t => ?_⟩
  rw [gap,ha,hb,hc,hd]
  ring

theorem small (t : Fin 4 → ℝ) (ht : ∀ i, t i ∈ Ioo 0 (1/100)) :
    (t 0*t 1 + t 0*t 2 + t 0*t 3 + t 1*t 2 + t 1*t 3 + t 2*t 3)^2 +
      (-(t 0 + t 1 + t 2 + t 3))^2 ≤ 1/16 := by
  have h0 (i : Fin 4) : 0 ≤ t i := (ht i).1.le
  have h1 (i : Fin 4) : t i ≤ 1/100 := (ht i).2.le
  have hm (i j : Fin 4) : t i*t j ≤ (1/100)*(1/100) :=
    mul_le_mul (h1 i) (h1 j) (h0 _) (by norm_num)
  have hc : t 0*t 1 + t 0*t 2 + t 0*t 3 + t 1*t 2 + t 1*t 3 + t 2*t 3 ≤ 6/10000 := by
    linarith only [hm 0 1,hm 0 2,hm 0 3,hm 1 2,hm 1 3,hm 2 3]
  have hd : t 0+t 1+t 2+t 3 ≤ 4/100 := by linarith only [h1 0,h1 1,h1 2,h1 3]
  have h00 := h0 0
  have h01 := h0 1
  have h02 := h0 2
  have h03 := h0 3
  rw [neg_sq]
  exact (add_le_add (pow_le_pow_left₀ (by positivity) hc 2)
    (pow_le_pow_left₀ (by positivity) hd 2)).trans (by norm_num)

theorem prescribed_roots (t : Fin 4 → ℝ) (ht : ∀ i, t i ∈ Ioo 0 (1/100)) :
    ∃ z w : Vector ℝ, unit z ∧ unit w ∧ lead z ≠ 0 ∧
      ∀ s, quad (left s) z - quad (right s) w = lead z * ∏ i, (s - t i) := by
  let a := t 0*t 1*t 2*t 3
  let b := -(t 0*t 1*t 2 + t 0*t 1*t 3 + t 0*t 2*t 3 + t 1*t 2*t 3)
  obtain ⟨z,w,hz,hw,hne,h⟩ := realize a b _ _ (small t ht)
  refine ⟨z,w,hz,hw,hne,fun s => ?_⟩
  rw [h,Fin.prod_univ_four]
  unfold a b
  ring

theorem four_fail (t : Fin 4 → ℝ) (ht : ∀ i, t i ∈ Ioo 0 (1/100)) :
    ∃ z w : Vector ℝ, unit z ∧ unit w ∧
      ∀ i, quad (left (t i)) z = quad (right (t i)) w := by
  obtain ⟨z,w,hz,hw,_,h⟩ := prescribed_roots t ht
  refine ⟨z,w,hz,hw,fun i => sub_eq_zero.mp ?_⟩
  rw [h, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (t i)), mul_zero]

def difference (z w : Vector ℝ) : ℝ[X] :=
  C (z 0*z 2) * X^0 + C (z 1*z 2) * X^1 + C (w 0*w 2) * X^2 +
  C (w 1*w 2) * X^3 + C (lead z) * X^4

theorem eval_difference (z w : Vector ℝ) (t : ℝ) :
    (difference z w).eval t = quad (left t) z - quad (right t) w := by
  rw [gap]
  simp [difference]

theorem nonzero {z : Vector ℝ} (hz : unit z) (w : Vector ℝ) : difference z w ≠ 0 := by
  intro he
  have h0 := congrArg (fun p : ℝ[X] => p.coeff 0) he
  have h1 := congrArg (fun p : ℝ[X] => p.coeff 1) he
  have h4 := congrArg (fun p : ℝ[X] => p.coeff 4) he
  norm_num only [difference, coeff_add, coeff_C_mul_X_pow, coeff_zero] at h0 h1 h4
  norm_num at h0 h1 h4
  unfold unit at hz
  unfold lead at h4
  by_cases h : z 2 = 0
  · rw [h] at hz h4
    linarith
  · have hx : z 0 = 0 := h0.resolve_right h
    have hy : z 1 = 0 := h1.resolve_right h
    rw [hx, hy] at hz h4
    linarith

theorem degree_bound (z w : Vector ℝ) : (difference z w).natDegree ≤ 4 := by
  have aux (a : ℝ) (k : ℕ) (hk : k ≤ 4) : (C a * X^k).natDegree ≤ 4 :=
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow k).le.trans hk)
  exact natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le (aux _ 0 (by decide)) (aux _ 1 (by decide)))
        (aux _ 2 (by decide)))
      (aux _ 3 (by decide)))
    (aux _ 4 le_rfl)

theorem finite {z w : Vector ℝ} (hz : unit z) :
    {t | quad (left t) z = quad (right t) w}.Finite := by
  refine (finite_setOfPred_isRoot (nonzero hz w)).subset ?_
  intro t ht
  change (difference z w).eval t = 0
  rw [eval_difference,sub_eq_zero]
  exact ht

theorem five_work (t : Fin 5 → ℝ) (ht : Function.Injective t)
    (z w : Vector ℝ) (hz : unit z) :
    ∃ i, quad (left (t i)) z ≠ quad (right (t i)) w := by
  by_contra! h
  apply nonzero hz w
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht
  · intro i
    rw [eval_difference, h i, sub_self]
  · exact (degree_bound z w).trans_lt (by simp)


/-- A common positive factor on the sampling window preserves the
counterexample. It can be chosen smooth and flat at the crossing. -/
def scaled (q : ℝ) (Q : Coeff ℝ) : Coeff ℝ := fun i j => q * Q i j

theorem valid_scaled {Q : Coeff ℝ} (h : valid Q) (q : ℝ) : valid (scaled q Q) := by
  refine ⟨fun i j => congrArg (q * ·) (h.1 i j),?_⟩
  unfold scaled
  rw [← Finset.mul_sum, h.2, mul_zero]

theorem quad_scaled (q : ℝ) (Q : Coeff ℝ) (z : Vector ℝ) :
    quad (scaled q Q) z = q * quad Q z := by
  unfold quad scaled
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sharp (φ : ℝ → ℝ) (hp : ∀ t ∈ Ioo (0:ℝ) (1/100), 0 < φ t) :
    ∃ Q R : ℝ → Coeff ℝ,
      (∀ t, valid (Q t) ∧ valid (R t)) ∧
      (∀ z w, unit z → unit w →
        {t ∈ Ioo (0:ℝ) (1/100) | quad (Q t) z = quad (R t) w}.Finite) ∧
      (∀ t : Fin 4 → ℝ, (∀ i, t i ∈ Ioo 0 (1/100)) →
        ∃ z w, unit z ∧ unit w ∧ ∀ i, quad (Q (t i)) z = quad (R (t i)) w) ∧
      (∀ t : Fin 5 → ℝ, Function.Injective t → (∀ i, t i ∈ Ioo 0 (1/100)) →
        ∀ z w, unit z → unit w → ∃ i, quad (Q (t i)) z ≠ quad (R (t i)) w) := by
  refine ⟨(fun t => scaled (φ t) (left t)), (fun t => scaled (φ t) (right t)),
    fun t => ⟨valid_scaled (trace_free t).1 _,valid_scaled (trace_free t).2 _⟩,?_,?_,?_⟩
  · intro z w hz _
    refine (finite (w := w) hz).subset ?_
    rintro t ⟨ht,he⟩
    rw [quad_scaled,quad_scaled] at he
    exact mul_left_cancel₀ (hp _ ht).ne' he
  · intro t ht
    obtain ⟨z,w,hz,hw,he⟩ := four_fail t ht
    refine ⟨z,w,hz,hw,?_⟩
    intro i
    rw [quad_scaled,quad_scaled,he]
  · intro t hinj ht z w hz _
    obtain ⟨i,hi⟩ := five_work t hinj z w hz
    refine ⟨i,?_⟩
    rw [quad_scaled,quad_scaled]
    exact fun h => hi (mul_left_cancel₀ (hp _ (ht i)).ne' h)

#print axioms trace_free
#print axioms gap
#print axioms first_axis
#print axioms second_axis
#print axioms realize
#print axioms small
#print axioms prescribed_roots
#print axioms four_fail
#print axioms eval_difference
#print axioms nonzero
#print axioms degree_bound
#print axioms finite
#print axioms five_work
#print axioms valid_scaled
#print axioms quad_scaled
#print axioms sharp
end AxisSharp

end
end SharpPart

section ConversePart

/-!
# The sharp obstruction with both substitutions and known erasures

The two trace-free quadratic branches are fixed before the schedule
or the error budgets. Both possible transmissions agree with one common
record off the same erased slots and at most e substituted slots each.
-/
open AxisSamples Set
noncomputable section
namespace AxisSharp

def ambiguous (N e r : ℕ) (x y : ℕ → ℝ) : Prop :=
  ∃ (E B C : Finset ℕ) (v : ℕ → ℝ),
    E ⊆ Finset.range N ∧ B ⊆ Finset.range N ∧ C ⊆ Finset.range N ∧
    E.card ≤ r ∧ B.card ≤ e ∧ C.card ≤ e ∧
    (∀ l < N, l ∉ E → l ∉ B → v l = x l) ∧
    (∀ l < N, l ∉ E → l ∉ C → v l = y l)

theorem split_record {N e r : ℕ} (hn : N ≤ 4 + 2 * e + r)
    {x y : ℕ → ℝ} (h : ∀ l < N, l < 4 → x l = y l) :
    ambiguous N e r x y := by
  let E := Finset.Ico (4 + 2 * e) N
  let B := Finset.Ico (4 + e) (min N (4 + 2 * e))
  let C := Finset.Ico 4 (min N (4 + e))
  refine ⟨E, B, C, (fun l => if l < 4 + e then x l else y l),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2
  · intro l hl
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hl).2.trans_le (min_le_left _ _))
  · intro l hl
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hl).2.trans_le (min_le_left _ _))
  · unfold E
    rw [Nat.card_Ico]
    omega
  · unfold B
    rw [Nat.card_Ico]
    omega
  · unfold C
    rw [Nat.card_Ico]
    omega
  · intro l hl hE hB
    simp only [E, B, Finset.mem_Ico] at hE hB
    exact ite_eq_left (by omega)
  · intro l hl _ hC
    simp only [C, Finset.mem_Ico] at hC
    by_cases h' : l < 4 + e
    · exact (ite_eq_left h').trans (h l hl (by omega))
    · exact ite_eq_right h'

/-- Even repeated scheduled times are allowed. The equality set of each
fixed pair of axes is finite, so the ambiguity concerns distinct signals. -/
theorem converse (φ : ℝ → ℝ) (hp : ∀ t ∈ Ioo (0:ℝ) (1/100), 0 < φ t) :
    ∃ Q R : ℝ → Coeff ℝ,
      (∀ t, valid (Q t) ∧ valid (R t)) ∧
      (∀ z w, unit z → unit w →
        {t ∈ Ioo (0:ℝ) (1/100) | quad (Q t) z = quad (R t) w}.Finite) ∧
      ∀ N e r : ℕ, N ≤ 4 + 2 * e + r →
        ∀ t : ℕ → ℝ, (∀ l < N, t l ∈ Ioo 0 (1/100)) →
          ∃ z w, unit z ∧ unit w ∧
            ambiguous N e r (fun l => quad (Q (t l)) z) (fun l => quad (R (t l)) w) := by
  obtain ⟨Q,R,hvalid,hfin,hfour,_⟩ := sharp φ hp
  refine ⟨Q,R,hvalid,hfin,?_⟩
  intro N e r hn t ht
  let s (i : Fin 4) := if i.val < N then t i.val else (1/200:ℝ)
  have hs (i : Fin 4) : s i ∈ Ioo 0 (1/100) := by
    unfold s
    split
    · exact ht _ (by assumption)
    · norm_num [mem_Ioo]
  obtain ⟨z,w,hz,hw,h⟩ := hfour s hs
  refine ⟨z,w,hz,hw,split_record hn ?_⟩
  intro l hl h4
  simpa only [s,ite_eq_left hl] using h ⟨l,h4⟩

#print axioms split_record
#print axioms converse
end AxisSharp

end
end ConversePart
