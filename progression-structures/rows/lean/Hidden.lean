import Mathlib.Tactic

/-! Finite steps for the information and sampling bounds.
Spectral decompositions and passages to limits are external inputs. -/
namespace HiddenRows
open Finset

theorem shift_residue (d j a : ℕ) :
    (a + (d+1)*j) % d = (a+j) % d := by
  rw [Nat.add_mul, one_mul, ← Nat.add_assoc]
  rw [show a+d*j+j = a+j+d*j by omega, Nat.add_mul_mod_self_left]

theorem distinct_speed {u v : ℝ} {d e : ℕ} (hu : Irrational u) (h : u = v)
    (hd : (d:ℝ)*u - e*v ∈ Set.range ((↑) : ℚ → ℝ)) : d = e := by
  subst v
  obtain ⟨q,hq⟩ := hd
  by_contra hn
  have hv : (d:ℝ) - e ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  apply hu
  refine ⟨q / ((d:ℚ)-e), ?_⟩
  push_cast
  rw [div_eq_iff hv,hq]
  ring

variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z]

/-- Scaled purity of a block diagonal matrix, from the individual purities. -/
theorem direct {D B : ℝ} (d t : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hb : ∀ i, d i ≤ 2*D) (hB : 0 < B) (ht : ∀ i, 0 ≤ t i) :
    ∑ i, (d i/B)^2 * t i ≤ (2*D/B)^2 * ∑ i, t i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have a := hd i
  have b := ht i
  gcongr with _
  exact hb i

/-- Cost of discarding the high eigenvalues. -/
theorem discard (p : I → ℝ) {K : ℝ}
    (h : ∀ i, 0 ≤ p i) :
    K * ∑ i, (if K < p i then p i else 0) ≤ ∑ i, p i ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with hi
  · simpa only [pow_two] using mul_le_mul_of_nonneg_right hi.le (h i)
  · rw [mul_zero]; positivity

theorem cutoff {η θ b P : ℝ} (he : 0 < η) (ht : 0 < θ)
    (hb : 0 < b) (hp : 0 < P) :
    b*P / (32*b*P/(η*θ^2)) = η*θ^2/32 := by
  field_simp

theorem markov {p x y θ η : ℝ} (ht : 0 < θ)
    (hx : x ≤ η*θ^2/32) (hy : y ≤ η*θ^2/32)
    (h : p*(θ/2)^2 ≤ 2*(x+y)) : p ≤ η/2 := by
  apply le_of_mul_le_mul_right _ (show 0 < θ^2 by positivity)
  linarith only [h,hx,hy]

theorem measurable_cut (w p : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∑ i, (if p i < 1/2 then w i else 0) ≤ 2 * ∑ i, w i*(1-p i) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with hi
  · nlinarith [mul_le_mul_of_nonneg_left hi.le (hw i)]
  · exact mul_nonneg (by norm_num) (mul_nonneg (hw i) (sub_nonneg.mpr (hp i).2))

theorem retained (w p : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hp : ∀ i, 0 ≤ p i) :
    ∑ i, (if 1/2 ≤ p i then w i else 0) ≤ 2 * ∑ i, w i*p i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with hi
  · nlinarith [mul_le_mul_of_nonneg_left hi (hw i)]
  · exact mul_nonneg (by norm_num) (mul_nonneg (hw i) (hp i))

/-- Agreement indicator for a pair of signs. -/
theorem match_sign {x y : ℝ} (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) :
    (if x=y then (1:ℝ) else 0) = (1+x*y)/2 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num

/-- An overlap bounds the collision probability of a product. -/
theorem collision_bound {u θ : ℝ} (h : |u| ≤ θ) (L k : ℕ) :
    ((1+u^L)/2)^k ≤ ((1+θ^L)/2)^k := by
  calc
    _ ≤ |((1+u^L)/2)^k| := le_abs_self _
    _ ≤ _ := by
      rw [abs_pow,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have le : |1+u^L| ≤ 1+θ^L := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one,abs_pow]
        gcongr
      gcongr

/-- Contribution at one message and a fixed second input. -/
theorem split_pair (v c : I → ℝ) (bad : I → Prop) [DecidablePred bad]
    {K p q : ℝ} (hv : ∀ i, 0 ≤ v i) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hc : ∀ i, c i ≤ 1) (hg : ∀ i, ¬bad i → c i ≤ q)
    (hs : p * ∑ i, (if bad i then v i else 0) ≤ K) :
    p * ∑ i, v i * c i ≤ q * p * (∑ i, v i) + K := by
  refine le_trans ?_ (add_le_add (le_refl _) hs)
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := hv i
  split_ifs with hi
  · have a := mul_le_mul_of_nonneg_left (hc i) (mul_nonneg hp h)
    have b := mul_nonneg (mul_nonneg hq hp) h
    linarith only [a,b]
  · have a := mul_le_mul_of_nonneg_left (hg i hi) (mul_nonneg hp h)
    linarith only [a]

/-- Summing the pair bound over both inputs. -/
theorem collision (v : I → ℝ) (c : I → I → ℝ) (bad : I → I → Prop)
    [∀ i, DecidablePred (bad i)] {K p q : ℝ} (hv : ∀ i, 0 ≤ v i)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hK : 0 ≤ K) (h : ∑ i, v i ≤ 1)
    (hc : ∀ i j, c i j ≤ 1) (hg : ∀ i j, ¬bad i j → c i j ≤ q)
    (hs : ∀ i, p * ∑ j, (if bad i j then v j else 0) ≤ K) :
    p * ∑ i, v i * (∑ j, v j*c i j) ≤ q*p*(∑ i, v i)^2 + K := by
  calc
    _ ≤ ∑ i, v i * (q*p*(∑ j, v j) + K) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (split_pair v (c i) (bad i) hv hp hq (hc i) (hg i) (hs i)) (hv i)
    _ ≤ _ := by
      rw [← sum_mul]
      nlinarith only [mul_le_mul_of_nonneg_right h hK]

/-- Sum the deficit over the messages without a minimum probability
hypothesis. The number A is the size of the output cube. -/
theorem pay_messages (p m c : Z → ℝ) {A q K : ℝ}
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hm : ∀ i, 0 ≤ m i ∧ m i ≤ 1)
    (ha : 0 ≤ A) (hq : 1 ≤ A*q)
    (h : ∀ z, p z * c z ≤ q*p z*(m z)^2 + K) :
    ∑ z, p z * (A*c z - (m z)^2) ≤ A*q-1+A*(Fintype.card Z)*K := by
  calc
    _ ≤ ∑ z, ((A*q-1)*p z + A*K) := by
      apply sum_le_sum
      intro z _
      have h1 := mul_le_mul_of_nonneg_left (h z) ha
      have h2 : 0 ≤ (A*q-1)*p z := mul_nonneg (sub_nonneg.mpr hq) (hp z)
      have h3 : (m z)^2 ≤ 1 := by nlinarith [(hm z).1,(hm z).2]
      have h4 := mul_le_mul_of_nonneg_left h3 h2
      linarith only [h1,h4]
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,total,sum_const,card_univ,nsmul_eq_mul]
      ring

theorem square_loss (p : I → ℝ) {m : ℝ} (total : ∑ i, p i = m)
    (h : 0 < Fintype.card I) :
    (Fintype.card I:ℝ) * ∑ i, (p i-m/Fintype.card I)^2 =
      (Fintype.card I:ℝ)*(∑ i, (p i)^2) - m^2 := by
  have hi : (Fintype.card I:ℝ) ≠ 0 := by positivity
  simp_rw [sub_sq]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,total,sum_const,
    card_univ,nsmul_eq_mul]
  field_simp
  ring

/-- A loss when using the normalized subprobability. All logs are natural. -/
theorem entropy_loss {c a x : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hx : 0 ≤ x) (h1 : x ≤ 1) :
    x * Real.log (a*c) ≤ Real.log (1+a*c) := by
  by_cases h : 0 ≤ Real.log (a*c)
  · apply le_trans (mul_le_of_le_one_left h h1)
    exact Real.log_le_log (by positivity) (by linarith)
  · apply le_trans (mul_nonpos_of_nonneg_of_nonpos hx (le_of_not_ge h))
    exact Real.log_nonneg (by nlinarith)

section Subsets
variable [DecidableEq J]

def oddColumns (A : I → Finset J) (s : Finset I) : Finset J :=
  univ.filter fun j => ¬Even (s.filter fun i => j ∈ A i).card

omit [Fintype I] in
theorem column_product (A : I → Finset J) (s : Finset I) (x : J → ℝ)
    (hx : ∀ j, x j = 1 ∨ x j = -1) :
    (∏ i ∈ s, ∏ j ∈ A i, x j) = ∏ j ∈ oddColumns A s, x j := by
  have expand (i : I) : (∏ j ∈ A i, x j) = ∏ j, if j ∈ A i then x j else 1 := by
    rw [← prod_filter]
    simp
  simp_rw [expand]
  rw [prod_comm,oddColumns,prod_filter]
  apply prod_congr rfl
  intro j _
  rw [← prod_filter,prod_const]
  rcases hx j with h|h
  · simp [h]
  · rw [h,neg_one_pow_eq_ite]
    split_ifs <;> rfl

omit [Fintype J] in
theorem row_sign (x : J → ℝ) (hx : ∀ j, x j = 1 ∨ x j = -1) (s : Finset J) :
    (∏ j ∈ s, x j) = 1 ∨ (∏ j ∈ s, x j) = -1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    rcases hx a with h | h <;> rcases ih with t|t <;> simp [h,t]

theorem expand_agreement (A : I → Finset J) (x : J → ℝ)
    (hx : ∀ j, x j = 1 ∨ x j = -1) :
    (∏ i, if (∏ j ∈ A i, x j) = 1 then (1:ℝ) else 0) =
    (∑ s ∈ (univ : Finset I).powerset, ∏ j ∈ oddColumns A s, x j) / 2^Fintype.card I := by
  have single (i : I) : (if (∏ j ∈ A i, x j) = 1 then (1:ℝ) else 0) =
      (1+(∏ j ∈ A i, x j))/2 := by
    rcases row_sign x hx (A i) with h|h <;> norm_num [h]
  simp_rw [single]
  rw [prod_div_distrib,prod_const,card_univ,prod_one_add]
  simp_rw [column_product A _ x hx]

theorem expected_collision (A : I → Finset J) (x : Z → J → ℝ)
    (w : Z → ℝ) (u : ℝ) (hx : ∀ z j, x z j = 1 ∨ x z j = -1)
    (independent : ∀ s : Finset J, ∑ z, w z * (∏ j ∈ s, x z j) = u^s.card) :
    (∑ z, w z * (∏ i, if (∏ j ∈ A i, x z j) = 1 then (1:ℝ) else 0)) =
    (∑ s ∈ (univ : Finset I).powerset, u^(oddColumns A s).card) / 2^Fintype.card I := by
  simp_rw [fun z => expand_agreement A (x z) (hx z),← mul_div_assoc, mul_sum]
  rw [← sum_div, sum_comm]
  simp_rw [independent]
end Subsets

#print axioms column_product
#print axioms row_sign
#print axioms expand_agreement
#print axioms expected_collision
#print axioms pay_messages
#print axioms square_loss
#print axioms entropy_loss
#print axioms shift_residue
#print axioms distinct_speed
#print axioms direct
#print axioms discard
#print axioms cutoff
#print axioms markov
#print axioms measurable_cut
#print axioms retained
#print axioms match_sign
#print axioms collision_bound
#print axioms split_pair
#print axioms collision
end HiddenRows
