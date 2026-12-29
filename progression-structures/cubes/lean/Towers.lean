import Mathlib.Tactic

/-! Algebra of the operator fields, the character twist, the table update
and the bounded denominators in the digit cube argument. -/
namespace CubeTower
open Finset

section Algebra
variable {R : Type*} [Monoid R]

/-- The two adjoint products obey the same transport when the scalar
character and its inverse are central. The proof allows V as the
middle term as well. -/
theorem transport (V W B C L M a b S : R) (hw : V * W = 1)
    (hc : ∀ r, r * b = b * r) (hab : a*b = 1)
    (hS : V * S = S * V)
    (hl : L = a * (W * B * V)) (hm : M = b * (W * C * V)) :
    L * S * M = W * (B * S * C) * V := by
  rw [hl,hm]
  calc
    _ = a * ((W * B * V * S) * b) * (W * C * V) := by simp only [mul_assoc]
    _ = (a * b) * (W * B) * (V * S) * (W * C * V) := by
      rw [hc (W * B * V * S)]
      simp only [mul_assoc]
    _ = _ := by rw [hab,hS]; simp only [one_mul,mul_assoc,← mul_assoc V W,hw]

/-- C stands for the adjoint of B, and W for the inverse of V. -/
theorem normal_square (V W B C : R) (hv : V*W=1)
    (hc : V*(C*B) = (C*B)*V) :
    (B*V*C)*(B*W*C) = (B*C)*(B*C) := by
  calc
    _ = B * ((V*(C*B))*W) * C := by simp only [mul_assoc]
    _ = _ := by rw [hc, mul_assoc (C*B) V, hv]; simp only [mul_one, mul_assoc]

theorem intertwining (V B C : R) (hc : V*(C*B) = (C*B)*V) :
    (B*V*C)*B = (B*C)*(B*V) := by
  calc
    _ = B * (V*(C*B)) := by simp only [mul_assoc]
    _ = _ := by rw [hc]; simp only [mul_assoc]

theorem laurent (V F B : R) (h : B*V=F*B) (n : ℕ) :
    B*V^n=F^n*B := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← mul_assoc,ih,mul_assoc,h,← mul_assoc,← pow_succ]

end Algebra

theorem cancel (b c u v : ℂ) (h : c*u=b*v)
    (hz : b=0 → u=0 ∧ v=0) : v = (if b=0 then 1 else c/b)*u := by
  split_ifs with h0
  · simp [(hz h0).1, (hz h0).2]
  · field_simp
    linear_combination -h

theorem eigen (a g w u v : ℂ) (ha : a ≠ 0)
    (h : v = a*w*u) : v/(g*a) = w*(u/g) := by
  rw [h,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  calc
    _ = a*a⁻¹*(w*(u*g⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha,one_mul]

theorem lift_eigen (a g x y : ℂ) (r : ℕ) (h : a^r=1)
    (he : x*a=g*y) : x^r=g^r*y^r := by
  have hh := congrArg (fun z : ℂ => z^r) he
  simpa only [mul_pow,h,mul_one] using hh

theorem top_contradiction (a b : ℂ) (ha : a * star a = 1)
    (hb : b * star b = 1) (h : a * star b = 0) : False := by
  rcases mul_eq_zero.mp h with h|h
  · simp [h] at ha
  · simp [h] at hb

section Digit
variable {I : Type*} [DecidableEq I] {A : Type*} [AddCommGroup A]

/-- A nested difference with the coordinates in Q changed. -/
def delta (f : Finset I → A) (Q : Finset I) : A :=
  ∑ U ∈ Q.powerset, ((-1:ℤ)^(Q.card-U.card)) • f U

theorem delta_insert (f : Finset I → A) (Q : Finset I) (i : I) (hi : i ∉ Q) :
    delta f (insert i Q) = delta (fun U => f (insert i U)) Q - delta f Q := by
  unfold delta
  rw [sum_powerset_insert hi, card_insert_of_notMem hi,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun U hU => ?_
  have hu : i ∉ U := fun hx => hi (mem_powerset.mp hU hx)
  have hle := card_le_card (mem_powerset.mp hU)
  rw [card_insert_of_notMem hu,show Q.card+1-U.card = Q.card-U.card+1 by omega,
      show Q.card+1-(U.card+1)=Q.card-U.card by omega,pow_succ,mul_neg_one,neg_smul]
  abel

theorem all_changes (S : Finset I) (f : Finset I → A) :
    ∑ Q ∈ S.powerset, delta f Q = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [delta]
  | @insert i S hi ih =>
    rw [sum_powerset_insert hi]
    have h : (∑ Q ∈ S.powerset, delta f (insert i Q)) =
        ∑ Q ∈ S.powerset, (delta (fun U => f (insert i U)) Q - delta f Q) := by
      exact sum_congr rfl fun Q hQ => delta_insert f Q i (fun hx => hi (mem_powerset.mp hQ hx))
    rw [h,sum_sub_distrib,ih,ih]
    abel

theorem update (S : Finset I) (f : Finset I → A) :
    ∑ Q ∈ S.powerset.erase ∅, delta f Q = f S - f ∅ := by
  rw [sum_erase_eq_sub (by simp : (∅ : Finset I) ∈ S.powerset),all_changes]
  simp [delta]

end Digit

/-- Taking powers of a bounded-order translation gains a factor of
the difference each time the order is multiplied in. -/
theorem torsion_power {R : Type*} [CommRing R] (T : R) (p r : ℕ) (h : T^p=1) :
    (T-1)^(r+1) ∣ (p:R)^r*(T-1) := by
  have h1 : T-1 ∣ (p:R) - ∑ i ∈ range p, T^i := by
    rw [show (p:R) = ∑ _i ∈ range p, (1:R) by simp,← sum_sub_distrib]
    exact dvd_sum fun i _ => by
      simpa only [one_pow, neg_sub] using dvd_neg.mpr (sub_dvd_pow_sub_pow T 1 i)
  obtain ⟨w,hw⟩ := h1
  have hh : (p:R)*(T-1) = (T-1)^2*w := by
    have hg := geom_sum_mul T p
    rw [h,sub_self] at hg
    linear_combination (T-1) * hw + hg
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨x*w,?_⟩
    calc
      _ = (p:R)*((p:R)^r*(T-1)) := by ring
      _ = ((p:R)*(T-1))*(T-1)^r*x := by rw [hx]; ring
      _ = _ := by rw [hh]; ring

end CubeTower
#print axioms CubeTower.transport
#print axioms CubeTower.normal_square
#print axioms CubeTower.intertwining
#print axioms CubeTower.laurent
#print axioms CubeTower.cancel
#print axioms CubeTower.eigen
#print axioms CubeTower.lift_eigen
#print axioms CubeTower.top_contradiction
#print axioms CubeTower.delta_insert
#print axioms CubeTower.all_changes
#print axioms CubeTower.update
#print axioms CubeTower.torsion_power
