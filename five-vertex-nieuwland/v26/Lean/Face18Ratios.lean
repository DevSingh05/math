import Face18Bound
/-! The normalized height factor and the two one-sided prices.
The extrema for the two projected offsets can occur at different shapes. -/
noncomputable section
namespace Five.Face18
open Real
open Tilt18 (data Span Data bound)
open Grid16 (Cell length2 trial)
set_option maxHeartbeats 5100000
set_option maxRecDepth 33000
variable {a h d e t x y z k w u v l r s : ℝ} {c : Cell} {i j : Fin 3}

def rates (c : Cell) (u v : ℝ) :=
  0≤u ∧ u≤1 ∧ 0≤v ∧
  u^2*(c.X.ceil2+c.Y.ceil2+c.T.floor2) ≤ c.T.floor2 ∧
  c.T.ceil2 ≤ v^2*(c.X.floor2+c.Y.floor2+c.T.ceil2)

lemma scale (f : c.contains a h d e t) (pt : 0<t) (r : rates c u v) :
    u≤t/√(length2 d e t) ∧ t/√(length2 d e t)≤v := by
  obtain ⟨_,_,X,Y,T⟩ := f
  obtain ⟨u0,u1,v0,l,b⟩ := r
  have ph : 0<length2 d e t := by unfold length2;positivity
  have pos : 0<t^2 := by positivity
  have x := Grid16.I.powers X
  have y := Grid16.I.powers Y
  have z := Grid16.I.powers T
  have le : 0≤d^2+e^2 := by positivity
  have ge : 0≤c.X.floor2+c.Y.floor2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have q : (t/√(length2 d e t))^2=t^2/length2 d e t := by rw [div_pow,sq_sqrt ph.le]
  constructor
  · by_cases sm : c.T.floor2=0
    · rw [sm,add_zero] at l
      rcases eq_or_lt_of_le (le.trans (add_le_add x.2 y.2)) with non|p
      · have h : d^2+e^2=0 := le_antisymm ((add_le_add x.2 y.2).trans_eq non.symm) le
        rw [length2,h,zero_add,Real.sqrt_sq pt.le,div_self pt.ne']
        exact u1
      have v := le_of_mul_le_mul_right (show u^2*(c.X.ceil2+c.Y.ceil2)≤0*(c.X.ceil2+c.Y.ceil2) by rw [zero_mul];exact l) p
      nlinarith only [v,show 0<t/√(length2 d e t) by positivity]
    apply le_of_sq_le_sq _ (by positivity)
    rw [q,le_div_iff₀ ph]
    have pos0 : 0<c.T.floor2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm sm)
    apply le_of_mul_le_mul_right _ pos0
    have aa : c.T.floor2*(d^2+e^2)≤t^2*(c.X.ceil2+c.Y.ceil2) :=
      mul_le_mul z.1 (add_le_add x.2 y.2) le pos.le
    unfold length2
    linarith only [mul_le_mul_of_nonneg_left aa (sq_nonneg u),mul_le_mul_of_nonneg_left l pos.le]
  apply le_of_sq_le_sq _ v0
  rw [q,div_le_iff₀ ph]
  apply le_of_mul_le_mul_right _ (pos.trans_le z.2)
  have ee := mul_le_mul z.2 (add_le_add x.1 y.1) ge (pos.trans_le z.2).le
  unfold length2
  linarith only [mul_le_mul_of_nonneg_left ee (sq_nonneg v),mul_le_mul_of_nonneg_left b pos.le]

def high (x u v : ℝ) := if x<0 then x*u else x*v

lemma estimate (y0 : 0≤y) (hy : u≤y ∧ y≤v) (e : x≤z) : x*y ≤ high z u v := by
  apply (mul_le_mul_of_nonneg_right e y0).trans
  unfold high
  split
  · exact mul_le_mul_of_nonpos_left hy.1 (by linarith)
  exact mul_le_mul_of_nonneg_left hy.2 (by linarith)

lemma diagonal {p q r a b : ℝ} (pl : p≤q) (el : r≤a)
    (g : max q p + min a r≤b ∧ min q p + max a r≤b) :
    q+r≤b ∧ p+a≤b := by
  simpa only [max_eq_left pl,min_eq_right pl,max_eq_left el,min_eq_right el] using g

lemma pairing {p q r a b : ℝ}
    (g : max q p + min a r≤b ∧ min q p + max a r≤b) :
    (q+r≤b ∧ p+a≤b) ∨ (q+a≤b ∧ p+r≤b) := by
  rcases le_total p q with l|l <;> rcases le_total r a with e|e
  · exact Or.inl (diagonal l e g)
  · right;simpa only [max_eq_left l,min_eq_right l,max_eq_right e,min_eq_left e] using g
  · right
    rw [max_eq_right l,min_eq_left l,max_eq_left e,min_eq_right e] at g
    exact g.symm
  left
  rw [max_eq_right l,min_eq_left l,max_eq_right e,min_eq_left e] at g
  exact g.symm

lemma vertical {m M T C : ℝ} (hm : m≤M) (hT : 0<T) (ht : t^2≤T) (hz : 0≤C)
    (cond : s^2*x*T≤m*T+C) (u : x≥y) (v : C≤z^2) :
    s^2*y*t^2≤M*t^2+z^2 := by
  apply le_of_mul_le_mul_right _ hT
  linarith only [mul_le_mul_of_nonneg_left cond (sq_nonneg t),
    mul_le_mul_of_nonneg_right hm (mul_nonneg hT.le (sq_nonneg t)),
    mul_le_mul_of_nonneg_left u (mul_nonneg (mul_nonneg (sq_nonneg s) hT.le) (sq_nonneg t)),
    mul_le_mul_of_nonneg_left ht hz,mul_le_mul_of_nonneg_right v hT.le]
#print axioms scale
#print axioms pairing
#print axioms vertical
end Five.Face18
