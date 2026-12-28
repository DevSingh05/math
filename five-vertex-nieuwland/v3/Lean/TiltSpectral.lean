import TiltBounds
noncomputable section
namespace Five.Tilt
open Tetra Real
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 8200

lemma cross_term {A B d : ℝ} (a : |A| ≤ 2) (b : |B| ≤ d) (x y : ℝ) :
    -4*d * |x*y| ≤ 2*A*x*(B*y) := by
  have z := mul_le_mul_of_nonneg_right (mul_le_mul a b (abs_nonneg B) (by norm_num)) (abs_nonneg (x*y))
  have e := neg_abs_le (A*B*(x*y))
  rw [abs_mul (A*B),abs_mul A] at e
  linarith only [z,e]

lemma small_cross {A B d : ℝ} (a : |A| ≤ 1) (b : |B| ≤ d) (x y : ℝ) :
    -2*d * |x*y| ≤ 2*A*x*(B*y) := by
  have z := mul_le_mul_of_nonneg_right (mul_le_mul a b (abs_nonneg B) (by norm_num)) (abs_nonneg (x*y))
  have e := neg_abs_le (A*B*(x*y))
  rw [abs_mul (A*B),abs_mul A] at e
  linarith only [z,e]

theorem comparison {t k d g e : ℝ} (x y : ℝ)
    (h : x≠0 ∨ y≠0) (g0 : 0<g) (e0 : 0<e)
    (p : t ≤ 1+g/2) (q : t ≤ (1+k)*(1-e)) (r : d ≤ e/8) (k0 : 0 ≤ k) :
    t*((1+k)*x^2+y^2) < (1+k)*((1+g)*x^2+(1-2*d-e/2)*y^2) := by
  have f : t < 1+g := by linarith
  have u : t < (1+k)*(1-2*d-e/2) := by
    apply lt_of_le_of_lt q
    apply mul_lt_mul_of_pos_left _ (by positivity)
    linarith
  rcases h with a|b
  · linarith only [mul_lt_mul_of_pos_right f (show 0 < (1+k)*x^2 by positivity),
      mul_le_mul_of_nonneg_right u.le (sq_nonneg y)]
  · linarith only [mul_le_mul_of_nonneg_right f.le (show 0 ≤ (1+k)*x^2 by positivity),
      mul_lt_mul_of_pos_right u (sq_pos_of_ne_zero b)]

variable {P : Solid} {I : Finset Vertex} {c w z : Space} {a b m e γ L H : ℝ}

lemma young (r : Regular P I c a b m e) (x y : ℝ) :
    6*tiny a b m*|x*y| ≤ tip m*x^2 + (0.8 * slack a b)/2*y^2 := by
  have gp := tip_pos r
  have u : 18*(tiny a b m)^2 ≤ tip m*(0.8*slack a b) := by
    unfold tiny
    have t := congrArg (fun x : ℝ => x * slack a b) (tip_eq r)
    linarith only [t,mul_pos gp (spos r)]
  rw [abs_mul]
  apply le_of_mul_le_mul_left _ gp
  have f := sq_nonneg (tip m*|x| - 3*tiny a b m*|y|)
  rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at f
  linarith only [f,mul_le_mul_of_nonneg_right u (sq_nonneg y)]

lemma spare (r : Regular P I c a b m e) :
    target^2 ≤ (1+norm2 a b)*(1-0.8*slack a b) := by
  have k := kpos r
  have q : slack a b * (1+norm2 a b)=norm2 a b := div_mul_cancel₀ _ (by positivity)
  have l : slack a b ≤ norm2 a b := by
    linarith only [q,mul_pos k (spos r)]
  linarith only [q,l,k,target_bound r,eta r]

lemma spectral (r : Regular P I c a b m e) (p : Chord P I a b m γ w z L H)
    (x y : ℝ) (h : x≠0 ∨ y≠0) :
    target^2 * ((1+norm2 a b)*x^2+y^2) <
      (1+norm2 a b)*(((1+tip m)*x-step m γ H*γ*L*y)^2+
        (step m γ H*H*x+(1-(step m γ H*L+tip m))*y)^2) := by
  have s := scale r p
  let g := tip m
  let B := -(step m γ H*γ*L)
  let C := step m γ H*H
  let D := 1-(step m γ H*L+g)
  have gp : 0 < g := (tip_pos r)
  have j := smax r
  have a1 : |1+g| ≤ 2 := by
    rw [abs_of_pos (by positivity)];linarith only [eta r,j,show g=tip m from rfl]
  have b1 : |B| ≤ tiny a b m := by rw [show B = _ from rfl,abs_neg];exact s.small
  have d1 : |D| ≤ 1 := by
    rw [abs_le]
    have q : 0 ≤ L := by linarith only [p.len,norm_nonneg (X a b)]
    have m1 := mul_nonneg s.positive.le q
    change -(1:ℝ) ≤ 1-(step m γ H*L+tip m) ∧ 1-(step m γ H*L+tip m) ≤ 1
    constructor <;> linarith only [s.shrunk,j,m1,(tip_pos r)]
  have cross1 := cross_term a1 b1 x y
  have cross2 := small_cross d1 s.cross y x
  rw [mul_comm y x] at cross2
  have lo : (1+g)^2*x^2 ≥ (1+2*g)*x^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg x)
  have hi : D^2*y^2 ≥ (1-2*(slack a b/10))*y^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg y)
    unfold D g
    linarith only [sq_nonneg (step m γ H*L+tip m),s.shrunk]
  have small := young r x y
  have kp : 0 ≤ norm2 a b := by unfold norm2;positivity
  have hb := target_bound r
  have hc := spare r
  have e0 : 0 < 0.8*slack a b := by have := spos r;positivity
  have u : slack a b/10 ≤ 0.8*slack a b/8 := by linarith
  generalize target^2 = T at hb hc ⊢
  have init := comparison x y h (tip_pos r) e0 hb hc u kp
  refine lt_of_lt_of_le init ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (1+g)*x^2+(1-2*(slack a b/10)-(0.8*slack a b)/2)*y^2 ≤
    ((1+g)*x- (step m γ H*γ*L)*y)^2+(C*x+D*y)^2
  change 6*tiny a b m*|x*y| ≤ g*x^2+(0.8*slack a b)/2*y^2 at small
  have j1 := sq_nonneg (B*y)
  have j2 := sq_nonneg (C*x)
  unfold B at cross1 j1
  unfold C at j2 ⊢
  linarith only [j1,j2,cross1,cross2,lo,hi,small]

end Five.Tilt
