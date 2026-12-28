import Weighted
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The thirty inequalities for the endpoint distance comparison

Here d holds the corrections A, E or D₃ according to the residue class,
before multiplication by the coefficient for that class. The two signed
products z₁ and z₂ use the same lag. For t = 3, 9, 27, 81 the variable q t
is the mean capped distance of the sum at the preceding ternary split.
Each charged fork has already used subadditivity to reduce its positive
term to a multiple of q t. The four q terms cancel exactly.

T is a common scale and E is an additive error for each inequality.
All three families v, d, q and both products may take arbitrary real values.
-/
namespace ChargeWeights
noncomputable section
open Weighted (q3)

/-- Coefficients of the merged fork at index one. -/
def lam₁ : ℝ := 5174725333701899/2642202938257615
def rho₁ : ℝ := 2940012705960000/528440587651523
def e : ℝ := 34/26275
def r : ℝ := 179519805333000/5174725333701899

/-- Fractions of the original correction in rows B at 2 and at 6,18,54,162. -/
def u₂ : ℝ := 4452818482728/4938805429465
def u₆ : ℝ := 386920/425817

/-- Data common to the four charged forks. Here s is t times the
    multiplier of the row times its parent coefficient. -/
def lam : ℝ := 22334183/8952363
def rho : ℝ := 9/5
def kappa : ℝ := 189/1000
def s : ℝ := 80571267/400000000
def p : ℝ := 2108000/8952363

theorem rates :
    (0 < e ∧ e < 1) ∧ (0 < r ∧ r < 1) ∧
    (0 < u₂ ∧ u₂ ≤ 1) ∧ (0 < u₆ ∧ u₆ ≤ 1) ∧
    4*e*(1331/1000) + (1331/1000)/200 < 1399/100000 ∧
    ((99665:ℝ)/100000)/(1331/1000) < 3/4 ∧ 4*r + 1/200 < 1 ∧
    89/1000 ≤ s ∧ 0 < p ∧ p < 1 ∧ s*p = 4743/100000 := by
  norm_num [e, r, u₂, u₆, s, p]

def center (w δ : ℝ) : ℝ :=
  ((1+w)*q3 - 2/3 - δ*(1-q3)/q3)/(2*(w+1/3))

def ternary (w δ : ℝ) : ℝ :=
  (4/3)*(2/3 + (w+1/3)*(center w δ)^2)

/-- The same centre equalizes the two endpoint costs. -/
theorem endpoint {w : ℝ} (hw : 1 ≤ w) (δ : ℝ) :
    4/3*(2/3 - 2/3*q3*(1-q3) - δ*(1-q3) + (w+1/3)*(q3-center w δ)^2) =
      ternary w δ := by
  have h : 0 < w+1/3 := by linarith
  unfold ternary center q3
  field_simp
  ring

def admissible (w δ : ℝ) : Prop :=
  1 ≤ w ∧ 0 < δ ∧ 0 ≤ center w δ ∧ center w δ ≤ q3

def w1 : ℝ := 3024000000/327828733
def δ1 : ℝ := 15227969463/163914366500
def w3 : ℝ := 39600000/36247637
def δ3 : ℝ := 1691996607/18123818500
def w9 : ℝ := 399600000/325828733
def δ9 : ℝ := 15227969463/162914366500
def w27 : ℝ := 410400000/341028733
def δ27 : ℝ := 15227969463/170514366500

theorem ternary_data :
    admissible w1 δ1 ∧ admissible w3 δ3 ∧
    admissible w9 δ9 ∧ admissible w27 δ27 := by
  norm_num [admissible, center, q3, w1, δ1, w3, δ3, w9, δ9, w27, δ27]

/-- The weight attached to each variance is W(t)/t. Corrections are
    written before division by t, as in the weighted multipliers. -/
def grouped (v d : ℕ → ℝ) (z₁ z₂ : ℝ) : ℝ :=
  (1/3)*(
    (1331/1000*v 1 + d 1 + 136/100000*z₁) +
    (758/1000*(v 2 + 21/1000*d 2) + 2567/100000*z₂)/2 +
    (1054/1000*v 3 + d 3)/3 +
    958/1000*v 4/4 +
    569/1000*(v 6 + 17/1000*d 6)/6 +
    958/1000*v 8/8 +
    (1054/1000*v 9 + d 9)/9 +
    567/1000*v 12/12 +
    958/1000*v 16/16 +
    569/1000*(v 18 + 17/1000*d 18)/18 +
    567/1000*v 24/24 +
    (1054/1000*v 27 + d 27)/27 +
    958/1000*v 32/32 +
    567/1000*v 36/36 +
    567/1000*v 48/48 +
    569/1000*(v 54 + 17/1000*d 54)/54 +
    958/1000*v 64/64 +
    567/1000*v 72/72 +
    (1054/1000*v 81 + d 81)/81 +
    567/1000*v 96/96 +
    567/1000*v 108/108 +
    567/1000*v 144/144 +
    569/1000*(v 162 + 17/1000*d 162)/162 +
    567/1000*v 192/192 +
    567/1000*v 216/216 +
    567/1000*v 288/288 +
    567/1000*v 324/324 +
    567/1000*v 432/432 +
    567/1000*v 576/576 +
    567/1000*v 648/648 +
    567/1000*v 864/864 +
    567/1000*v 1296/1296 +
    567/1000*v 1728/1728 +
    567/1000*v 2592/2592 +
    567/1000*v 5184/5184)

theorem mass :
    grouped (fun _ => 1) (fun _ => 0) 0 0 + 76091/7776000 = 1 := by
  norm_num [grouped]

structure Rows (v d q : ℕ → ℝ) (z₁ z₂ T E : ℝ) : Prop where
  root : v 4 + lam₁*(v 2 + r*z₂) + rho₁*(v 1 + d 1/(1331/1000) + e*z₁) ≤
    7705316/1000000*T + E
  fork3 : v 12 + lam*v 6 + rho*(v 3 + d 3/s) + 16*rho*kappa/6*q 3 ≤
    4386301/1000000*T + E
  split1 : v 3 + w1/9*(v 1 + d 1/(1331/1000)) - 4/3*δ1*q 3 ≤ ternary w1 δ1*T + E
  fork9 : v 36 + lam*v 18 + rho*(v 9 + d 9/s) + 16*rho*kappa/6*q 9 ≤
    4386301/1000000*T + E
  split3 : v 9 + w3/9*v 3 - 4/3*δ3*q 9 ≤ ternary w3 δ3*T + E
  fork27 : v 108 + lam*v 54 + rho*(v 27 + d 27/s) + 16*rho*kappa/6*q 27 ≤
    4386301/1000000*T + E
  split9 : v 27 + w9/9*v 9 - 4/3*δ9*q 27 ≤ ternary w9 δ9*T + E
  fork81 : v 324 + lam*v 162 + rho*(v 81 + d 81/s) + 16*rho*kappa/6*q 81 ≤
    4386301/1000000*T + E
  split27 : v 81 + w27/9*v 27 - 4/3*δ27*q 81 ≤ ternary w27 δ27*T + E
  A2 : v 8 + 3/5*v 4 + 3/25*v 2 ≤ 1347424/1000000*T + E
  B2 : v 8 + 1/2*v 4 + 1/10*(v 2 + u₂*d 2) ≤ 1254273/1000000*T + E
  A4 : v 16 + 3/5*v 8 + 3/25*v 4 ≤ 1347424/1000000*T + E
  B6 : v 24 + 1/2*v 12 + 1/10*(v 6 + u₆*d 6) ≤ 1254273/1000000*T + E
  A8 : v 32 + 3/5*v 16 + 3/25*v 8 ≤ 1347424/1000000*T + E
  A12 : v 48 + 3/5*v 24 + 3/25*v 12 ≤ 1347424/1000000*T + E
  A16 : v 64 + 3/5*v 32 + 3/25*v 16 ≤ 1347424/1000000*T + E
  B18 : v 72 + 1/2*v 36 + 1/10*(v 18 + u₆*d 18) ≤ 1254273/1000000*T + E
  A24 : v 96 + 3/5*v 48 + 3/25*v 24 ≤ 1347424/1000000*T + E
  A36 : v 144 + 3/5*v 72 + 3/25*v 36 ≤ 1347424/1000000*T + E
  A48 : v 192 + 3/5*v 96 + 3/25*v 48 ≤ 1347424/1000000*T + E
  B54 : v 216 + 1/2*v 108 + 1/10*(v 54 + u₆*d 54) ≤ 1254273/1000000*T + E
  A72 : v 288 + 3/5*v 144 + 3/25*v 72 ≤ 1347424/1000000*T + E
  A108 : v 432 + 3/5*v 216 + 3/25*v 108 ≤ 1347424/1000000*T + E
  A144 : v 576 + 3/5*v 288 + 3/25*v 144 ≤ 1347424/1000000*T + E
  B162 : v 648 + 1/2*v 324 + 1/10*(v 162 + u₆*d 162) ≤ 1254273/1000000*T + E
  A216 : v 864 + 3/5*v 432 + 3/25*v 216 ≤ 1347424/1000000*T + E
  A324 : v 1296 + 3/5*v 648 + 3/25*v 324 ≤ 1347424/1000000*T + E
  A432 : v 1728 + 3/5*v 864 + 3/25*v 432 ≤ 1347424/1000000*T + E
  A648 : v 2592 + 3/5*v 1296 + 3/25*v 648 ≤ 1347424/1000000*T + E
  A1296 : v 5184 + 3/5*v 2592 + 3/25*v 1296 ≤ 1347424/1000000*T + E

set_option maxHeartbeats 16000000 in
/-- Combining the thirty rows also bounds the total coefficient of E by one. -/
theorem assemble {v d q : ℕ → ℝ} {z₁ z₂ T E : ℝ}
    (h : Rows v d q z₁ z₂ T E) (hT : 0 ≤ T) (hE : 0 ≤ E) :
    grouped v d z₁ z₂ + 76091/7776000*(T+E) ≤ 878827/1000000*T + E := by
  cases h
  norm_num [grouped, lam₁, rho₁, e, r, lam, rho, kappa, s, u₂, u₆, ternary,
    center, q3, w1, δ1, w3, δ3, w9, δ9, w27, δ27] at *
  linarith

theorem upper {v d q : ℕ → ℝ} {z₁ z₂ T E : ℝ}
    (h : Rows v d q z₁ z₂ T E) (hT : 0 ≤ T) (hE : 0 ≤ E) (hε : E ≤ T/1000000) :
    grouped v d z₁ z₂ + 76091/7776000*(T+E) ≤ 878828/1000000*T := by
  linarith only [assemble h hT hE, hε]

theorem exact_margin :
    (6848:ℝ)/1000*(29999/30000)*(99999/100000)/(2*(987/100)) -
    (12565/10000)^2*(878828/1000000)/4 = 30381500493/1316000000000000 := by
  norm_num

theorem margin :
    (6848:ℝ)/1000*(29999/30000)*(99999/100000)/(2*Real.pi^2) >
    (12565/10000)^2*(878828/1000000)/4 + 23/1000000 := by
  have hp : Real.pi^2 < 987/100 := by nlinarith [Real.pi_pos, Real.pi_lt_d20]
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [hp]

theorem crude :
    (8:ℝ)*(12565/10000)^2 < 13*(99999/100000) := by norm_num

end
end ChargeWeights
