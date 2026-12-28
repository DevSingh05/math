import SwivelChoice
noncomputable section
namespace Five.Swivel
open Real
set_option maxHeartbeats 2500000

def weight (p q : ℝ) := √(1+p^2+q^2)
lemma weight_eq (p q : ℝ) : (weight p q)^2 = 1+p^2+q^2 := sq_sqrt (by positivity)
lemma weight_lo (p q : ℝ) : 1 ≤ weight p q := le_sqrt_of_sq_le (by nlinarith)
lemma weight_pos (p q : ℝ) : 0 < weight p q := zero_lt_one.trans_le (weight_lo p q)
lemma weight_symm (p q : ℝ) : weight p q = weight q p := by
  unfold weight;rw [show 1+p^2+q^2=1+q^2+p^2 by ring]

namespace Axes

lemma estimate_sq {x y z : ℝ} (h : |x-y| ≤ z) :
    x^2 ≤ 1.1*y^2 + 11*z^2 := by
  have q := sq_le_sq.mpr (h.trans (le_abs_self _))
  linarith only [q,sq_nonneg (10*(x-y)-y)]

lemma rate {m p q a b y x : ℝ} (pm : 0 < m) (sm : m ≤ 1/10^6)
    (pa : |a-p| ≤ 5*(weight p q*m)/8) (pb : |b-q| ≤ 5*(weight p q*m)/8)
    (ac : |a| = |p|+5*(weight p q*m)/8)
    (h : weight p q*m/(80 * |a|) * |x| ≤ |y|) :
    (m/90)^2 * (1+a^2+b^2) * x^2 ≤ (a^2+b^2)*y^2 := by
  have pos := weight_pos p q
  have ap : 0 < |a| := by linarith only [ac,abs_nonneg p,mul_pos pos pm]
  have s2 : m^2 ≤ (1/10^6:ℝ)^2 := by nlinarith only [pm,sm]
  have q3 : 1+a^2+b^2 ≤ 1.2*(weight p q)^2 := by
    linarith only [estimate_sq pa,estimate_sq pb,weight_eq p q,
      mul_le_mul_of_nonneg_left s2 (sq_nonneg (weight p q)),sq_nonneg (weight p q)]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  have g := pow_le_pow_left₀ (show 0 ≤ weight p q*m * |x| by positivity) h 2
  rw [mul_pow,mul_pow,mul_pow,mul_pow,sq_abs,sq_abs,sq_abs] at g
  have step := mul_le_mul_of_nonneg_left q3
    (show 0 ≤ m^2*x^2 by positivity)
  linarith only [g,step,mul_nonneg (sq_nonneg b) (sq_nonneg y),
    mul_nonneg (sq_nonneg (weight p q)) (mul_nonneg (sq_nonneg m) (sq_nonneg x))]

def squared (m a b X Y : ℝ) : Prop :=
  (m/90)^2*(1+a^2+b^2)*(a*Y-b*X)^2 ≤ (a^2+b^2)*(a*X+b*Y)^2 ∧
  (m/90)^2*(1+a^2+b^2)*(a*X+b*Y)^2 ≤ (a^2+b^2)*(a*Y-b*X)^2

lemma ordered {p q m : ℝ} (pm : 0<m) (sm : m ≤ 1/10^6) (ord : |q| ≤ |p|)
    (x y : Vertex → Vertex → ℝ) (xx : ∀ i j, x j i = -x i j)
    (yy : ∀ i j, y j i = -y i j) :
    ∃ a b : ℝ, |a-p| ≤ 5*(weight p q*m)/8 ∧ |b-q| ≤ 5*(weight p q*m)/8 ∧
      (m/2)^2 ≤ a^2+b^2 ∧ ∀ i j, squared m a b (x i j) (y i j) := by
  obtain ⟨a,b,u,v,t,_,h⟩ := choose (m:=(weight p q*m)) (mul_pos (weight_pos p q) pm) ord x y xx yy
  refine ⟨a,b,u,v,?_,fun i j => ⟨rate pm sm u v t (h i j).1,rate pm sm u v t (h i j).2⟩⟩
  have r : m/2 ≤ |a| := by linarith only [t,pm,abs_nonneg p,
    mul_le_mul_of_nonneg_right (weight_lo p q) pm.le]
  nlinarith only [sq_nonneg b,sq_abs a,pow_le_pow_left₀ (half_pos pm).le r 2]
end Axes

theorem chooseAxes (P : Solid) (p q m : ℝ) (pm : 0<m) (sm : m ≤ 1/10^6) :
    ∃ a b : ℝ, |a-p| ≤ 5*(weight p q*m)/8 ∧ |b-q| ≤ 5*(weight p q*m)/8 ∧
      (m/2)^2 ≤ a^2+b^2 ∧ ∀ i j,
      let x := a*(P i 1-P j 1)-b*(P i 0-P j 0)
      let y := a*(P i 0-P j 0)+b*(P i 1-P j 1)
      (m/90)^2*(1+a^2+b^2)*x^2 ≤ (a^2+b^2)*y^2 ∧
      (m/90)^2*(1+a^2+b^2)*y^2 ≤ (a^2+b^2)*x^2 := by
  let X (i j : Vertex) := P i 0-P j 0
  let Y (i j : Vertex) := P i 1-P j 1
  have hx (i j) : X j i = -X i j := neg_sub _ _ |>.symm
  have hy (i j) : Y j i = -Y i j := neg_sub _ _ |>.symm
  rcases le_total |q| |p| with g|g
  · exact Axes.ordered pm sm g X Y hx hy
  obtain ⟨a,b,x,y,z,h⟩ := Axes.ordered pm sm g Y X hy hx
  rw [weight_symm q p] at x y
  refine ⟨b,a,y,x,by linarith only [z],?_⟩
  intro i j
  have e := h i j
  change Axes.squared m b a (X i j) (Y i j)
  unfold Axes.squared at e ⊢
  rw [show b*Y i j-a*X i j=-(a*X i j-b*Y i j) by ring, neg_sq, add_comm (b*X i j),
    add_comm (b^2),show 1+b^2+a^2 = 1+a^2+b^2 by ring]
  exact e
#print axioms chooseAxes
end Five.Swivel
