import Passage26

/-! The signed residuals for long Pythagorean denominators can be
too large for a direct product. Positive integer quotients and an
additive error of two give a sufficient exact comparison. -/
noncomputable section
namespace Five.Dir27Price
open Real Gram18
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

def safe (A B C : ℤ) :=
  0<A ∧ 0<B ∧ 0<C ∧ (|A+B-C|+2)^2 < 4*A*B

lemma interval {u v t x y z : ℝ} (pu : 0<u) (pv : 0<v) (pt : 0<t)
    (a : u≤x ∧ x≤u+1) (b : v≤y ∧ y≤v+1) (c : t≤z ∧ z≤t+1)
    (g : (|u+v-t|+2)^2 < 4*u*v) :
    0<x+y+z ∧ (x+y-z)^2 < 4*x*y := by
  have gap : |x+y-z| ≤ |u+v-t|+2 := by
    have h := abs_le.mp (le_refl |u+v-t|)
    rw [abs_le]
    constructor <;> linarith only [a,b,c,h]
  have l := pow_le_pow_left₀ (abs_nonneg _) gap 2
  rw [sq_abs] at l
  have high := mul_le_mul a.1 b.1 pv.le (pu.le.trans a.1)
  exact ⟨by linarith only [pu,pv,pt,a,b,c],by linarith only [g,l,high]⟩

lemma enclose (u : ℤ) {d : ℤ} (p : 0<d) :
    ((u/d:ℤ):ℝ)≤(u:ℝ)/d ∧ (u:ℝ)/d≤((u/d:ℤ):ℝ)+1 := by
  rw [le_div_iff₀ (by exact_mod_cast p : 0<(d:ℝ)),div_le_iff₀ (by exact_mod_cast p : 0<(d:ℝ))]
  have eq := Int.emod_add_mul_ediv u d
  have a := Int.emod_nonneg u p.ne'
  have b := Int.emod_lt_of_pos u p
  have h : (u/d)*d≤u ∧ u≤(u/d+1)*d := by constructor <;> linarith
  exact_mod_cast h

theorem exact_test {d X Y Z : ℤ} (p : 0<d) (g : safe (X/d) (Y/d) (Z/d)) :
    0<(X:ℝ)/d+(Y:ℝ)/d+(Z:ℝ)/d ∧
      ((X:ℝ)/d+(Y:ℝ)/d-(Z:ℝ)/d)^2<4*((X:ℝ)/d)*((Y:ℝ)/d) := by
  obtain ⟨a,b,c,m⟩ := g
  apply interval _ _ _ (enclose X p) (enclose Y p) (enclose Z p)
  all_goals first | exact_mod_cast a | exact_mod_cast b | exact_mod_cast c | exact_mod_cast m

theorem sound {d X Y Z : ℤ} {h : ℝ} {z : Tri}
    (p : 0<d) (ph : 0<h) (g : safe (X/d) (Y/d) (Z/d))
    (a : h*z 2 = (X:ℝ)/d)
    (b : h*z 1 = (Y:ℝ)/d)
    (c : h*z 0 = (Z:ℝ)/d) :
    good z := by
  have t := exact_test p g
  rw [←a,←b,←c] at t
  simp only [good,form,Fin.sum_univ_three]
  constructor
  · apply pos_of_mul_pos_right _ ph.le
    linarith only [t.1]
  apply pos_of_mul_pos_right _ (sq_nonneg h)
  linarith only [t.2]

#print axioms interval
#print axioms exact_test
#print axioms sound
end Five.Dir27Price
