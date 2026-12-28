import Mathlib.Tactic

/-! Algebra of two independent length coordinates, passing from real
scales to integer ratios, and the alternative proportional case. -/
namespace RealScales

/-- Eliminate the quadratic term from two length equations. -/
theorem eliminate {x y w v W V a b A B : ℝ}
    (h1 : x^2*a+x*b=y^2*w+y*v)
    (h2 : x^2*A+x*B=y^2*W+y*V) (h : W*v-w*V ≠ 0) :
    y = ((W*a-w*A)/(W*v-w*V))*x^2+((W*b-w*B)/(W*v-w*V))*x := by
  field_simp
  linear_combination -W*h1+w*h2

/-- With finitely many possible coefficients, any nonzero quadratic
coefficient has a positive lower bound in absolute value. -/
theorem discard {x y c d M D ε : ℝ}
    (hx : 0 < x) (hy : 0 < y) (h : y = c*x^2+d*x)
    (hr : y ≤ M*x) (hd : |d| ≤ D) (gap : c ≠ 0 → ε ≤ |c|)
    (big : M+D < ε*x) : c = 0 := by
  by_contra hc
  have hi := mul_le_mul_of_nonneg_right (gap hc) hx.le
  rcases le_total 0 c with hp|hn
  · rw [abs_of_nonneg hp] at hi
    have hb := (abs_le.mp hd).1
    have he : M < c*x+d := by linarith
    nlinarith [mul_lt_mul_of_pos_right he hx]
  · rw [abs_of_nonpos hn] at hi
    have hb := (abs_le.mp hd).2
    have hm : 0 < M := pos_of_mul_pos_left (hy.trans_le hr) hx.le
    have he : c*x+d < 0 := by linarith
    nlinarith [mul_lt_mul_of_pos_right he hx]

/-- Bezout on the parent column changes a rational ratio into an
integer ratio after scaling by the two vertical gcds. -/
theorem bezout {I : Type*} [Fintype I] (c v t : I → ℤ)
    (h k : ℤ) (m : ℝ)
    (hcomb : ∑ i, c i * v i = k)
    (ht : ∀ i, m*(v i:ℝ) = (h:ℝ)*t i) :
    ∃ a : ℤ, m*(k:ℝ)=(h:ℝ)*a := by
  refine ⟨∑ i, c i * t i, ?_⟩
  rw [← hcomb]
  push_cast
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination (c i:ℝ)*ht i

/-- A bounded minor divisible by the prior gcd must vanish. -/
theorem proportional {x y w v g : ℤ} (hx : g ∣ x) (hy : g ∣ y)
    (small : |x*v-y*w| < g) : x*v=y*w := by
  have hd := dvd_sub (dvd_mul_of_dvd_left hx v) (dvd_mul_of_dvd_left hy w)
  have ha : g ∣ |x*v-y*w| := by
    rcases le_total 0 (x*v-y*w) with hp|hn
    · rwa [abs_of_nonneg hp]
    · rwa [abs_of_nonpos hn, dvd_neg]
  by_contra h
  exact (not_lt_of_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h)) ha)) small

end RealScales

#print axioms RealScales.eliminate
#print axioms RealScales.discard
#print axioms RealScales.bezout
#print axioms RealScales.proportional
