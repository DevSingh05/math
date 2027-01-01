import Cap
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! How many factors of the angular width survive differentiation of a
cone term? Write h for the square root of the optical depth. Each ordinary
derivative has cost two and each lateral one cost one. A derivative along
the optical generator can have cost zero in the moving graph chart.
The geometric size of each differentiated phase is an analytic input. -/
open Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Weyl.Cone

/-- A factor receiving one tangential and no ordinary derivative gains
one power of h. All other nonempty groups cost at least two. -/
theorem single_group (p l : ℕ) (hne : 1 ≤ p+l) :
    2 ≤ 2*p+l + if p = 0 ∧ l = 1 then 1 else 0 := by
  split <;> omega

/-- The derivative groups are disjoint. Some derivatives may hit amplitudes. -/
theorem singletons {m p l : ℕ} (P T : Fin m → ℕ)
    (hne : ∀ i, 1 ≤ P i + T i)
    (hp : ∑ i, P i ≤ p) (hl : ∑ i, T i ≤ l) :
    2*m ≤ 2*p + l + ∑ i, if P i = 0 ∧ T i = 1 then 1 else 0 := by
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    single_group (P i) (T i) (hne i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum] at H
  omega

/-- Depth differentiation of a weight gains a power of depth in the trace
estimate. In the delta expansion each such hit can destroy one singleton. -/
theorem delta_exponent {a b m p l r n k : ℕ}
    (hb : a+n ≤ b+1) (hr : r ≤ m+n)
    (hs : 2*m ≤ 2*p+l+k) :
    2*a-(2+2*p+l) ≤ 2*(b-(m+n-r)) + (k-r) := by omega

/-- The weighted factor times the trace bound on the remaining derivatives
has the desired power, allowing one displacement derivative (n=1,b=a)
or pure velocity data (n=0,b=a-1). -/
theorem delta_term {a b m p l r n k : ℕ} {h C M x y : ℝ}
    (hh : 0 ≤ h) (h1 : h ≤ 1) (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hb : a+n ≤ b+1) (hr : r ≤ m+n) (hs : 2*m ≤ 2*p+l+k)
    (hx : |x| ≤ C * h^(k-r))
    (hy : |y| ≤ M * (h^2)^(b-(m+n-r))) :
    |x*y| ≤ C*M*h^(2*a-(2+2*p+l)) := by
  rw [abs_mul]
  apply (mul_le_mul hx hy (abs_nonneg _) (by positivity)).trans
  rw [← pow_mul,mul_mul_mul_comm, ← pow_add, Nat.add_comm (k-r)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hh h1 (delta_exponent hb hr hs)) (by positivity)

/-- For the graph formulation each group with cost d gains 2-d factors
of h, with truncated subtraction. Cost zero permits two gains. -/
theorem graph_exponent {m b a : ℕ} (d : Fin m → ℕ)
    (hd : ∑ i, d i ≤ b) :
    2*a-(2+b) ≤ 2*(a-1-m) + ∑ i, (2-d i) := by
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (show 2 ≤ d i + (2-d i) by omega)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    Finset.sum_add_distrib] at H
  omega

theorem graph_product {m : ℕ} (d : Fin m → ℕ) (F : Fin m → ℝ) {C h : ℝ}
    (est : ∀ i, |F i| ≤ C * h ^ (2-d i)) :
    |∏ i, F i| ≤ C^m * h^(∑ i, (2-d i)) := by
  rw [Finset.abs_prod]
  apply (Finset.prod_le_prod₀ (fun i _ => abs_nonneg (F i)) (fun i _ => est i)).trans
  simp [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

open VacuumRate.Cap
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A differentiated wave graph term. The data f are any one slice
component (or one displacement derivative), bounded at order a-1.
The measure is restricted to the lateral cap projection. Each of the m
derivatives falling on f contributes a graph factor G i with cost d i. -/
theorem graph_integral {m a b : ℕ} {h C D M : ℝ}
    (d : Fin m → ℕ) (hd : ∑ i, d i ≤ b) (hma : m < a-1)
    (hh : 0 < h) (h1 : h ≤ 1) (hc : 0 ≤ C) (hD : 0 < D) (hm : 0 ≤ M)
    (G : X → Fin m → ℝ) (f : X → ℝ → ℝ) (u : X → ℝ)
    (hG : ∀ᵐ x ∂μ, ∀ i, |G x i| ≤ C * h ^ (2-d i))
    (hu : ∀ᵐ x ∂μ, u x ∈ Icc 0 (D * h^2)) (ha : μ.real univ ≤ D * h^2)
    (hf : ∀ᵐ x ∂μ, ContDiff ℝ ∞ (f x)) (hz : ∀ᵐ x ∂μ, ∀ y < 0, f x y = 0)
    (ht : Measurable (fun x => iteratedDeriv m (f x) (u x)))
    (he : Integrable (fun x => energy (a-1) (D * h^2) (f x)) μ)
    (hb : (∫ x, energy (a-1) (D * h^2) (f x) ∂μ) ≤ M ^ 2) :
    |∫ x, (∏ i, G x i) * iteratedDeriv m (f x) (u x) ∂μ| ≤
      C^m * D^(a-1-m) * M * h^(2*a-(2+b)) := by
  obtain ⟨-,htr⟩ := derivative_trace hma hD (sq_pos_of_pos hh) hm hu ha hf hz ht he hb
  let F := fun x => iteratedDeriv m (f x) (u x)
  let w := fun x => (∏ i, G x i) * F x
  let K := C^m * h^(∑ i, (2-d i))
  by_cases hi : Integrable (fun x => |F x|) μ
  · have hl : ∀ᵐ x ∂μ, ‖w x‖ ≤ K * |F x| := by
      filter_upwards [hG] with x hx
      rw [Real.norm_eq_abs, show w x = (∏ i, G x i) * F x from rfl, abs_mul]
      exact mul_le_mul_of_nonneg_right (graph_product d _ hx) (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le (hi.const_mul K) hl).trans
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left htr (show 0 ≤ K by unfold K; positivity)).trans
    calc
      _ = C^m * D^(a-1-m) * M * h^(2*(a-1-m) + ∑ i, (2-d i)) := by
        unfold K
        rw [pow_add,pow_mul,mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hh.le h1 (graph_exponent d hd)) (by positivity)
  · have hf' : Integrable (fun x => F x ^ 2) μ := by
      have hz' := he.const_mul ((D*h^2) ^ (2*(a-1-m)-1))
      refine hz'.mono' (ht.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hu,hf,hz] with x hx hs he0
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hneg : ∀ y < 0, iteratedDeriv m (f x) y = 0 := by
        intro y hy
        have hh' := (((show f x =ᶠ[nhds y] fun _ => 0 from
          (gt_mem_nhds hy).mono fun z hz => he0 z hz)).iteratedDeriv_eq m)
        simpa using hh'
      have hs' : ContDiff ℝ ∞ (iteratedDeriv m (f x)) := by
        rw [iteratedDeriv_eq_iterate]
        exact hs.iterate_deriv m
      have hv := vertical (m := a-1-m) (by omega) (mul_pos hD (sq_pos_of_pos hh)) hx
        hs' (fun j _ => zero_jets hs' hneg j)
      have hd' : iteratedDeriv (a-1-m) (iteratedDeriv m (f x)) = iteratedDeriv (a-1) (f x) := by
        rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
            ← Function.iterate_add_apply, Nat.sub_add_cancel hma.le]
      simpa only [F,energy,hd'] using hv
    apply (hi ?_).elim
    refine (hf'.add (integrable_const (1 : ℝ))).mono'
      (continuous_abs.measurable.comp ht).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    change ‖|F x|‖ ≤ F x ^ 2 + 1
    rw [Real.norm_eq_abs, abs_abs]
    nlinarith only [sq_nonneg (|F x| - 1), sq_abs (F x), sq_nonneg (F x)]

#print axioms single_group
#print axioms singletons
#print axioms delta_exponent
#print axioms delta_term
#print axioms graph_exponent
#print axioms graph_product
#print axioms graph_integral

end Weyl.Cone
