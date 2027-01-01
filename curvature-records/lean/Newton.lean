import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds on simplex averages, including repeated nodes

Assume the simplex representation for the Newton functional of order l.
The estimates require only the mass, positivity, measurability and
barycentric identity. They are valid on the entire closed set of nodes,
without any lower bound on the distance between nodes.
-/

noncomputable section
open MeasureTheory Set Filter Topology
namespace HorizonTrace.Newton

abbrev Nodes (l : ℕ) := Fin (l+1) → ℝ
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : ℕ} {μ : Measure Ω} {w : Ω → Nodes l}
variable {a b B L : ℝ} {x y : Nodes l} {f : ℝ → E}

structure Simplex (μ : Measure Ω) (w : Ω → Nodes l) : Prop where
  nonneg : ∀ s i, 0 ≤ w s i
  sum : ∀ s, ∑ i, w s i = 1
  meas : ∀ i, Measurable (fun s => w s i)
  mass : μ.real Set.univ = 1 / (l.factorial : ℝ)

def bary (w : Ω → Nodes l) (x : Nodes l) (s : Ω) := ∑ i, w s i * x i

def value (μ : Measure Ω) (w : Ω → Nodes l) (f : ℝ → E) (x : Nodes l) : E :=
  ∫ s, iteratedDeriv l f (bary w x s) ∂μ

theorem bary_constant (h : Simplex μ w) (r : ℝ) (s : Ω) :
    bary w (fun _ => r) s = r := by
  rw [bary, ← Finset.sum_mul, h.sum, one_mul]

theorem bary_mem (h : Simplex μ w) (hx : ∀ i, x i ∈ Icc a b) (s : Ω) :
    bary w x s ∈ Icc a b := by
  constructor
  · calc
      a = bary w (fun _ => a) s := (bary_constant h a s).symm
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hx i).1 (h.nonneg s i)
  · calc
      _ ≤ bary w (fun _ => b) s := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hx i).2 (h.nonneg s i)
      _ = b := bary_constant h b s

theorem bary_le (h : Simplex μ w) (s : Ω) (x y : Nodes l) :
    ‖bary w x s - bary w y s‖ ≤ ‖x-y‖ := by
  rw [Real.norm_eq_abs, bary, bary, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, w s i * ‖x-y‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (h.nonneg s i), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) i) (h.nonneg s i)
    _ = _ := bary_constant h _ _

theorem bary_measurable (h : Simplex μ w) (x : Nodes l) : Measurable (bary w x) :=
  Finset.measurable_fun_sum _ (fun i _ => (h.meas i).mul measurable_const)

theorem diagonal [CompleteSpace E] (h : Simplex μ w) (f : ℝ → E) (r : ℝ) :
    value μ w f (fun _ => r) = (1 / (l.factorial : ℝ)) • iteratedDeriv l f r := by
  simp only [value, bary_constant h, integral_const, h.mass]

variable [IsFiniteMeasure μ]

theorem integrable (h : Simplex μ w) (hf : ContinuousOn (iteratedDeriv l f) (Icc a b))
    (hb : ∀ u ∈ Icc a b, ‖iteratedDeriv l f u‖ ≤ B)
    (hx : ∀ i, x i ∈ Icc a b) :
    Integrable (fun s => iteratedDeriv l f (bary w x s)) μ := by
  let g : Ω → Icc a b := fun s => ⟨bary w x s, bary_mem h hx s⟩
  have hg : Measurable g := (bary_measurable h x).subtype_mk
  have hc : Continuous (fun z : Icc a b => iteratedDeriv l f z) :=
    continuousOn_iff_continuous_domRestrict.mp hf
  have ha : AEStronglyMeasurable (fun s => iteratedDeriv l f (bary w x s)) μ :=
    hc.comp_aestronglyMeasurable hg.aestronglyMeasurable
  exact Integrable.of_bound ha B (Eventually.of_forall fun s => hb _ (bary_mem h hx s))

theorem bound (h : Simplex μ w) (hb : ∀ u ∈ Icc a b, ‖iteratedDeriv l f u‖ ≤ B)
    (hx : ∀ i, x i ∈ Icc a b) : ‖value μ w f x‖ ≤ B / (l.factorial : ℝ) := by
  apply (norm_integral_le_of_norm_le_const
    (μ := μ) (Eventually.of_forall fun s => hb _ (bary_mem h hx s))).trans
  rw [h.mass, mul_one_div]

theorem variation (h : Simplex μ w) (hL : 0 ≤ L)
    (hf : ∀ u ∈ Icc a b, DifferentiableAt ℝ (iteratedDeriv l f) u)
    (hb : ∀ u ∈ Icc a b, ‖iteratedDeriv l f u‖ ≤ B)
    (hd : ∀ u ∈ Icc a b, ‖iteratedDeriv (l+1) f u‖ ≤ L)
    (hx : ∀ i, x i ∈ Icc a b) (hy : ∀ i, y i ∈ Icc a b) :
    ‖value μ w f x - value μ w f y‖ ≤ L / (l.factorial : ℝ) * ‖x-y‖ := by
  have hc : ContinuousOn (iteratedDeriv l f) (Icc a b) := fun u hu =>
    (hf u hu).continuousAt.continuousWithinAt
  have hi := integrable h hc hb hx
  have hj := integrable h hc hb hy
  rw [value,value,← integral_sub hi hj]
  have diff (s : Ω) :
      ‖iteratedDeriv l f (bary w x s) - iteratedDeriv l f (bary w y s)‖ ≤ L * ‖x-y‖ := by
    rw [iteratedDeriv_succ] at hd
    exact (Convex.norm_image_sub_le_of_norm_deriv_le hf hd
      (convex_Icc a b) (bary_mem h hy s) (bary_mem h hx s)).trans
        (mul_le_mul_of_nonneg_left (bary_le h s x y) hL)
  apply (norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall diff)).trans
  rw [h.mass]
  exact le_of_eq (by ring)

#print axioms bary_constant
#print axioms bary_mem
#print axioms bary_le
#print axioms bary_measurable
#print axioms diagonal
#print axioms integrable
#print axioms bound
#print axioms variation
end HorizonTrace.Newton

namespace HorizonTrace.Newton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f : ℝ → E} {a b x y u v L : ℝ}

/-- The first divided difference, extended across the diagonal. -/
def chord (f : ℝ → E) (x y : ℝ) :=
  if x = y then deriv f x else (y-x)⁻¹ • (f y - f x)

/-- For two nodes the simplex representation follows directly from
the fundamental theorem of calculus, in either time order. -/
theorem chord_integral (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    chord f x y = ∫ s in (0:ℝ)..1, deriv f (x + (y-x)*s) := by
  by_cases he : x = y
  · simp [he,chord,intervalIntegral.integral_const]
  · rw [intervalIntegral.integral_comp_add_mul (deriv f) (sub_ne_zero.mpr (Ne.symm he)) x]
    have he' : x+(y-x)*1 = y := by ring
    rw [mul_zero,add_zero,he',intervalIntegral.integral_deriv_eq_sub
      (fun s _ => hf.differentiable one_ne_zero s)
      (hf.continuous_deriv_one.intervalIntegrable x y)]
    simp [chord,he]

omit [CompleteSpace E] in
theorem chord_diagonal (x : ℝ) (f : ℝ → E) : chord f x x = deriv f x := by
  simp [chord]

theorem between_nodes (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) {s : ℝ}
    (hs : s ∈ Icc 0 1) : x + (y-x)*s ∈ Icc a b := by
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hx.1 (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_right hy.1 hs.1],
    by nlinarith [mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_right hy.2 hs.1]⟩

theorem two_node_distance (x y u v : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    |x+(y-x)*s - (u+(v-u)*s)| ≤ max |x-u| |y-v| := by
  rw [show x+(y-x)*s - (u+(v-u)*s) = (1-s)*(x-u) + s*(y-v) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left |x-u| |y-v|) (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left (le_max_right |x-u| |y-v|) hs.1)).trans_eq (by ring)

theorem chord_variation (hf : ContDiff ℝ 2 f) (hL : 0 ≤ L)
    (hd : ∀ s ∈ Icc a b, ‖iteratedDeriv 2 f s‖ ≤ L)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ‖chord f x y - chord f u v‖ ≤ L * max |x-u| |y-v| := by
  have hf' : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hu' (c d : ℝ) : IntervalIntegrable
      (fun s => deriv f (c + (d-c)*s)) volume 0 1 :=
    (hf'.continuous_deriv_one.comp (continuous_const.add
      (continuous_const.mul continuous_id'))).intervalIntegrable 0 1
  rw [chord_integral hf',chord_integral hf',← intervalIntegral.integral_sub (hu' x y) (hu' u v)]
  have hd' : ∀ s ∈ Icc a b, ‖deriv (deriv f) s‖ ≤ L := by
    simpa only [show (2:ℕ) = 1 + 1 by rfl, iteratedDeriv_succ,iteratedDeriv_zero] using hd
  have hg : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using
      hf.differentiable_iteratedDeriv 1 (by norm_num)
  have hv' : ∀ s ∈ uIoc (0:ℝ) 1,
      ‖deriv f (x+(y-x)*s) - deriv f (u+(v-u)*s)‖ ≤ L * max |x-u| |y-v| := by
    intro s hs
    have hw : s ∈ Icc (0:ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at hs
      exact ⟨hs.1.le,hs.2⟩
    apply (Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hg z) hd' (convex_Icc a b)
      (between_nodes hu hv hw) (between_nodes hx hy hw)).trans
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (two_node_distance _ _ _ _ hw) hL
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hv'

theorem chord_collision (hf : ContDiff ℝ 2 f) (hL : 0 ≤ L)
    (hd : ∀ s ∈ Icc a b, ‖iteratedDeriv 2 f s‖ ≤ L)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖chord f x y - deriv f x‖ ≤ L * |y-x| := by
  simpa [chord_diagonal] using chord_variation hf hL hd hx hy hx hx

#print axioms chord_integral
#print axioms chord_diagonal
#print axioms between_nodes
#print axioms two_node_distance
#print axioms chord_variation
#print axioms chord_collision
end HorizonTrace.Newton

namespace HorizonTrace.Newton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single bound for a whole finite cluster of jet rows. Each
functional may have its own order, measure space and node list. The
sup-norm estimate has no dependence on the number of rows or on the
smallest distance between nodes. -/
theorem cluster {ι W : Type*} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (μ i)]
    (l : ι → ℕ) (w : ∀ i, Ω i → Nodes (l i)) (hw : ∀ i, Simplex (μ i) (w i))
    (x y : ∀ i, Nodes (l i)) (f : ι → W → ℝ → E)
    (A B : W →ₗ[ℝ] (ι → E))
    (hA : ∀ u i, A u i = value (μ i) (w i) (f i u) (x i))
    (hB : ∀ u i, B u i = value (μ i) (w i) (f i u) (y i))
    {a b D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hx : ∀ i j, x i j ∈ Icc a b) (hy : ∀ i j, y i j ∈ Icc a b)
    (hxy : ∀ i, ‖y i - x i‖ ≤ δ)
    (hf : ∀ i u s, s ∈ Icc a b → DifferentiableAt ℝ (iteratedDeriv (l i) (f i u)) s)
    (hb : ∀ i u s, s ∈ Icc a b → ‖iteratedDeriv (l i) (f i u) s‖ ≤ D * ‖u‖)
    (hd : ∀ i u s, s ∈ Icc a b → ‖iteratedDeriv (l i+1) (f i u) s‖ ≤ D * ‖u‖) :
    ∀ u, ‖B u - A u‖ ≤ D * δ * ‖u‖ := by
  intro u
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Pi.sub_apply, hB, hA]
  have hp : 0 ≤ D * ‖u‖ := mul_nonneg hD (norm_nonneg _)
  apply (variation (hw i) hp (hf i u) (hb i u) (hd i u) (hy i) (hx i)).trans
  have hfac : (1:ℝ) ≤ (l i).factorial := by exact_mod_cast Nat.factorial_pos (l i)
  rw [mul_right_comm D δ]
  exact mul_le_mul (div_le_self hp hfac) (hxy i) (norm_nonneg _) hp

#print axioms cluster
end HorizonTrace.Newton
