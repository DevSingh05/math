import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normal profile of a three-dimensional packet. The response of order k
samples the derivative of order 6+k of the plane integral. The identification
of this scalar with the leading term in the wave kernel is an analytic input. -/
open Set MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace Weyl.Profile

def monomial (i : ℕ) (s : ℝ) := s^(6+i) / ((6+i).factorial : ℝ)

theorem diagonal {f : ℝ → ℝ} (i k : ℕ) (hf : f =ᶠ[𝓝 0] monomial i) :
    iteratedDeriv (6+k) f 0 = if k = i then 1 else 0 := by
  rw [hf.iteratedDeriv_eq (6+k)]
  unfold monomial
  rw [iteratedDeriv_div_const (fun x => x^(6+i)), iteratedDeriv_fun_pow_zero]
  have hn : ((6+i).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  by_cases hk : k = i <;> simp [hk,hn]

def cutoff : ContDiffBump (0:ℝ) := ⟨1/16, 1/8, by norm_num, by norm_num⟩

def normal (i : ℕ) (s : ℝ) := cutoff s * monomial i s

theorem normal_smooth (i : ℕ) : ContDiff ℝ ∞ (normal i) :=
  cutoff.contDiff.mul ((contDiff_id.pow (6+i)).div_const _)

theorem normal_germ (i : ℕ) : normal i =ᶠ[𝓝 0] monomial i := by
  filter_upwards [cutoff.eventuallyEq_one] with x hx
  simp [normal,hx]

theorem normal_support (i : ℕ) :
    tsupport (normal i) ⊆ Ioo (-(1/4:ℝ)) (1/4) := by
  have hs : tsupport (normal i) ⊆ tsupport (cutoff : ℝ → ℝ) :=
    tsupport_mul_subset_left (f := (cutoff : ℝ → ℝ)) (g := monomial i)
  rw [cutoff.tsupport_eq] at hs
  intro x hx
  have ha := Metric.mem_closedBall.mp (hs hx)
  rw [Real.dist_eq,sub_zero,abs_le] at ha
  change -(1/8:ℝ) ≤ x ∧ x ≤ 1/8 at ha
  constructor <;> linarith

theorem normal_jets (i k : ℕ) :
    iteratedDeriv (6+k) (normal i) 0 = if k = i then 1 else 0 :=
  diagonal i k (normal_germ i)

def transverse (x : ℝ) := cutoff.normed volume x

def seed (i : ℕ) (z : ℝ × ℝ × ℝ) :=
  normal i z.1 * transverse z.2.1 * transverse z.2.2

theorem seed_smooth (i : ℕ) : ContDiff ℝ ∞ (seed i) := by
  have hc : ContDiff ℝ ∞ transverse := cutoff.contDiff_normed
  exact (((normal_smooth i).comp contDiff_fst).mul
    (hc.comp (contDiff_fst.comp contDiff_snd))).mul
    (hc.comp (contDiff_snd.comp contDiff_snd))

def plane (i : ℕ) (s : ℝ) := ∫ x : ℝ, ∫ y : ℝ, seed i (s,x,y)

theorem plane_eq (i : ℕ) : plane i = normal i := by
  funext s
  have h : (∫ x : ℝ, transverse x) = 1 := cutoff.integral_normed
  simp [plane,seed,integral_const_mul,h]

theorem plane_jets (i k : ℕ) :
    iteratedDeriv (6+k) (plane i) 0 = if k = i then 1 else 0 := by
  rw [plane_eq,normal_jets]


theorem seed_box (i : ℕ) :
    tsupport (seed i) ⊆ Metric.closedBall (0 : ℝ × ℝ × ℝ) (1/8) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  change (cutoff z.1 * monomial i z.1) * transverse z.2.1 * transverse z.2.2 ≠ 0 at hz
  have h0 : z.1 ∈ Function.support (cutoff : ℝ → ℝ) :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
  have h1 : z.2.1 ∈ Function.support (cutoff.normed volume) :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have h2 : z.2.2 ∈ Function.support (cutoff.normed volume) := right_ne_zero_of_mul hz
  rw [cutoff.support_eq] at h0
  rw [cutoff.support_normed_eq] at h1 h2
  simp only [Metric.mem_ball,dist_zero_right] at h0 h1 h2
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
  exact ⟨h0.le,h1.le,h2.le⟩

theorem seed_compact (i : ℕ) : HasCompactSupport (seed i) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (seed_box i)

theorem seed_inside (i : ℕ) {z : ℝ × ℝ × ℝ} (hz : z ∈ tsupport (seed i)) :
    z.1^2 + z.2.1^2 + z.2.2^2 < 1 := by
  have h := seed_box i hz
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at h
  have sq (x : ℝ) (hx : ‖x‖ ≤ 1/8) : x^2 ≤ (1/8:ℝ)^2 := by
    rw [Real.norm_eq_abs] at hx
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  linarith only [sq _ h.1, sq _ h.2.1, sq _ h.2.2]

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

/-- The order k formula uses a nonzero common multiplier c and an extra
factor u for each time derivative. The selected profile has index i. -/
def principal (i k : ℕ) (c u : ℝ) (A : U) :=
  (c * u^k * iteratedDeriv (6+k) (plane i) 0) • A

theorem principal_iff {c u : ℝ} (hc : c ≠ 0) (hu : u ≠ 0)
    {A : U} (hA : A ≠ 0) (i k : ℕ) :
    principal i k c u A ≠ 0 ↔ k = i := by
  by_cases h : k = i
  · simp [principal,plane_jets,h,hc,hu,hA]
  · simp [principal,plane_jets,h]

theorem calibrated {c u : ℝ} (hc : c ≠ 0) (hu : u ≠ 0) (A : U) (i k : ℕ) :
    principal i k c u ((c * u^i)⁻¹ • A) = if k = i then A else 0 := by
  by_cases h : k = i
  · simp only [principal,plane_jets,h,ite_true,mul_one,smul_smul,
      mul_inv_cancel₀ (mul_ne_zero hc (pow_ne_zero _ hu)),one_smul]
  · simp [principal,plane_jets,h]

#print axioms monomial
#print axioms diagonal
#print axioms cutoff
#print axioms normal
#print axioms normal_smooth
#print axioms normal_germ
#print axioms normal_support
#print axioms normal_jets
#print axioms transverse
#print axioms seed
#print axioms seed_smooth
#print axioms plane
#print axioms plane_eq
#print axioms plane_jets
#print axioms seed_box
#print axioms seed_compact
#print axioms seed_inside
#print axioms principal
#print axioms principal_iff
#print axioms calibrated
end Weyl.Profile
