import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
Two radii at a common cone foot. The smooth symbolic part of the
fixed-event kernel depends on the radius x. Repair, interior terms and
observer motion are bounded separately. No scale derivative of a repair
or a moving observation is required.
-/
noncomputable section
open Set
namespace Weyl.Packets

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The slope is taken on the same interval at both radii. -/
theorem kernel_taylor {f : ℝ → V} {e B : ℝ} (he : 0 < e)
    (hf : ContDiffOn ℝ 2 f (Icc 0 e))
    (hd : ∀ x ∈ Icc 0 e, ‖iteratedDerivWithin 2 f (Icc 0 e) x‖ ≤ B) :
    ∃ v : V, ∀ x ∈ Icc 0 e, ‖f x - (f 0 + x • v)‖ ≤ B * x^2 := by
  refine ⟨iteratedDerivWithin 1 f (Icc 0 e) 0, fun x hx => ?_⟩
  have h := taylor_mean_remainder_bound (n := 1) he.le (by norm_num; exact hf) hx hd
  simpa [taylor_within_apply, Finset.sum_range_succ] using h

/-- Cancelling a vector-valued linear term is stable under scale-dependent
errors, including an observer shift bounded by M t x. -/
theorem two_radii (L : W →ₗ[ℝ] V) (Z : ℝ → W) (u v : V)
    {e B M t : ℝ} (he : 0 < e)
    (h : ∀ x ∈ Ioc (0:ℝ) e, ‖L (Z x) - (u + x • v)‖ ≤ B*x^2 + M*t*x) :
    ‖L ((2:ℝ) • Z (e/2) - Z e) - u‖ ≤ 3/2*B*e^2 + 2*M*t*e := by
  have h₁ := h (e/2) ⟨by positivity,by linarith⟩
  have h₂ := h e ⟨he,le_rfl⟩
  have eq : L ((2:ℝ) • Z (e/2) - Z e) - u =
      (2:ℝ) • (L (Z (e/2)) - (u + (e/2) • v)) - (L (Z e) - (u + e • v)) := by
    rw [map_sub, map_smul]
    module
  rw [eq]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)) h₂).trans_eq
    (by ring)

/-- The interior kernel contributes O(x^3), the repaired part O(x^(5/2)),
and the moving observer at most O(tx). -/
theorem packet (L : W →ₗ[ℝ] V) (Z : ℝ → W)
    (f volume repair shift : ℝ → V) {e B A R M t : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hf : ContDiffOn ℝ 2 f (Icc 0 e))
    (hd : ∀ x ∈ Icc 0 e, ‖iteratedDerivWithin 2 f (Icc 0 e) x‖ ≤ B)
    (h : ∀ x ∈ Ioc (0:ℝ) e, L (Z x) = f x + volume x + repair x + shift x)
    (hv : ∀ x ∈ Ioc (0:ℝ) e, ‖volume x‖ ≤ A*x^3)
    (hr : ∀ x ∈ Ioc (0:ℝ) e, ‖repair x‖ ≤ R*x^2*Real.sqrt x)
    (hs : ∀ x ∈ Ioc (0:ℝ) e, ‖shift x‖ ≤ M*t*x) :
    ‖L ((2:ℝ) • Z (e/2) - Z e) - f 0‖ ≤ 3/2*(B+A+R)*e^2 + 2*M*t*e := by
  obtain ⟨v,hv'⟩ := kernel_taylor he hf hd
  apply two_radii L Z (f 0) v he
  intro x hx
  have h1 := hx.2.trans he1
  have hvol : ‖volume x‖ ≤ A*x^2 := by
    have hvx := hv x hx
    rw [show (3:ℕ) = 2+1 by decide, pow_succ] at hvx
    exact hvx.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (sq_nonneg x) h1) hA)
  have hrep : ‖repair x‖ ≤ R*x^2 :=
    (hr x hx).trans (mul_le_of_le_one_right (by positivity)
      (Real.sqrt_le_one.mpr h1))
  rw [h x hx, show f x + volume x + repair x + shift x - (f 0 + x • v) =
    f x - (f 0 + x • v) + volume x + repair x + shift x by abel]
  have hfirst := (norm_add_le _ _).trans (add_le_add (hv' x ⟨hx.1.le,hx.2⟩) hvol)
  have hnext := (norm_add_le _ _).trans (add_le_add hfirst hrep)
  exact (norm_add_le _ _).trans ((add_le_add hnext (hs x hx)).trans_eq (by ring))


/-- A scaling that costs t^(-2) leaves a small error after the two radii
are chosen as λt and λt/2. -/
theorem scaled_error {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (S : V →ₗ[ℝ] U) {t C B M η : ℝ} {x y : V}
    (ht : 0 < t) (hC : 0 ≤ C) (hS : ∀ z, t^2 * ‖S z‖ ≤ C * ‖z‖)
    (h : ‖x-y‖ ≤ 3/2*B*(η*t)^2 + 2*M*t*(η*t)) :
    ‖S x - S y‖ ≤ C * (3/2 * B * η^2 + 2*M*η) := by
  rw [← map_sub]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  exact (hS _).trans ((mul_le_mul_of_nonneg_left h hC).trans_eq (by ring))

/-- Each radius costs at most B r^((5-2a)/2) with the bound written in
squared form. The two-radius combination is still supported in the
larger ball whenever each packet has its stated support. -/
theorem combined_cost {η t B : ℝ} (p : ℕ) (ht : 0 < t) (hη : 0 < η)
    (Z : ℝ → W) (hc : ∀ x ∈ Ioc (0:ℝ) (η*t), x^(2*p+1)*‖Z x‖^2 ≤ B^2) :
    t * (t^p)^2 * ‖(2:ℝ) • Z (η*t/2) - Z (η*t)‖^2 ≤
      10 * B^2 / (η/2)^(2*p+1) := by
  have hr : 0 < η*t := mul_pos hη ht
  have hp : 0 ≤ η*t/2 := by positivity
  have h1 := hc (η*t/2) ⟨by positivity,by linarith⟩
  have h2 : (η*t/2)^(2*p+1)*‖Z (η*t)‖^2 ≤ B^2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (by linarith : η*t/2 ≤ η*t) _)
      (sq_nonneg _)).trans (hc _ ⟨hr,le_rfl⟩)
  have hn : ‖(2:ℝ) • Z (η*t/2) - Z (η*t)‖^2 ≤
      8*‖Z (η*t/2)‖^2 + 2*‖Z (η*t)‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [sq_nonneg (2*‖Z (η*t/2)‖ - ‖Z (η*t)‖)]
  apply (le_div_iff₀ (by positivity : 0 < (η/2)^(2*p+1))).mpr
  rw [mul_right_comm, show t * (t ^ p) ^ 2 * (η / 2) ^ (2*p+1) =
    (η*t/2)^(2*p+1) by
      rw [show η*t/2 = t*(η/2) by ring, mul_pow, pow_succ t, mul_comm 2 p, pow_mul]
      ring]
  apply (mul_le_mul_of_nonneg_left hn (pow_nonneg hp _)).trans
  linarith only [h1,h2]


open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- Pairwise orthogonality is supplied by disjoint supports of the raw
inputs. The repaired inputs need not be orthogonal. -/
theorem orthogonal_sum (z : Fin n → F) (ho : ∀ i j, i ≠ j → ⟪z i, z j⟫_ℝ = 0) :
    ‖∑ i, z i‖^2 = ∑ i, ‖z i‖^2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum,Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq _
  · intro j _ hji
    exact ho i j (Ne.symm hji)
  · simp

/-- The estimate on one input is written in squared form.
For order a, e = a − 3. Thus t · (t^e)^2 = t^(2a−5).
Averaging gains a square root of time when nt is bounded below. -/
theorem packing (z : Fin n → F) (ho : ∀ i j, i ≠ j → ⟪z i, z j⟫_ℝ = 0)
    {t c B : ℝ} (e : ℕ) (ht : 0 < t) (hc : 0 < c) (hB : 0 ≤ B)
    (hcnt : c^2 ≤ (n:ℝ) * t) (h : ∀ i, t * (t^e)^2 * ‖z i‖^2 ≤ B^2) :
    c * t^e * ‖(n:ℝ)⁻¹ • ∑ i, z i‖ ≤ B := by
  have hn : 0 < (n:ℝ) := pos_of_mul_pos_left ((sq_pos_of_pos hc).trans_le hcnt) ht.le
  have hsum : t * (t^e)^2 * ‖∑ i, z i‖^2 ≤ (n:ℝ) * B^2 := by
    rw [orthogonal_sum z ho,Finset.mul_sum]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
  apply (sq_le_sq₀ (by positivity) hB).mp
  calc
    _ = c^2 * ((t^e)^2 * (n:ℝ)⁻¹^2 * ‖∑ i, z i‖^2) := by ring
    _ ≤ ((n:ℝ) * t) * ((t^e)^2 * (n:ℝ)⁻¹^2 * ‖∑ i, z i‖^2) :=
      mul_le_mul_of_nonneg_right hcnt (by positivity)
    _ = (t * (t^e)^2 * ‖∑ i, z i‖^2) / n := by field_simp
    _ ≤ B^2 := (div_le_iff₀ hn).mpr (by rwa [mul_comm (B^2)])

#print axioms orthogonal_sum
#print axioms packing

/-- Use the orthogonality of the combinations at distinct feet. -/
theorem packed_cost {η t B c : ℝ} (p : ℕ) (ht : 0 < t) (hη : 0 < η)
    (Z : Fin n → ℝ → F)
    (hc : ∀ i x, x ∈ Ioc (0:ℝ) (η*t) → x^(2*p+1)*‖Z i x‖^2 ≤ B^2)
    (hcnt : c^2 ≤ (n:ℝ) * t) (hpos : 0 < c)
    (ho : ∀ i j, i ≠ j →
      ⟪(2:ℝ) • Z i (η*t/2) - Z i (η*t), (2:ℝ) • Z j (η*t/2) - Z j (η*t)⟫_ℝ = 0) :
    c * t^p * ‖(n:ℝ)⁻¹ • ∑ i, ((2:ℝ) • Z i (η*t/2) - Z i (η*t))‖ ≤
      Real.sqrt (10 * B^2 / (η/2)^(2*p+1)) := by
  apply packing _ ho p ht hpos (Real.sqrt_nonneg _) hcnt
  intro i
  rw [Real.sq_sqrt (by positivity)]
  exact combined_cost p ht hη (Z i) (hc i)

/-- Linear responses of the disjoint inputs may overlap arbitrarily.
Pointwise proximity to one column passes to the average. -/
theorem average_column (L : W →ₗ[ℝ] V) (Z : Fin n → W) (u : V) (hn : 0 < n)
    {b : ℝ} (h : ∀ i, ‖L (Z i) - u‖ ≤ b) :
    ‖L ((n:ℝ)⁻¹ • ∑ i, Z i) - u‖ ≤ b := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have eq : L ((n:ℝ)⁻¹ • ∑ i, Z i) - u = (n:ℝ)⁻¹ • ∑ i, (L (Z i) - u) := by
    rw [map_smul, map_sum, Finset.sum_sub_distrib, smul_sub, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hpos.ne']
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
  apply (inv_mul_le_iff₀ hpos).mpr
  apply (norm_sum_le _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- The least component costs t^(-2) relative to the scaled ball.
The depth cutoff estimate at level 12 still gives a lower-order error. -/
theorem nonlinear_powers {a : ℕ} (ha : 40 ≤ a) {t : ℝ} (ht : 0 < t) :
    (t^(a-12))^2 / t^2 = t^(2*a-26) ∧
    t^(2*a-26) / t^(a-3) = t^(a-23) ∧
    t^(a-3) * t^2 = t^(a-1) := by
  refine ⟨?_,?_,?_⟩
  · rw [← pow_mul,div_eq_iff (pow_pos ht _).ne', ← pow_add]
    congr 1
    omega
  · rw [div_eq_iff (pow_pos ht _).ne', ← pow_add]
    congr 1
    omega
  · rw [← pow_add]
    congr 1
    omega

#print axioms kernel_taylor
#print axioms two_radii
#print axioms packet
#print axioms scaled_error
#print axioms combined_cost
#print axioms packed_cost
#print axioms average_column
#print axioms nonlinear_powers
end Weyl.Packets
