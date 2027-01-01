import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section PolarizationPart

/-!
# Five electric polarization columns

The sup norm is taken in the basis of diagonal differences and
symmetric off-diagonal entries. In particular, errors in individual
matrix entries bound errors in these coordinates.
-/

noncomputable section

namespace VacuumRate.Polarization

abbrev V := Fin 5 → ℝ
abbrev Axis := Fin 3 → ℝ
abbrev Tensor := Matrix (Fin 3) (Fin 3) ℝ

/-- Basis order is A₀, S₁₂, e₃² − e₁², S₁₃, S₂₃. -/
def tensor (x : V) : Tensor :=
  !![x 0 - x 2, x 1, x 3; x 1, -x 0, x 4; x 3, x 4, x 2]

def coordinates (M : Tensor) : V := ![-M 1 1, M 0 1, M 2 2, M 0 2, M 1 2]

theorem tensor_coordinates (M : Tensor) (hs : ∀ i j, M i j = M j i)
    (ht : M 0 0 + M 1 1 + M 2 2 = 0) : tensor (coordinates M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tensor, coordinates]
  · linarith
  · exact hs 0 1
  · exact hs 0 2
  · exact hs 1 2

theorem coordinates_tensor (x : V) : coordinates (tensor x) = x := by
  funext i
  fin_cases i <;> simp [coordinates, tensor]

/-- Columns are A₀, S₁₂, A₊, A₋, C₊, respectively. -/
def targets (h d : ℝ) : Fin 5 → V :=
  ![![1,0,0,0,0], ![0,1,0,0,0], ![1,0,h^2,-d*h,0],
     ![1,0,h^2,d*h,0], ![0,d,0,0,-h]]

def directions (h d : ℝ) : Fin 5 → Axis :=
  ![![0,0,1], ![0,0,1], ![h,0,d], ![-h,0,d], ![h,0,d]]

/-- The five tensors are trace free, symmetric and transverse to unit directions. -/
theorem screen (h d : ℝ) (hc : h^2 + d^2 = 1) (k : Fin 5) :
    let A := tensor (targets h d k)
    let n := directions h d k
    (∀ i j, A i j = A j i) ∧ A 0 0 + A 1 1 + A 2 2 = 0 ∧
    (∑ i, (n i)^2) = 1 ∧ A.mulVec n = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp [tensor]
    ring
  · fin_cases k <;> simp [directions, Fin.sum_univ_three, hc]
  · funext i
    fin_cases k <;> fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, tensor, directions, targets, Fin.sum_univ_three] <;>
      linarith only [congrArg (fun r : ℝ => h * r) hc]

/-- Each target has Frobenius norm √2, independent of the tilt. -/
theorem target_size (h d : ℝ) (hc : h^2 + d^2 = 1) (k : Fin 5) :
    (∑ i, ∑ j, (tensor (targets h d k) i j)^2) = 2 := by
  have hd : d^2 = 1 - h^2 := by linarith
  fin_cases k <;> simp [Fin.sum_univ_three, targets, tensor, mul_pow, hd] <;> ring

/-- The squared separation from the central ray is at most 2h². -/
theorem direction_distance (h d : ℝ) (hc : h^2 + d^2 = 1) (hp : 0 ≤ d) (k : Fin 5) :
    (∑ i, (directions h d k i - (![0,0,1] : Axis) i)^2) ≤ 2*h^2 := by
  have hu : d ≤ 1 := by nlinarith [sq_nonneg h]
  have hd : d^2 ≤ d := by nlinarith
  fin_cases k <;> simp [Fin.sum_univ_three, directions] <;> nlinarith [sq_nonneg h]

/-- Synthesis in a normed input space or in the five response coordinates. -/
def combine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Fin 5 → E) : V →ₗ[ℝ] E where
  toFun x := ∑ i, x i • Y i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_smul, Finset.smul_sum]

/-- Adding and subtracting the tilted columns isolates the missing components. -/
theorem target_action (h d : ℝ) (x : V) :
    combine (targets h d) x =
    ![x 0 + x 2 + x 3, x 1 + d * x 4, h^2 * (x 2 + x 3),
      d*h*(x 3 - x 2), -h * x 4] := by
  funext i
  fin_cases i <;> simp [combine, targets, Fin.sum_univ_five] <;> ring

theorem shrink {r x M : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : |x| ≤ M) :
    |r*x| ≤ M := by
  rw [abs_mul, abs_of_nonneg hr]
  exact (mul_le_of_le_one_left (abs_nonneg x) hr').trans hx

/-- Inverse bound in sup norm for the exact five columns. -/
theorem exact_lower {h d : ℝ} (hp : 0 < h) (hd : h ≤ d) (hu : d ≤ 1) (x : V) :
    h^2 * ‖x‖ ≤ 2 * ‖combine (targets h d) x‖ := by
  let M := ‖combine (targets h d) x‖
  have hy (i : Fin 5) :
      |(![x 0 + x 2 + x 3, x 1 + d * x 4, h^2 * (x 2 + x 3),
         d*h*(x 3 - x 2), -h * x 4] : V) i| ≤ M := by
    rw [← target_action, ← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _
  have hs : h^2 ≤ 1 := by nlinarith [hd.trans hu]
  have y0 := abs_le.mp (shrink (sq_nonneg h) hs (hy 0))
  have y1 := abs_le.mp (shrink (sq_nonneg h) hs (hy 1))
  have y2 := abs_le.mp (hy 2)
  have y3 : |h^2 * (x 3 - x 2)| ≤ M := by
    have y := hy 3
    change |d*h*(x 3 - x 2)| ≤ M at y
    rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hp.le.trans hd) hp.le)] at y
    exact (mul_le_mul_of_nonneg_right (by nlinarith : h^2 ≤ d*h) (abs_nonneg _)).trans y
  have y4 := shrink hp.le (hd.trans hu) (hy 4)
  have y4d := abs_le.mp (shrink (hp.le.trans hd) hu y4)
  have y3' := abs_le.mp y3
  have y4' := abs_le.mp y4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at y0 y1 y2 y4d y4'
  have hm : 0 ≤ M := norm_nonneg _
  rw [mul_comm, ← le_div_iff₀ (sq_pos_of_pos hp)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs, le_div_iff₀ (sq_pos_of_pos hp), ← abs_of_nonneg (sq_nonneg h),
    ← abs_mul]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    apply abs_le.mpr <;> constructor <;> linarith only [y0, y1, y2, y3', y4d, y4', hm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem combine_bound (Y : Fin 5 → E) {B : ℝ} (hb : ∀ i, ‖Y i‖ ≤ B) (x : V) :
    ‖combine Y x‖ ≤ 5 * B * ‖x‖ := by
  calc
    ‖combine Y x‖ = ‖∑ i, x i • Y i‖ := rfl
    _ ≤ ∑ i, ‖x i • Y i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 5, ‖x‖ * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm x i) (hb i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem combine_sub (Y Z : Fin 5 → V) (x : V) :
    combine (Y - Z) x = combine Y x - combine Z x := by
  simp [combine, smul_sub, Finset.sum_sub_distrib]

/-- A pointwise column error of at most h²/20 loses at most a factor two. -/
theorem stable_lower {h d : ℝ} (hp : 0 < h) (hd : h ≤ d) (hu : d ≤ 1)
    {Y : Fin 5 → V} (he : ∀ i, ‖Y i - targets h d i‖ ≤ h^2 / 20) (x : V) :
    h^2 * ‖x‖ ≤ 4 * ‖combine Y x‖ := by
  have he' : ∀ i, ‖(targets h d - Y) i‖ ≤ h^2 / 20 := by
    intro i
    rw [Pi.sub_apply, norm_sub_rev]
    exact he i
  have he'' := combine_bound _ he' x
  rw [combine_sub] at he''
  have ht := norm_sub_le (combine (targets h d) x - combine Y x) (-(combine Y x))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at ht
  linarith only [he'', ht, exact_lower hp hd hu x]

/-- Surjectivity and a linear right inverse with a uniform estimate. -/
theorem stable_inverse {h d : ℝ} (hp : 0 < h) (hd : h ≤ d) (hu : d ≤ 1)
    {Y : Fin 5 → V} (he : ∀ i, ‖Y i - targets h d i‖ ≤ h^2 / 20) :
    ∃ J : V →ₗ[ℝ] V, ∀ y, combine Y (J y) = y ∧ h^2 * ‖J y‖ ≤ 4 * ‖y‖ := by
  have hi : Function.Injective (combine Y) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hl := stable_lower hp hd hu he x
    rw [hx, norm_zero, mul_zero] at hl
    apply norm_eq_zero.mp
    exact le_antisymm (nonpos_of_mul_nonpos_right hl (sq_pos_of_pos hp)) (norm_nonneg _)
  let e := LinearEquiv.ofBijective (combine Y) ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨e.symm.toLinearMap, fun y => ?_⟩
  have hr : combine Y (e.symm y) = y := e.apply_symm_apply y
  refine ⟨hr, ?_⟩
  have hl := stable_lower hp hd hu he (e.symm y)
  rw [hr] at hl
  exact hl

/-- The same inverse coefficients work for every norm bound on the input columns. -/
theorem control_inverse {h d : ℝ} (hp : 0 < h) (hd : h ≤ d) (hu : d ≤ 1)
    (Z : Fin 5 → E) (L : E →ₗ[ℝ] V)
    (he : ∀ i, ‖L (Z i) - targets h d i‖ ≤ h^2 / 20) :
    ∃ J : V →ₗ[ℝ] V, ∀ y, L (combine Z (J y)) = y ∧
      ∀ B : ℝ, (∀ i, ‖Z i‖ ≤ B) → h^2 * ‖combine Z (J y)‖ ≤ 20 * B * ‖y‖ := by
  obtain ⟨J,hJ⟩ := stable_inverse hp hd hu (Y := fun i => L (Z i)) he
  refine ⟨J, fun y => ⟨?_, ?_⟩⟩
  · simpa [combine, map_sum] using (hJ y).1
  · intro B hb
    have hn := (norm_nonneg (Z 0)).trans (hb 0)
    calc
      h^2 * ‖combine Z (J y)‖ ≤ h^2 * (5 * B * ‖J y‖) :=
        mul_le_mul_of_nonneg_left (combine_bound Z hb _) (sq_nonneg _)
      _ = (5 * B) * (h^2 * ‖J y‖) := by ring
      _ ≤ (5 * B) * (4 * ‖y‖) :=
        mul_le_mul_of_nonneg_left (hJ y).2 (by positivity)
      _ = _ := by ring

#print axioms V
#print axioms Axis
#print axioms Tensor
#print axioms tensor
#print axioms coordinates
#print axioms targets
#print axioms directions
#print axioms combine
#print axioms tensor_coordinates
#print axioms coordinates_tensor
#print axioms screen
#print axioms target_size
#print axioms direction_distance
#print axioms target_action
#print axioms shrink
#print axioms exact_lower
#print axioms combine_bound
#print axioms combine_sub
#print axioms stable_lower
#print axioms stable_inverse
#print axioms control_inverse

end VacuumRate.Polarization

end
end PolarizationPart

section ScaledPart

/-! Scale the normal component by the reciprocal of time and the two
mixed components by the reciprocal of its square root. The screen tilt is
proportional to this square root, so the scaled five-column test is uniform. -/
noncomputable section
namespace VacuumRate.Scaled
open VacuumRate.Polarization

/-- In this file s is the positive square root of proper time. -/
def scale (s : ℝ) : V →ₗ[ℝ] V where
  toFun x := ![x 0, x 1, x 2 / s^2, x 3 / s, x 4 / s]
  map_add' x y := by funext i; fin_cases i <;> simp [add_div]
  map_smul' c x := by funext i; fin_cases i <;> simp [mul_div_assoc]

theorem scale_injective {s : ℝ} (hs : 0 < s) : Function.Injective (scale s) := by
  intro x y h
  funext i
  have hi := congrFun h i
  fin_cases i <;> simpa [scale,hs.ne'] using hi

theorem scale_targets {s : ℝ} (hs : 0 < s) (κ d : ℝ) (i : Fin 5) :
    scale s (targets (κ*s) d i) = targets κ d i := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [scale,targets,hs.ne',mul_pow] <;>
    field_simp

theorem scale_bound {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) (y : V) :
    s^2 * ‖scale s y‖ ≤ ‖y‖ := by
  rw [mul_comm, ← le_div_iff₀ (sq_pos_of_pos hs)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hi := norm_le_pi_norm y i
  have hsq : s^2 ≤ 1 := pow_le_one₀ hs.le h1
  have hsq' : s^2 ≤ s := by nlinarith
  have h₀ := mul_le_of_le_one_right (norm_nonneg (y i)) hsq
  have h₁ := mul_le_of_le_one_right (norm_nonneg (y i)) h1
  rw [le_div_iff₀ (sq_pos_of_pos hs)]
  fin_cases i <;> simp [scale,hs.ne',abs_of_pos hs] at * <;>
    field_simp <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An inverse in scaled coordinates. The inverse coefficients work
for all norm bounds on the same five columns. -/
theorem scaled_inverse {s κ d : ℝ} (hs : 0 < s)
    (hp : 0 < κ) (hd : κ ≤ d) (hu : d ≤ 1)
    (Z : Fin 5 → E) (L : E →ₗ[ℝ] V)
    (he : ∀ i, ‖scale s (L (Z i) - targets (κ*s) d i)‖ ≤ κ^2 / 20) :
    ∃ J : V →ₗ[ℝ] V, ∀ y, scale s (L (combine Z (J y))) = y ∧
      ∀ B : ℝ, (∀ i, ‖Z i‖ ≤ B) → κ^2 * ‖combine Z (J y)‖ ≤ 20 * B * ‖y‖ := by
  have he' : ∀ i, ‖(scale s).comp L (Z i) - targets κ d i‖ ≤ κ^2 / 20 := by
    intro i
    simpa only [LinearMap.comp_apply,map_sub,scale_targets hs] using he i
  exact control_inverse hp hd hu Z ((scale s).comp L) he'

theorem original_inverse {s κ d : ℝ} (hs : 0 < s) (h1 : s ≤ 1)
    (hp : 0 < κ) (hd : κ ≤ d) (hu : d ≤ 1)
    (Z : Fin 5 → E) (L : E →ₗ[ℝ] V)
    (he : ∀ i, ‖scale s (L (Z i) - targets (κ*s) d i)‖ ≤ κ^2 / 20) :
    ∃ H : V →ₗ[ℝ] E, ∀ y, L (H y) = y ∧
      ∀ B : ℝ, (∀ i, ‖Z i‖ ≤ B) → s^2 * κ^2 * ‖H y‖ ≤ 20 * B * ‖y‖ := by
  obtain ⟨J,hJ⟩ := scaled_inverse hs hp hd hu Z L he
  refine ⟨(combine Z).comp (J.comp (scale s)),fun y => ⟨scale_injective hs (hJ _).1,?_⟩⟩
  intro B hb
  have hB := (norm_nonneg _).trans (hb 0)
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left ((hJ (scale s y)).2 B hb) (sq_nonneg s))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scale_bound hs h1 y) (by positivity)

#print axioms scale
#print axioms scale_injective
#print axioms scale_targets
#print axioms scale_bound
#print axioms scaled_inverse
#print axioms original_inverse

end VacuumRate.Scaled

namespace VacuumRate.Scaled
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
end VacuumRate.Scaled

namespace VacuumRate.Scaled
open VacuumRate.Polarization

/-- Coefficients of a scalar tidal reading on a rest axis (x,y,z), in
order of the five scaled coordinates. -/
def dual (s x y z : ℝ) : V :=
  ![x^2-y^2, 2*x*y, s^2*(z^2-x^2), 2*s*x*z, 2*s*y*z]

theorem scalar_formula {s : ℝ} (hs : 0 < s) (x y z : ℝ) (w : V) :
    let u : Axis := ![x,y,z]
    dotProduct u ((tensor w).mulVec u) =
      ∑ i, dual s x y z i * (scale s w) i := by
  dsimp only
  simp [dotProduct, Matrix.mulVec, tensor, dual, scale, Fin.sum_univ_three, Fin.sum_univ_five]
  field_simp
  ring

theorem dual_size {s x y z : ℝ} (h1 : s^2 ≤ 1) (h : x^2 + y^2 + z^2 = 1) :
    (x^2+y^2+s^2)/4 ≤ ∑ i, |dual s x y z i| ∧
    ∑ i, |dual s x y z i| ≤ 5*(x^2+y^2+s^2) := by
  have h₀ : x^2 + y^2 ≤ |x^2-y^2| + |2*x*y| := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [add_sq |x^2-y^2|,sq_abs,sq_abs]
    nlinarith [mul_nonneg (abs_nonneg (x^2-y^2)) (abs_nonneg (2*x*y))]
  have h₁ : s^2 * (2*x^2 + y^2) ≤ 2*x^2 + y^2 :=
    mul_le_of_le_one_left (by positivity) h1
  have h₂ : s^2 * (x^2+y^2+z^2) = s^2 := by rw [h,mul_one]
  have h₃ : s^2 * z^2 ≤ s^2 := mul_le_of_le_one_right (sq_nonneg _)
    (by nlinarith [sq_nonneg x, sq_nonneg y])
  simp only [dual,Fin.sum_univ_five,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  constructor
  · linarith only [h₀,h₁,h₂,le_abs_self (s^2*(z^2-x^2)),sq_nonneg x,sq_nonneg y,
      abs_nonneg (s^2*(z^2-x^2)),abs_nonneg (2*s*x*z),abs_nonneg (2*s*y*z)]
  · have ha : |x^2-y^2| ≤ x^2+y^2 := by
      apply abs_le.mpr
      constructor <;> linarith [sq_nonneg x,sq_nonneg y]
    have hb : |2*x*y| ≤ x^2+y^2 := by
      apply abs_le.mpr
      constructor <;> linarith [sq_nonneg (x+y),sq_nonneg (x-y)]
    have hc : |s^2*(z^2-x^2)| ≤ s^2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
      apply mul_le_of_le_one_right (sq_nonneg _)
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    have hd : |2*s*x*z| ≤ x^2+s^2 := by
      apply abs_le.mpr
      constructor <;> linarith [sq_nonneg (x+s*z),sq_nonneg (x-s*z)]
    have he : |2*s*y*z| ≤ y^2+s^2 := by
      apply abs_le.mpr
      constructor <;> linarith [sq_nonneg (y+s*z),sq_nonneg (y-s*z)]
    linarith only [ha,hb,hc,hd,he,sq_nonneg s,sq_nonneg x,sq_nonneg y]

theorem dual_bound (a w : V) :
    |∑ i, a i * w i| ≤ (∑ i, |a i|) * ‖w‖ := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,← Real.norm_eq_abs (w i)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (abs_nonneg _)

theorem dual_attained (a : V) :
    ∃ w : V, ‖w‖ ≤ 1 ∧ (∑ i, a i * w i) = ∑ i, |a i| := by
  let w : V := fun i => if 0 ≤ a i then 1 else -1
  refine ⟨w,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    unfold w
    split <;> simp
  · apply Finset.sum_congr rfl
    intro i _
    unfold w
    split
    · next h => simp [abs_of_nonneg h]
    · next h => simp [abs_of_neg (lt_of_not_ge h)]

#print axioms dual
#print axioms scalar_formula
#print axioms dual_size
#print axioms dual_bound
#print axioms dual_attained
end VacuumRate.Scaled

end
end ScaledPart
