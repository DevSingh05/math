import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section RicciPart

/-! Null curvature symbols and compact correction identities. -/
noncomputable section
namespace VacuumRate.Ricci

abbrev Axis := Fin 3 → ℝ
abbrev Tensor := Fin 4 → Fin 4 → ℝ
def η : Fin 4 → ℝ := Fin.cons (-1) fun _ => 1
def k (n : Axis) : Fin 4 → ℝ := Fin.cons (-1) n
def q (n : Axis) (M : Tensor) (j : Fin 4) := ∑ i, η i * k n i * M i j
def tr (M : Tensor) := ∑ i, η i * M i i

/-- The covector is ω times (-1,n) with Lorentzian signature (-,+,+,+). -/
def curvature (ω : ℝ) (n : Axis) (M : Tensor) (a b c d : Fin 4) :=
  ω^2 / 2 * (k n c * k n b * M a d + k n d * k n a * M b c -
    k n c * k n a * M b d - k n d * k n b * M a c)

def ric (ω : ℝ) (n : Axis) (M : Tensor) (b d : Fin 4) :=
  ∑ i, η i * curvature ω n M i b i d

def scalar (ω : ℝ) (n : Axis) (M : Tensor) := tr (ric ω n M)
def electric (ω : ℝ) (n : Axis) (M : Tensor) (i j : Fin 3) :=
  curvature ω n M 0 i.succ 0 j.succ

variable {n : Axis} {M : Tensor} (ω : ℝ)

theorem null (hn : (∑ i, n i ^ 2) = 1) : (∑ i, η i * k n i ^ 2) = 0 := by
  rw [Fin.sum_univ_succ]
  simp [η,k,hn]

theorem ric_symbol (hn : (∑ i, n i ^ 2) = 1) (hM : ∀ i j, M i j = M j i)
    (b d : Fin 4) :
    ric ω n M b d = ω^2 / 2 * (k n b * q n M d + k n d * q n M b -
        k n b * k n d * tr M) := by
  have h : ric ω n M b d = ω^2 / 2 * (k n b * q n M d + k n d * q n M b -
        k n b * k n d * tr M - (∑ i, η i * k n i ^ 2) * M b d) := by
    simp only [ric,q,tr,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold curvature
    rw [hM b i]
    ring1
  rw [h,null hn,zero_mul,sub_zero]

theorem scalar_symbol (hn : (∑ i, n i ^ 2) = 1) (hM : ∀ i j, M i j = M j i) :
    scalar ω n M = ω^2 * (q n M 0 + ∑ j : Fin 3, n j * q n M j.succ) := by
  have h : scalar ω n M = ω^2 * (∑ i, η i * k n i * q n M i) -
      ω^2 / 2 * (∑ i, η i * k n i ^ 2) * tr M := by
    unfold scalar
    rw [tr]
    simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ric_symbol ω hn hM]
    ring1
  rw [h,null hn,mul_zero,zero_mul,sub_zero,Fin.sum_univ_succ]
  simp [η,k]

theorem electric_symbol (hn : (∑ i, n i ^ 2) = 1)
    (i : Fin 3) :
    (∑ j, n j * electric ω n M j i) =
      ω^2 / 2 * (-q n M i.succ - n i * q n M 0) := by
  have h : (∑ j, n j * electric ω n M j i) =
      ω^2 / 2 * (-(∑ j, n j ^ 2) * (M 0 i.succ + n i * M 0 0) -
        (∑ j : Fin 3, n j * M j.succ i.succ) -
        n i * (∑ j : Fin 3, n j * M j.succ 0)) := by
    simp only [← Finset.sum_neg_distrib,Finset.mul_sum,Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [electric,curvature,k]
    ring1
  rw [h,hn]
  have hq (j : Fin 4) : q n M j = M 0 j + ∑ l : Fin 3, n l * M l.succ j := by
    unfold q
    rw [Fin.sum_univ_succ]
    simp [η,k]
  rw [hq,hq]
  ring1

theorem axial (hn : (∑ i, n i ^ 2) = 1) (hM : ∀ i j, M i j = M j i) :
    (∑ i, n i * (∑ j, n j * electric ω n M j i)) = - scalar ω n M / 2 := by
  calc
    _ = ω^2 / 2 * (-(∑ i : Fin 3, n i * q n M i.succ) - (∑ i, n i ^ 2) * q n M 0) := by
      simp only [← Finset.sum_neg_distrib,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum,electric_symbol ω hn]
      ring
    _ = _ := by rw [scalar_symbol ω hn hM,hn]; ring

theorem mixed (hn : (∑ i, n i ^ 2) = 1) (hM : ∀ i j, M i j = M j i) (i : Fin 3) :
    (∑ j, n j * electric ω n M j i) = ric ω n M 0 i.succ -
      n i * ((∑ j : Fin 3, n j * ric ω n M 0 j.succ) + scalar ω n M / 2) := by
  have h : (∑ j : Fin 3, n j * ric ω n M 0 j.succ) =
      ω^2 / 2 * (-(∑ j : Fin 3, n j * q n M j.succ) +
        (∑ j, n j ^ 2) * (q n M 0 + tr M)) := by
    simp only [← Finset.sum_neg_distrib,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [ric_symbol ω hn hM]
    simp [k]
    ring1
  rw [h,hn,electric_symbol ω hn,scalar_symbol ω hn hM,ric_symbol ω hn hM]
  simp [k]
  ring1

#print axioms null
#print axioms ric_symbol
#print axioms scalar_symbol
#print axioms electric_symbol
#print axioms axial
#print axioms mixed

/-- Size of a linear contraction with one direction error of size h. -/
theorem one_slot {p v : Axis} {h B : ℝ} (hp : ∀ j, |p j| ≤ h)
    (hv : ∀ j, |v j| ≤ B) : |∑ j, p j * v j| ≤ 3 * h * B := by
  calc
    _ ≤ ∑ j, |p j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, h * B := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hp j) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hp j))
    _ = _ := by simp [mul_assoc]

theorem two_slots {p : Axis} {E : Fin 3 → Fin 3 → ℝ} {h B : ℝ}
    (hp : ∀ j, |p j| ≤ h) (hE : ∀ i j, |E i j| ≤ B) :
    |∑ i, p i * (∑ j, p j * E i j)| ≤ 9 * h^2 * B := by
  have hv (i : Fin 3) : |∑ j, p j * E i j| ≤ 3 * h * B := one_slot hp (hE i)
  exact (one_slot hp hv).trans (le_of_eq (by ring))

theorem split_axis (n p : Axis) (E : Fin 3 → Fin 3 → ℝ) :
    (∑ i, (n i + p i) * (∑ j, (n j + p j) * E i j)) =
    (∑ i, n i * (∑ j, n j * E i j)) + (∑ i, n i * (∑ j, p j * E i j)) +
    (∑ i, p i * (∑ j, n j * E i j)) + (∑ i, p i * (∑ j, p j * E i j)) := by
  simp only [add_mul,mul_add,Finset.sum_add_distrib]
  ring1

/-- Pair e_i ⊙ e_j with test covectors z and ξ. -/
def sym (i j : Fin 3) (z ξ : Axis) := (z i * ξ j + z j * ξ i) / 2

theorem double_div (i j : Fin 3) (ξ : Axis) : sym i j ξ ξ = ξ i * ξ j := by
  unfold sym
  ring1

/-- The divergence of a symmetric first-order symbol gives e_i ξ_j ξ_k.
Test against any z, including coincident coordinate indices. -/
theorem single_div (i j l : Fin 3) (z ξ : Axis) :
    sym i j z ξ * ξ l + sym i l z ξ * ξ j - sym j l z ξ * ξ i = z i * ξ j * ξ l := by
  unfold sym
  ring1

#print axioms one_slot
#print axioms two_slots
#print axioms split_axis
#print axioms double_div
#print axioms single_div

/-- The two quadratic projectors of the compact seed produce a
fourth-order symbol. They use the Euclidean slice coordinates. -/
def proj (ξ z : Axis) : Axis := (∑ j, ξ j ^ 2) • z - (∑ j, ξ j * z j) • ξ

def seed (T : Axis →ₗ[ℝ] Axis →ₗ[ℝ] ℝ) (ξ z w : Axis) : ℝ := T (proj ξ z) (proj ξ w)

theorem seed_div (T : Axis →ₗ[ℝ] Axis →ₗ[ℝ] ℝ) (ξ z : Axis) : seed T ξ z ξ = 0 := by
  have h : proj ξ ξ = 0 := by simp [proj,pow_two]
  simp [seed,h]

theorem seed_at_normal (T : Axis →ₗ[ℝ] Axis →ₗ[ℝ] ℝ) (hn : (∑ j, n j ^ 2) = 1)
    (hL : ∀ z, T z n = 0) (hR : T n = 0) (z w : Axis) :
    seed T n z w = T z w := by
  simp [seed,proj,hn,hR,hL]

#print axioms seed_div
#print axioms seed_at_normal

end VacuumRate.Ricci

end
end RicciPart
