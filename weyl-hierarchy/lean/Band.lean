import Transport
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity

/-! Proper-time jets in a parallel frame. U converts the adapted components
to the parallel frame, rotated once to match at the marked event t.
The sign of the connection in U' = U A is included in A. -/
noncomputable section
open Filter Weyl.Transport
open scoped Topology
namespace Weyl.Band

abbrev MatrixCurve := Fin 5 → Fin 5 → ℝ → ℂ
abbrev Field := Fin 5 → ℝ → ℂ

def unitColumn (i : Fin 5) : Five := fun j => if j = i then 1 else 0

/-- The connection matrix is read on basis vectors of the five-component
space. All three scalar coefficients can vary with time. -/
structure ParallelAt (U A : MatrixCurve) (t : ℝ) : Prop where
  smoothU : ∀ (n : ℕ) j i, ContDiffAt ℝ n (U j i) t
  smoothA : ∀ (n : ℕ) j i, ContDiffAt ℝ n (A j i) t
  initial : ∀ j i, U j i t = unitColumn i j
  equation : ∀ j i, deriv (U j i) =ᶠ[𝓝 t] ∑ b, U j b * A b i
  connection : ∀ᶠ s in 𝓝 t, ∃ p q r, ∀ b i, A b i s = band p q r (unitColumn i) b

variable {U A : MatrixCurve} {t : ℝ}

theorem generator (H : ParallelAt U A t) (n : ℕ) (b i : Fin 5)
    (h : i.val + 1 < b.val ∨ b.val + 1 < i.val) :
    iteratedDeriv n (A b i) t = 0 := by
  have hz : A b i =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [H.connection] with s hs
    obtain ⟨p,q,r,he⟩ := hs
    rw [he,band_local p q r (unitColumn i) 0 b]
    · fin_cases b <;> simp [band]
    · intro j hj hj'
      simp [unitColumn, show j ≠ i by omega]
  rw [hz.iteratedDeriv_eq n,iteratedDeriv_const]
  simp

/-- The nth derivative of the frame change has bandwidth at most n.
No commutativity of the generator at different times is required. -/
theorem width (H : ParallelAt U A t) (n : ℕ) (j i : Fin 5)
    (h : i.val + n < j.val ∨ j.val + n < i.val) :
    iteratedDeriv n (U j i) t = 0 := by
  induction n using Nat.strong_induction_on generalizing j i with
  | h n ih =>
    cases n with
    | zero =>
      rw [iteratedDeriv_zero,H.initial]
      simp [unitColumn, show j ≠ i by omega]
    | succ n =>
      rw [iteratedDeriv_succ', (H.equation j i).iteratedDeriv_eq n,
        iteratedDeriv_sum (f := fun b => U j b * A b i)
          (fun b _ => (H.smoothU n j b).mul (H.smoothA n b i))]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [iteratedDeriv_mul (H.smoothU n j b) (H.smoothA n b i)]
      refine Finset.sum_eq_zero fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      by_cases hb : i.val + 1 < b.val ∨ b.val + 1 < i.val
      · rw [generator H _ b i hb,mul_zero]
      · rw [ih l hl' j b (by omega),mul_zero,zero_mul]

#print axioms generator
#print axioms width

end Weyl.Band

namespace Weyl.Band

/-- M absorbs the cap factor t^(a-3) and the input norm. The bounds on X
are for the varied field evaluated along the fixed base observer. -/
structure Bounds (U : MatrixCurve) (X : Field) (t C M h : ℝ) (k : ℕ) : Prop where
  smoothX : ∀ i, ContDiffAt ℝ k (X i) t
  scale : t = h^2
  nonneg : 0 ≤ h
  small : h ≤ 1
  frameBound : 0 ≤ C
  fieldBound : 0 ≤ M
  frame : ∀ l ≤ k, ∀ j i, ‖iteratedDeriv l (U j i) t‖ ≤ C
  field : ∀ l ≤ k, ∀ i, t^l * ‖iteratedDeriv l (X i) t‖ ≤ M * h^i.val

variable {U A : MatrixCurve} {X : Field} {t C M h : ℝ} {k : ℕ}

theorem term (H : ParallelAt U A t) (D : Bounds U X t C M h k)
    (j i : Fin 5) (l : ℕ) (hl : l ≤ k) :
    t^k * ‖iteratedDeriv l (U j i) t‖ * ‖iteratedDeriv (k-l) (X i) t‖ ≤
      C * M * h^j.val := by
  have hh := D.nonneg
  have hc := D.frameBound
  have hm := D.fieldBound
  have ht : 0 ≤ t := D.scale.symm ▸ sq_nonneg h
  by_cases hj : j.val ≤ i.val + l
  · have power : t^l * h^i.val ≤ h^j.val := by
      rw [D.scale,← pow_mul,← pow_add]
      exact pow_le_pow_of_le_one hh D.small (by omega)
    calc
      _ = ‖iteratedDeriv l (U j i) t‖ * t^l *
          (t^(k-l) * ‖iteratedDeriv (k-l) (X i) t‖) := by
        rw [show t^k = t^l * t^(k-l) by rw [← pow_add,Nat.add_sub_of_le hl]]
        ring
      _ ≤ C * t^l * (M * h^i.val) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (D.frame l hl j i) (by positivity))
          (D.field _ (by omega) i) (by positivity) (by positivity)
      _ = C * M * (t^l * h^i.val) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left power (by positivity)
  · rw [width H l j i (Or.inl (by omega)),norm_zero,mul_zero,zero_mul]
    positivity

/-- The product rule costs at most the sum of the binomial coefficients
for each input component. -/
theorem product (H : ParallelAt U A t) (D : Bounds U X t C M h k)
    (j i : Fin 5) :
    t^k * ‖iteratedDeriv k (U j i * X i) t‖ ≤
      2^k * (C * M * h^j.val) := by
  have ht : 0 ≤ t := D.scale.symm ▸ sq_nonneg h
  rw [iteratedDeriv_mul (H.smoothU k j i) (D.smoothX i)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg ht k)).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ l ∈ Finset.range (k+1), (k.choose l : ℝ) * (C * M * h^j.val) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hle : l ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      apply le_trans _ (mul_le_mul_of_nonneg_left (term H D j i l hle) (by positivity))
      exact le_of_eq (by ring)
    _ = _ := by rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]; simp

def reading (U : MatrixCurve) (X : Field) (j : Fin 5) : ℝ → ℂ :=
  ∑ i, U j i * X i

/-- Transforming the jet to the parallel frame preserves the five
weights for every derivative order k. -/
theorem parallel (H : ParallelAt U A t) (D : Bounds U X t C M h k) (j : Fin 5) :
    t^k * ‖iteratedDeriv k (reading U X j) t‖ ≤
      5 * 2^k * C * M * h^j.val := by
  have ht : 0 ≤ t := D.scale.symm ▸ sq_nonneg h
  rw [reading,iteratedDeriv_sum (f := fun i => U j i * X i)
    (fun i _ => (H.smoothU k j i).mul (D.smoothX i))]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg ht k)).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin 5, 2^k * (C * M * h^j.val) :=
      Finset.sum_le_sum fun i _ => product H D j i
    _ = _ := by simp; ring

/-- The moving-point and frame variations multiply background quantities.
An additive error at scale M h^4 after weighting the kth derivative by t^k
can be absorbed in every slot. -/
theorem variation (H : ParallelAt U A t) (D : Bounds U X t C M h k)
    (j : Fin 5) (E : ℝ → ℂ) (hs : ContDiffAt ℝ k E t)
    (he : t^k * ‖iteratedDeriv k E t‖ ≤ M * h^4) :
    t^k * ‖iteratedDeriv k (reading U X j + E) t‖ ≤
      (5 * 2^k * C + 1) * M * h^j.val := by
  have ht : 0 ≤ t := D.scale.symm ▸ sq_nonneg h
  have hr : ContDiffAt ℝ k (reading U X j) t := by
    rw [reading,Finset.sum_fn]
    exact ContDiffAt.sum (f := fun i => U j i * X i)
      (fun i _ => (H.smoothU k j i).mul (D.smoothX i))
  rw [iteratedDeriv_add hr hs]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg ht k)).trans ?_
  rw [mul_add]
  have weak := he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one D.nonneg D.small (show j.val ≤ 4 by omega)) D.fieldBound)
  exact (add_le_add (parallel H D j) weak).trans_eq (by ring)

#print axioms term
#print axioms product
#print axioms parallel
#print axioms variation
end Weyl.Band
