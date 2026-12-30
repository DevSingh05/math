import Mathlib.Tactic

/-! Finite calculations for the Hecke average and its row entropy consequence.
The modular spectral estimate and measure theoretic inputs are external. -/

namespace FlatRows
open Finset

/-- The weight in the square of the normalized Hecke operator. -/
theorem square_weight {n s : ℝ} (hs : s ≠ 0) (hn : n ≠ 0) :
    (1/s) * (1/(n/s)^2) = s/n^2 := by
  field_simp

theorem triangular_index {a d x y b : ℝ} (ad : a ≠ 0) (dd : d ≠ 0) :
    (a*x+b)/(a*d/a) = (a*x+b)/d ∧ a*y/(a*d/a) = a*y/d ∧
      1/(a*d)*d = 1/a := by
  constructor
  · field_simp
  constructor <;> field_simp

/-- A scaled continued-fraction branch after removing the integer translate. -/
theorem mobius_split {a b c d q T t : ℝ}
    (det : a*d-b*c = 1) (hT : T ≠ 0) (hd : d ≠ 0) (hj : c*t+d ≠ 0) :
    q * ((a*t+b)/(c*t+d)) =
      q*b/d + q/T^2 * (t/((d/T)*(d/T+(c/T)*t))) := by
  have h : d/T+c/T*t = (c*t+d)/T := by ring
  have hg : (a*t+b)/(c*t+d)-b/d=t/((c*t+d)*d) := by
    rw [div_sub_div _ _ hj hd]
    congr 1
    linear_combination t*det
  rw [h,show (a*t+b)/(c*t+d) = b/d + t/((c*t+d)*d) by linarith [hg]]
  rw [mul_add, ← mul_div_assoc]
  congr 1
  generalize c*t+d = x
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

/-- The coordinate change in the unit tangent bundle. -/
theorem inverse_branch {a b c d T τ : ℝ} (det : a*d-b*c = 1)
    (hT : T ≠ 0) (hd : d ≠ 0) :
    (!![d, -b; -c, a] : Matrix (Fin 2) (Fin 2) ℝ) *
    !![1/T, τ*T; 0, T] =
    !![d/T, d/T*(T^2*(τ-b/d)); -(c/T), (d/T)⁻¹-c/T*(T^2*(τ-b/d))] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> first | linear_combination det | ring

theorem translate {q x j b d T : ℝ} (hq : q ≠ 0) (hT : T ≠ 0) :
    x - q/T^2 * (T^2*((x+j)/q-b/d)) = q*b/d-j := by
  field_simp
  ring

theorem translate_unique {r s : ℝ} {m n : ℤ}
    (hr : r ∈ Set.Ico (0:ℝ) 1) (hs : s ∈ Set.Ico (0:ℝ) 1)
    (h : r-m = s-n) : m = n ∧ r = s := by
  rcases hr with ⟨hr,hr'⟩
  rcases hs with ⟨hs,hs'⟩
  have a : m < n+1 := by exact_mod_cast (by linarith : (m:ℝ) < n+1)
  have b : n < m+1 := by exact_mod_cast (by linarith : (n:ℝ) < m+1)
  have e : m=n := by omega
  rw [e] at h
  exact ⟨e,by linarith⟩

theorem scaled_argument {s D t : ℝ} (d : D ≠ 0) :
    t/(D*(D+s*D*t)) = D⁻¹^2 * (t/(1+s*t)) := by
  rw [show D+s*D*t=D*(1+s*t) by ring]
  field_simp

theorem difference {s t u : ℝ} (h : 1+s*t ≠ 0) (k : 1+s*u ≠ 0) :
    t/(1+s*t)-u/(1+s*u) = (t-u)/((1+s*t)*(1+s*u)) := by
  rw [div_sub_div _ _ h k]
  congr 1
  ring

theorem fejer_loss {P mass err : ℝ} (h : P^2 ≤ mass + P*err) :
    P^2 ≤ 2*mass + err^2 := by
  nlinarith [sq_nonneg (P-err)]

theorem exponent_savings {B δ : ℝ}
    (h : (B+1)*(1-δ) ≤ 1/1000) (k : 99/100 ≤ δ) :
    (B+1)*(1-δ)-δ/200 ≤ -(1/400) ∧
    (B+1)*(1-δ)-1/10+(33/4)/100 ≤ -(1/400) := by
  constructor <;> linarith

variable {I : Type*} [Fintype I]

/-- The Fejer comparison for finitely supported measures. -/
theorem positive_energy (f : I → I → ℝ) (μ ν : I → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (hm : ∀ i, 0 ≤ μ i) (h : ∀ i, μ i ≤ ν i) :
    ∑ i, ∑ j, f i j * μ i * μ j ≤ ∑ i, ∑ j, f i j * μ i * ν j := by
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h j) (mul_nonneg (hf i j) (hm i))

theorem single_entropy {a R : ℝ} (ha : 0 ≤ a) (hr : 0 < R) :
    a * Real.log R + a * Real.log a ≤ R * a^2 - a := by
  rcases ha.eq_or_lt with e|hp
  · simp [← e]
  have h := Real.log_le_sub_one_of_pos (mul_pos hr hp)
  rw [Real.log_mul hr.ne' hp.ne'] at h
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

theorem row_entropy {R S : ℝ} (p : I → ℝ) (h : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1) (r : 0 < R)
    (purity : R * ∑ i, (p i)^2 ≤ 1 + 2*S) :
    Real.log R + ∑ i, p i * Real.log (p i) ≤ 2*S := by
  have a := sum_le_sum (s := univ) (fun i _ => single_entropy (h i) r)
  rw [sum_add_distrib, ← sum_mul,sum_sub_distrib, ← mul_sum,mass,one_mul] at a
  linarith

/-- Frequencies surviving the conditional averaging over a lift. -/
theorem lift_indices {h q g k : ℕ} (hg : 0 < g) (hh : 0 < h)
    (cop : Nat.Coprime h q) (div : g*h ∣ k*(g*q)) :
    ∃ j ≤ k, k = h*j ∧ k*(g*q)/(g*h) = j*q := by
  rw [show k*(g*q)=g*(k*q) by ring, Nat.mul_dvd_mul_iff_left hg] at div
  obtain ⟨j,rfl⟩ := cop.dvd_of_dvd_mul_right div
  refine ⟨j,?_,rfl,?_⟩
  · exact Nat.le_mul_of_pos_left _ hh
  · rw [show h*j*(g*q)=(g*h)*(j*q) by ring, Nat.mul_div_cancel_left _ (by positivity)]

theorem lift_threshold {h q g b : ℕ} (hg : g ≤ h) (h2 : h^2 ≤ g*q) (gpos : 0 < g) :
    (g*q)^b ≤ q^(2*b) := by
  rw [pow_mul]
  have h3 := (Nat.pow_le_pow_left hg 2).trans h2
  rw [pow_two] at h3
  have gq : g ≤ q := Nat.le_of_mul_le_mul_left h3 gpos
  exact Nat.pow_le_pow_left (by rw [pow_two]; exact Nat.mul_le_mul_right _ gq) _

/-- The positive weights used in the lift and Fourier-mode mixtures. -/
theorem mix (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∑ i, w i = 1) :
    (∑ i, w i*x i)^2 ≤ ∑ i, w i*(x i)^2 := by
  let m := ∑ i, w i*x i
  have nonneg : 0 ≤ ∑ i, w i*(x i)^2 - 2*m * ∑ i, w i*x i + m^2 * ∑ i, w i := by
    rw [mul_sum _ _ (2*m), mul_sum _ _ (m^2),← sum_sub_distrib,← sum_add_distrib]
    exact sum_nonneg fun i _ => by
      rw [show w i*x i ^ 2 - 2*m*(w i*x i) + m^2*w i = w i*(x i-m)^2 by ring]
      exact mul_nonneg (hw i) (sq_nonneg _)
  rw [h,mul_one] at nonneg
  unfold m at nonneg
  linarith

theorem mix_energy {J : Type*} [Fintype J] (w : I → ℝ) (x : I → J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1) :
    ∑ j, (∑ i, w i*x i j)^2 ≤ ∑ i, w i* ∑ j, x i j ^ 2 := by
  calc
    _ ≤ ∑ j, ∑ i, w i*x i j ^ 2 :=
      sum_le_sum fun j _ => mix w (fun i => x i j) hw h
    _ = _ := by rw [sum_comm]; simp_rw [mul_sum]

#print axioms lift_indices
#print axioms lift_threshold
#print axioms mix
#print axioms mix_energy
#print axioms square_weight
#print axioms triangular_index
#print axioms mobius_split
#print axioms inverse_branch
#print axioms translate
#print axioms translate_unique
#print axioms scaled_argument
#print axioms difference
#print axioms fejer_loss
#print axioms exponent_savings
#print axioms positive_energy
#print axioms single_entropy
#print axioms row_entropy
end FlatRows
