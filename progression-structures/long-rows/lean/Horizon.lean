import Mathlib.Tactic

/-! Finite estimates for Walsh expansion across progression lengths. -/
namespace LengthThreshold
open Finset

/-- A pair of centred grids sharing the origin has at most B further
points when the span is B least common multiples. -/
theorem spacing {d e u v B : ℕ}
    (hd : 0 < d) (he : 0 < e)
    (h₁ : B * Nat.lcm d e ≤ u*d) (h₂ : B * Nat.lcm d e ≤ v*e) :
    B*e ≤ u*Nat.gcd d e ∧ B*d ≤ v*Nat.gcd d e ∧
      B^2*(d*e) ≤ u*v*(Nat.gcd d e)^2 := by
  have a := Nat.mul_le_mul_right (Nat.gcd d e) h₁
  have b := Nat.mul_le_mul_right (Nat.gcd d e) h₂
  rw [mul_assoc, Nat.lcm_mul_gcd] at a b
  have h : B*e ≤ u*Nat.gcd d e := by
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [a]
  have k : B*d ≤ v*Nat.gcd d e := by
    apply Nat.le_of_mul_le_mul_left _ he
    linarith only [b]
  exact ⟨h,k, by linarith only [Nat.mul_le_mul h k]⟩

/-- Keeping only the subsets of a smaller grid costs at most the
ratio of unordered pair counts, in every degree at least two. -/
theorem fraction {Q n r : ℕ} (hr : 2 ≤ r) (hn : Q ≤ n) :
    Q.choose r * n.choose 2 ≤ n.choose r * Q.choose 2 := by
  have hp : 0 < r.choose 2 := Nat.choose_pos hr
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [mul_right_comm (Q.choose r), mul_right_comm (n.choose r),
      Nat.choose_mul hr, Nat.choose_mul hr]
  have h := Nat.choose_le_choose (r-2) (Nat.sub_le_sub_right hn 2)
  linarith only [Nat.mul_le_mul_left (Q.choose 2 * n.choose 2) h]

theorem restricted_mass (s : Finset ℕ) (w : ℕ → ℝ) {Q n : ℕ}
    (hw : ∀ r ∈ s, 0 ≤ w r) (hs : ∀ r ∈ s, 2 ≤ r) (hn : Q ≤ n) :
    (∑ r ∈ s, (Q.choose r : ℝ)*w r)*(n.choose 2 : ℝ) ≤
    (∑ r ∈ s, (n.choose r : ℝ)*w r)*(Q.choose 2 : ℝ) := by
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun r hr => ?_
  rw [mul_right_comm,mul_right_comm (n.choose r : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fraction (hs r hr) hn) (hw r hr)

theorem pair_scale {B n : ℝ} (hb : 1 ≤ B) (hn : 2 ≤ n) :
   (1+B)*B / (n*(n-1)) ≤ 4*B^2/n^2 := by
  have hp : 0 < n-1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1+B)*B ≤ 2*B^2 := by nlinarith
  have h2 : n^2 ≤ 2*(n*(n-1)) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg n),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg B)]

/-- Summing the harmonic errors for many chosen tests against one
common vector. -/
theorem harmonic {I J : Type*} (s : Finset I) (r : Finset J)
    (c : J → ℝ) (v : I → J → ℝ) (a : I → ℝ)
    (hc : ∑ j ∈ r, c j^2 ≤ 1) :
    (∑ i ∈ s, a i * (∑ j ∈ r, c j * v i j))^2 ≤
       ∑ i ∈ s, ∑ k ∈ s, a i * a k * (∑ j ∈ r, v i j * v k j) := by
  let w (j : J) := ∑ i ∈ s, a i * v i j
  have hl : ∑ i ∈ s, a i * (∑ j ∈ r, c j * v i j) =
              ∑ j ∈ r, c j * w j := by
    unfold w
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have hh : ∑ j ∈ r, w j^2 =
       ∑ i ∈ s, ∑ k ∈ s, a i * a k * (∑ j ∈ r, v i j * v k j) := by
    unfold w
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  rw [hl,← hh]
  apply (sum_mul_sq_le_sq_mul_sq r c w).trans
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hc (show 0 ≤ ∑ j ∈ r, w j^2 by positivity)

theorem response {a η t m q β b : ℝ} (ha : 2*η < a) (hβ : t ≤ β)
    (hq : 0 < q)
    (hr : (a-η)*m*β*q ≤ (a-2*η)*m*t*q + 2*m*b) (hη : 0 < η) (hpos : 0 < m) :
    η*t*q/2 ≤ b := by
  apply le_of_mul_le_mul_left _ hpos
  have hp : 0 < a-η := by linarith
  have hn : 0 ≤ (a-η)*m*q := by positivity
  linarith only [hr,mul_le_mul_of_nonneg_left hβ hn]

theorem residue_sum {I : Type*} (s : Finset I) (u : I → ℂ) (a : ℂ)
    (h : ∀ i ∈ s, ‖u i‖ ≤ 1) :
    ‖∑ i ∈ s, a * u i‖ ≤ (s.card:ℝ) * ‖a‖ := by
  apply (norm_sum_le _ _).trans
  have hh : ∀ i ∈ s, ‖a * u i‖ ≤ ‖a‖ := by
    intro i hi
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (h i hi)
  simpa using (sum_le_sum hh)

end LengthThreshold
#print axioms LengthThreshold.spacing
#print axioms LengthThreshold.fraction
#print axioms LengthThreshold.restricted_mass
#print axioms LengthThreshold.pair_scale
#print axioms LengthThreshold.harmonic
#print axioms LengthThreshold.response
#print axioms LengthThreshold.residue_sum
