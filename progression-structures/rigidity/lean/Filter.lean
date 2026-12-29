import Mathlib.Tactic

/-! Algebra of the simultaneous filter in Windows.tex.
Multiplication by x^(m-1) removes the negative powers. -/
namespace ManyPeriods
open Finset

theorem cut {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    x-1 ∣ (m:R)^2*x^(m-1) -
        ∑ i ∈ range m, ∑ j ∈ range m, x^(i+(m-1-j)) := by
  have h (n : ℕ) : x-1 ∣ x^(m-1)-x^n := by
    have a := sub_dvd_pow_sub_pow x 1 (m-1)
    have b := sub_dvd_pow_sub_pow x 1 n
    simp only [one_pow] at a b
    simpa only [sub_sub_sub_cancel_right] using dvd_sub a b
  have hs : (m:R)^2*x^(m-1) = ∑ _i ∈ range m, ∑ _j ∈ range m, x^(m-1) := by
    simp [sq, mul_assoc]
  rw [hs, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  exact dvd_sum fun j _ => h _

theorem all_cuts {R I : Type*} [CommRing R] (A : Finset I) (x : R)
    (q : I → ℕ) (m : ℕ) :
    (∏ i ∈ A, (x^(q i)-1)) ∣
    ∏ i ∈ A, ((m:R)^2 * (x^(q i))^(m-1) -
      ∑ j ∈ range m, ∑ k ∈ range m, (x^(q i))^(j+(m-1-k))) :=
  prod_dvd_prod_of_dvd _ _ (fun _ _ => cut _ _)

theorem energy {I : Type*} (A : Finset I) (f : I → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    let R := 1 - ∏ i ∈ A, (1 - f i)
    0 ≤ R ∧ R ≤ 1 ∧ R^2 ≤ ∑ i ∈ A, f i := by
  classical
  have pos (i) : 0 ≤ 1-f i := sub_nonneg.mpr (hf i).2
  have lo : 0 ≤ ∏ i ∈ A, (1-f i) := prod_nonneg fun i _ => pos i
  have hi : ∏ i ∈ A, (1-f i) ≤ 1 := prod_le_one (fun i _ => pos i)
    (fun i _ => sub_le_self _ (hf i).1)
  have add : 1 - ∏ i ∈ A, (1-f i) ≤ ∑ i ∈ A, f i := by
    clear lo hi
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [prod_insert ha, sum_insert ha]
      have hs : ∏ i ∈ S, (1-f i) ≤ 1 := prod_le_one (fun i _ => pos i)
        (fun i _ => sub_le_self _ (hf i).1)
      nlinarith [(hf a).1]
  dsimp
  exact ⟨by linarith, by linarith, by nlinarith⟩

theorem ratio {I : Type*} (A : Finset I) (q d : I → ℝ)
    (hq : ∀ i, 0 < q i) (hd : ∀ i, 0 ≤ d i)
    {m Q : ℝ} (hQ : 0 < Q) (hs : ∑ i ∈ A, q i = Q)
    (h : m^2 ≤ 4 * ∑ i ∈ A, d i ^ 2) :
    ∃ i ∈ A, m/(2*Real.sqrt Q) ≤ d i / Real.sqrt (q i) := by
  have hne : A.Nonempty := by
    by_contra! he
    simp [he] at hs
    linarith
  by_contra! he
  have hc : ∑ i ∈ A, 4*Q*d i^2 < ∑ i ∈ A, m^2*q i := by
    refine sum_lt_sum_of_nonempty hne fun i hi => ?_
    have ht := (div_lt_div_iff₀ (Real.sqrt_pos.mpr (hq i))
      (show 0 < 2 * Real.sqrt Q by positivity)).mp (he i hi)
    have hp := pow_lt_pow_left₀ ht (mul_nonneg (hd i) (by positivity)) (by decide : 2 ≠ 0)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hQ.le,Real.sq_sqrt (hq i).le] at hp
    linarith
  rw [← mul_sum, ← mul_sum,hs] at hc
  nlinarith [mul_le_mul_of_nonneg_left h hQ.le]

theorem radius (L Q : ℕ) (hQ : 0 < Q) (hL : 8*Q ≤ L) :
    2*((L/(4*Q)-1)*Q) ≤ L/2 ∧ L ≤ 8*Q*(L/(4*Q)) := by
  have hp : 0 < 4*Q := by omega
  have h1 := Nat.mul_div_le L (4*Q)
  have h2 := Nat.lt_mul_div_succ L hp
  have h3 := Nat.sub_le (L/(4*Q)) 1
  constructor
  · have h4 := Nat.mul_le_mul_right Q h3
    have h5 : 4*((L/(4*Q)-1)*Q) ≤ L := by nlinarith
    omega
  · nlinarith

end ManyPeriods
#print axioms ManyPeriods.cut
#print axioms ManyPeriods.all_cuts
#print axioms ManyPeriods.energy
#print axioms ManyPeriods.ratio
#print axioms ManyPeriods.radius
