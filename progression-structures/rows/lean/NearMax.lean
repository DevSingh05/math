import Mathlib.Tactic

/-! Finite inequalities for Nearly maximal row entropy with singular spectrum.
The uniformity estimates take digit correlation and spectral inputs explicitly.
Logarithms in the final entropy bound are natural. -/

namespace NearMax
open Finset

theorem fourth (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
  nlinarith only [sq_nonneg (a^2-b^2), mul_nonneg (sq_nonneg (a-b))
    (show 0 ≤ 2*(a^2+b^2)+(a+b)^2 by positivity)]

theorem edit_cost (c d : ℝ) :
    (c+d)^4 ≤ 8*c^4+8*d^4 := by
  linarith only [fourth c d]

theorem abs_carry {a b u v : ℝ} (weight : |a| + |b| ≤ 1) :
    |a*u+b*v| ≤ max |u| |v| := by
  calc
    _ ≤ |a*u| + |b*v| := abs_add_le _ _
    _ = |a| * |u| + |b| * |v| := by rw [abs_mul,abs_mul]
    _ ≤ |a| * max |u| |v| + |b| * max |u| |v| :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
    _ = (|a| + |b|)*max |u| |v| := (add_mul _ _ _).symm
    _ ≤ max |u| |v| := mul_le_of_le_one_left ((abs_nonneg _).trans (le_max_left _ _)) weight

theorem fourth_carry {a b u v : ℝ} (weight : |a| + |b| ≤ 1) :
    (a*u+b*v)^4 ≤ u^4 + v^4 := by
  have h := abs_carry (u := u) (v := v) weight
  rcases le_total |u| |v| with hv|hu
  · rw [max_eq_right hv] at h
    have t := pow_le_pow_left₀ (abs_nonneg _) h 4
    rw [Even.pow_abs (by decide : Even 4),Even.pow_abs (by decide : Even 4)] at t
    exact t.trans (le_add_of_nonneg_left (by positivity))
  · rw [max_eq_left hu] at h
    have t := pow_le_pow_left₀ (abs_nonneg _) h 4
    rw [Even.pow_abs (by decide : Even 4),Even.pow_abs (by decide : Even 4)] at t
    exact t.trans (le_add_of_nonneg_right (by positivity))

theorem shifted_mean {b X Y u : ℝ} (hu : |u| ≤ 1) :
    |b*Y-b*u*X| ≤ |b| * (|Y| + |X|) := by
  rw [show b*Y-b*u*X=b*(Y-u*X) by ring,abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hu)

theorem distinct_quotients {Q q : ℕ} (hQ : 0 < Q) (hq : Q ≤ q) :
    StrictMono (fun k : ℕ => k*q/Q) := by
  intro i j hij
  apply Nat.lt_of_succ_le
  refine (Nat.le_div_iff_mul_le hQ).mpr ?_
  calc
    _ = i*q/Q*Q+Q := by rw [Nat.succ_mul]
    _ ≤ i*q+q := Nat.add_le_add (Nat.div_mul_le_self _ _) hq
    _ = (i+1)*q := (Nat.succ_mul i q).symm
    _ ≤ j*q := Nat.mul_le_mul_right _ hij

theorem count_positions {Q B R q : ℕ} (hq : 0 < q) (s : Finset ℕ)
    (hs : ∀ k ∈ s, 1 ≤ k ∧ k < R ∧ k*q < B*Q) :
    s.card ≤ R ∧ s.card*q ≤ B*Q := by
  have sub : s ⊆ range R := fun k hk => mem_range.mpr (hs k hk).2.1
  have sub' : s ⊆ Icc 1 (B*Q/q) := by
    intro k hk
    exact mem_Icc.mpr ⟨(hs k hk).1,(Nat.le_div_iff_mul_le hq).mpr (hs k hk).2.2.le⟩
  constructor
  · simpa using card_le_card sub
  · apply (Nat.le_div_iff_mul_le hq).mp
    simpa [Nat.card_Icc] using card_le_card sub'

theorem quotient_weight {Q B q : ℕ} (hQ : 0 < Q) (hq : Q ≤ q)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k ∧ k*q < B*Q)
    (f : ℕ → ℝ) {a : ℕ} (ha : a ≤ 1) :
    ∑ k ∈ s, (f (k*q/Q+a))^4 ≤ ∑ i ∈ Icc 1 B, (f i)^4 := by
  let g := fun k => k*q/Q+a
  have inj : Function.Injective g := by
    intro x y h
    exact (distinct_quotients hQ hq).injective (Nat.add_right_cancel h)
  have sub : s.image g ⊆ Icc 1 B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have lo : 1 ≤ x*q/Q := (Nat.le_div_iff_mul_le hQ).mpr (by
      rw [one_mul]; exact hq.trans (Nat.le_mul_of_pos_left _ (hs x hx).1))
    have hi : x*q/Q < B := (Nat.div_lt_iff_lt_mul hQ).mpr (hs x hx).2
    simp only [mem_Icc,g]
    omega
  have t := sum_le_sum_of_subset_of_nonneg (f := fun i => (f i)^4) sub
    (fun i _ _ => by positivity)
  rw [sum_image inj.injOn] at t
  exact t

theorem row_energy {Q B q : ℕ} (hQ : 0 < Q) (hq : Q ≤ q)
    (s : Finset ℕ) (hs : ∀ k ∈ s, 1 ≤ k ∧ k*q < B*Q)
    (f a b r : ℕ → ℝ) (h : ∀ k ∈ s, |a k| + |b k| ≤ 1)
    (corr : ∀ k ∈ s, r k = a k*f (k*q/Q)+b k*f (k*q/Q+1)) :
    (∑ k ∈ s, r k ^ 2)^2 ≤ s.card * (2 * ∑ i ∈ Icc 1 B, f i^4) := by
  have energy : ∑ k ∈ s, r k^4 ≤ 2 * ∑ i ∈ Icc 1 B, f i^4 := by
    calc
      _ ≤ ∑ k ∈ s, (f (k*q/Q)^4 + f (k*q/Q+1)^4) := by
        apply sum_le_sum
        intro k hk
        rw [corr k hk]
        exact fourth_carry (h k hk)
      _ ≤ _ := by
        rw [sum_add_distrib,two_mul]
        exact add_le_add (quotient_weight hQ hq s hs f (a:=0) (by decide))
          (quotient_weight hQ hq s hs f (a:=1) (by decide))
  have t := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => r i ^ 2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,←pow_mul] at t
  exact t.trans (mul_le_mul_of_nonneg_left energy (by positivity))

theorem entropy_gap {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (total : ∑ i, p i = 1) {R : ℝ} (hR : 0 < R) :
    Real.log R + (∑ i, p i * Real.log (p i)) ≤ R * (∑ i, p i ^ 2) - 1 := by
  have h : (∑ i, (p i * Real.log R + p i * Real.log (p i))) ≤
      ∑ i, (R * p i ^ 2 - p i) := by
    apply sum_le_sum
    intro i _
    have t := Real.log_le_sub_one_of_pos (mul_pos hR (hp i))
    rw [Real.log_mul hR.ne' (hp i).ne'] at t
    linarith only [mul_le_mul_of_nonneg_left t (hp i).le]
  rw [sum_add_distrib, ←sum_mul, sum_sub_distrib, ←mul_sum, total, one_mul] at h
  exact h

/-- A finite second moment estimate for the large fourth norm event.
The variable is scaled so that the threshold is one. -/
theorem positive_part {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (good : Finset ι)
    (h : ∀ i ∉ good, x i ≤ 1)
    (hmean : (Fintype.card ι : ℝ)*2 ≤ ∑ i, x i) :
    (Fintype.card ι : ℝ)^2 ≤ good.card * ∑ i, x i^2 := by
  classical
  have m : (Fintype.card ι : ℝ) ≤ ∑ i ∈ good, x i := by
    have t : ∑ i ∈ univ \ good, x i ≤ Fintype.card ι := by
      have e := sum_le_card_nsmul (univ \ good) x 1 (fun i hi => h i (mem_sdiff.mp hi).2)
      rw [nsmul_eq_mul,mul_one] at e
      refine e.trans ?_
      exact_mod_cast card_le_univ (univ \ good)
    rw [←sum_sdiff (subset_univ good)] at hmean
    linarith
  have u := sum_mul_sq_le_sq_mul_sq good (fun _ => (1:ℝ)) x
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at u
  refine (pow_le_pow_left₀ (by positivity) m 2).trans (u.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ good) (fun i _ _ => sq_nonneg _))
    (by positivity)

/-- Every reading at step q at least the tile length Q uses a fresh tile. -/
theorem fresh_tile {Q q : ℕ} (hQ : 0 < Q) (hq : Q ≤ q) (start : ℕ) :
    StrictMono (fun k : ℕ => (start+k*q)/Q) := by
  intro i j hij
  apply Nat.lt_of_succ_le
  refine (Nat.le_div_iff_mul_le hQ).mpr ?_
  calc
    _ = (start+i*q)/Q*Q+Q := by rw [Nat.succ_mul]
    _ ≤ start+i*q+q := Nat.add_le_add (Nat.div_mul_le_self _ _) hq
    _ = start+(i+1)*q := by rw [Nat.succ_mul,Nat.add_assoc]
    _ ≤ start+j*q := Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

/-- Two starts whose tested intervals are separated by a tile length
read disjoint sets of tile signs. -/
theorem independent_tiles {Q q R start stop i j : ℕ}
    (hQ : 0 < Q) (hi : i < R) (gap : start+(R-1)*q+Q ≤ stop) :
    (start+i*q)/Q < (stop+j*q)/Q := by
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le hQ).mpr
  rw [Nat.succ_mul]
  refine le_trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _) ?_
  have hm := Nat.mul_le_mul_right q (show i ≤ R-1 by omega)
  omega

/-- Relative upper bounds on cell masses suffice for the row lower bound.
Here n is the number of possible words. -/
theorem shannon_lower {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (total : ∑ i, p i = 1) {n δ : ℝ} (hn : 0 < n) (hd : 0 ≤ δ)
    (near : ∀ i, p i ≤ (1+δ)/n) :
    Real.log n - Real.log (1+δ) ≤ -(∑ i, p i * Real.log (p i)) := by
  have h : ∑ i, p i * Real.log (p i) ≤
      ∑ i, p i * (Real.log (1+δ)-Real.log n) := by
    apply sum_le_sum
    intro i _
    have t := Real.log_le_log (hp i) (near i)
    rw [Real.log_div (by positivity) hn.ne'] at t
    exact mul_le_mul_of_nonneg_left t (hp i).le
  rw [← sum_mul,total,one_mul] at h
  linarith

#print axioms fresh_tile
#print axioms independent_tiles
#print axioms shannon_lower
#print axioms positive_part
#print axioms fourth
#print axioms edit_cost
#print axioms abs_carry
#print axioms fourth_carry
#print axioms shifted_mean
#print axioms distinct_quotients
#print axioms count_positions
#print axioms quotient_weight
#print axioms row_energy
#print axioms entropy_gap
end NearMax
