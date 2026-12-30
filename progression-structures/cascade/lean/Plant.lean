import Mathlib.Tactic

/-! A nonzero value of a word polynomial at a d-th root of unity
supplies a row that can be amplified by signed copies of the word.
The conclusion gives every term of one ordinary progression. -/
namespace TilePlant
open Finset

def row (w : ℕ → ℤ) (Q d r i : ℕ) : ℤ :=
  ∑ j ∈ range Q, if (i * Q + j) % d = r then w j else 0

def tile (w s : ℕ → ℤ) (Q n : ℕ) : ℤ :=
  s (n / Q) * w (n % Q)

def orient (x : ℤ) : ℤ := if x < 0 then -1 else 1

theorem power_residue {z : ℂ} {d : ℕ} (h : z ^ d = 1) (j : ℕ) :
    z ^ j = z ^ (j % d) := by
  calc
    _ = z ^ (j % d + d * (j / d)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem decompose (w : ℕ → ℤ) (Q : ℕ) {d : ℕ} (hd : 0 < d)
    {z : ℂ} (hz : z ^ d = 1) :
    (∑ j ∈ range Q, (w j : ℂ) * z ^ j) =
      ∑ r ∈ range d, (row w Q d r 0 : ℂ) * z ^ r := by
  simp only [row, zero_mul, zero_add, Int.cast_sum, Int.cast_ite, Int.cast_zero, sum_mul,
    ite_mul, zero_mul]
  rw [sum_comm (s := range d)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq, if_pos (mem_range.mpr (Nat.mod_lt _ hd)), power_residue hz j]

theorem find_row (w : ℕ → ℤ) (Q : ℕ) {d : ℕ} (hd : 0 < d)
    {z : ℂ} (hz : z ^ d = 1)
    (hw : (∑ j ∈ range Q, (w j : ℂ) * z ^ j) ≠ 0) :
    ∃ r < d, row w Q d r 0 ≠ 0 := by
  by_contra! h
  apply hw
  rw [decompose w Q hd hz]
  exact sum_eq_zero fun i hi => by rw [h i (mem_range.mp hi), Int.cast_zero, zero_mul]

theorem groups {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ) :
    (∑ n ∈ range (a * b), f n) = ∑ i ∈ range a, ∑ j ∈ range b, f (i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem orientation (x : ℤ) : orient x = 1 ∨ orient x = -1 := by
  unfold orient
  split <;> simp

theorem oriented (x : ℤ) : orient x * x = |x| := by
  unfold orient
  split
  · rename_i h
    rw [neg_one_mul, abs_of_neg h]
  · rename_i h
    rw [one_mul, abs_of_nonneg (le_of_not_gt h)]

theorem unpack (w s : ℕ → ℤ) {Q : ℕ} (hQ : 0 < Q) (d r m : ℕ) :
    (∑ n ∈ range (m*Q), if n % d = r then tile w s Q n else 0) =
      ∑ i ∈ range m, s i * row w Q d r i := by
  rw [groups]
  refine sum_congr rfl fun i _ => ?_
  rw [row, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hh : (i*Q+j)/Q=i := by
    rw [Nat.mul_comm i, Nat.mul_add_div hQ, Nat.div_eq_of_lt hj', Nat.add_zero]
  simp only [tile, hh, Nat.mul_add_mod_of_lt hj', mul_ite, mul_zero]

theorem intact (f : ℕ → ℤ) (L : ℕ) {d r : ℕ} (h : r < d) :
    (∑ n ∈ range (L*d), if n % d = r then f n else 0) =
      ∑ j ∈ range L, f (r+j*d) := by
  rw [groups]
  refine sum_congr rfl fun i _ => ?_
  have e : (∑ j ∈ range d, if (i*d+j)%d = r then f (i*d+j) else 0) =
      ∑ j ∈ range d, if j = r then f (i*d+j) else 0 :=
    sum_congr rfl fun j hj => by rw [Nat.mul_add_mod_of_lt (mem_range.mp hj)]
  rw [e, sum_ite_eq', if_pos (mem_range.mpr h), Nat.add_comm (i*d)]

theorem same_residue (w : ℕ → ℤ) (Q d r k i : ℕ) :
    row w Q d r (k*d+i) = row w Q d r i := by
  unfold row
  refine sum_congr rfl fun j _ => ?_
  rw [show (k*d+i)*Q+j = d*(k*Q)+(i*Q+j) by ring, Nat.mul_add_mod]

theorem repeat_row (w : ℕ → ℤ) {Q : ℕ} (hQ : 0 < Q) {d r : ℕ} (hr : r < d)
    (N : ℕ) :
    (∑ j ∈ range (N*Q), tile w (fun i => orient (row w Q d r i)) Q (r+j*d)) =
      N * ∑ i ∈ range d, |row w Q d r i| := by
  rw [← intact _ _ hr, show N*Q*d = N*d*Q by ring, unpack w _ hQ, groups]
  simp only [oriented, same_residue, sum_const, card_range, nsmul_eq_mul]

theorem amplify (w : ℕ → ℤ) {Q d : ℕ} (hQ : 0 < Q) (hd : 0 < d)
    {z : ℂ} (hz : z ^ d = 1)
    (hw : (∑ j ∈ range Q, (w j : ℂ) * z ^ j) ≠ 0) :
    ∃ r < d, ∃ s : ℕ → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧
      (∀ i, s (i+d) = s i) ∧
      ∀ N : ℕ, (N:ℤ) ≤ ∑ j ∈ range (N*Q), tile w s Q (r+j*d) := by
  obtain ⟨r,hr,h⟩ := find_row w Q hd hz hw
  refine ⟨r,hr,fun i => orient (row w Q d r i),fun i => orientation _,?_,?_⟩
  · intro i
    dsimp only
    rw [show i+d = 1*d+i by omega, same_residue]
  · intro N
    rw [repeat_row w hQ hr]
    have hs : 1 ≤ ∑ i ∈ range d, |row w Q d r i| :=
      (Int.one_le_abs h).trans (single_le_sum (f := fun i => |row w Q d r i|)
        (fun _ _ => abs_nonneg _) (mem_range.mpr hd))
    exact le_mul_of_one_le_right (by positivity) hs

theorem factor (w s : ℕ → ℤ) {Q : ℕ} (hQ : 0 < Q) (B : ℕ) (z : ℂ) :
    (∑ n ∈ range (B*Q), (tile w s Q n : ℂ) * z^n) =
      (∑ i ∈ range B, (s i : ℂ) * (z^Q)^i) * ∑ j ∈ range Q, (w j : ℂ) * z^j := by
  rw [groups, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have hh : (i*Q+j)/Q=i := by
    rw [Nat.mul_comm i, Nat.mul_add_div hQ, Nat.div_eq_of_lt hj', Nat.add_zero]
  simp only [tile, hh, Nat.mul_add_mod_of_lt hj', pow_add, Int.cast_mul,
    ← pow_mul, Nat.mul_comm Q i]
  ring

theorem survive (w s : ℕ → ℤ) {Q B : ℕ} (hQ : 0 < Q) {z : ℂ} {d : ℕ}
    (hz : IsPrimitiveRoot z d) (hd : ¬ d ∣ Q)
    (hw : (∑ j ∈ range Q, (w j : ℂ) * z^j) ≠ 0)
    (hs : ∀ y : ℂ, y^d = 1 → y ≠ 1 → (∑ i ∈ range B, (s i : ℂ) * y^i) ≠ 0) :
    (∑ n ∈ range (B*Q), (tile w s Q n : ℂ) * z^n) ≠ 0 := by
  rw [factor w s hQ]
  refine mul_ne_zero (hs _ ?_ ?_) hw
  · rw [← pow_mul, Nat.mul_comm Q, pow_mul, hz.pow_eq_one, one_pow]
  · exact fun he => hd (hz.dvd_of_pow_eq_one Q he)

#print axioms factor
#print axioms survive
#print axioms power_residue
#print axioms decompose
#print axioms find_row
#print axioms groups
#print axioms orientation
#print axioms oriented
#print axioms unpack
#print axioms intact
#print axioms same_residue
#print axioms repeat_row
#print axioms amplify
end TilePlant
