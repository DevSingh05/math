import Witness

namespace Example
open Witness Keep
theorem formula (a n : ℕ) :
    height word a 2 n = if a%2=0 then F (a/2+n)-F (a/2) else F (a/2)-F (a/2+n) := by
  induction n with
  | zero => simp [height,Repeat.total]
  | succ n ih =>
    rw [adjacent,ih]
    have hs : height word (a+n*2) 2 1 = word (a+n*2) := by simp [height,Repeat.total]
    rw [hs, word, show (a+n*2)%2 = a%2 by omega,show (a+n*2)/2 = a/2+n by omega,← Nat.add_assoc]
    split <;> omega

theorem cap (a n : ℕ) : |height word a 2 n| ≤ 10 := by
  rw [formula,abs_le]
  have ho := bounded (a/2)
  have he := bounded (a/2+n)
  split <;> omega

theorem attain : height word 0 2 5234 = 10 := by
  rw [formula]
  decide +kernel

def pulse (j t : ℕ) :=
  F (2+(4000+181*j+24*t)) - F 2 == if j = 6 ∧ t ≠ 6 then (0:ℤ) else j

theorem markers : Witness.all 6 (fun i => Witness.all 8 (pulse (i+1))) = true := by decide +kernel

theorem rows (j t : ℕ) (hj : j < 6) (ht : t < 8) :
    height word 4 2 (4000+181*(j+1)+24*t) =
      if j+1 = 6 ∧ t ≠ 6 then (0:ℤ) else (j:ℤ)+1 := by
  have h := get (get markers hj) ht
  rw [formula,if_pos (by decide)]
  unfold pulse at h
  rw [beq_iff_eq] at h
  simpa only [Nat.cast_add,Nat.cast_one] using h

theorem brackets :
    height word 4 2 5206 = 0 ∧ height word 4 2 5230 = 6 ∧ height word 4 2 5254 = 0 ∧
    height word 2 2 5206 = 0 ∧ height word 2 2 5232 = 8 ∧ height word 2 2 5254 = 0 ∧
    height word 0 2 5206 = 0 ∧ height word 0 2 5234 = 10 ∧ height word 0 2 5254 = 0 := by
  simp only [formula]
  decide +kernel

end Example
