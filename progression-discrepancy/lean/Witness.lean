import Keep
namespace Witness
open Keep
-- Four bits per running height in the modified part of the period.
def packed : ℕ := 0x2101010101010123456789a98765432121212121212121212101010101210121212121012101010101210121212121012101010101210121212121012101010101210121212121012101010101210121212121012101232323456767676767676767676767676767676767676767676767676767676767676767676767676767676767676767676767676767676767676767676767676767676767676767676767676767676767676767676767676765656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565656565454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545454545434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343432323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212121212

def H (t : ℕ) : ℕ :=
  if t < 2 then t else
  if t < 4002 then 2-t%2 else
  if t < 5257 then (packed >>> (4*(t-4002)))%16 else
  if t < 8992 then 2-t%2 else 2+(t-8992)

def F (t : ℕ) : ℤ :=
  if (t/9000)%2 = 0 then H (t%9000) else (10:ℤ) - H (t%9000)

def word (i : ℕ) : ℤ :=
  if i%2 = 0 then F (i/2+1)-F (i/2) else F (i/2)-F (i/2+1)

def all : ℕ → (ℕ → Bool) → Bool
| 0, _ => true
| n+1, f => all n f && f n

theorem get {n : ℕ} {f : ℕ → Bool} (h : all n f) {i : ℕ} (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
    · rw [he]; exact h.2
    · exact ih h.1 he

def valid (i : ℕ) : Bool :=
  (H i ≤ 10) && (H (i+1) == H i + 1 || H i == H (i+1)+1)

set_option maxRecDepth 6000
set_option maxHeartbeats 2600000

theorem checked : all 90 (fun r => all 100 (fun i => valid (100*r+i))) = true := by decide +kernel

theorem first (t : ℕ) (ht : t < 9000) : H t ≤ 10 ∧
    (H (t+1) = H t + 1 ∨ H t = H (t+1)+1) := by
  have h := get (get checked (show t/100 < 90 by omega)) (show t%100 < 100 by omega)
  simpa only [Nat.div_add_mod,valid,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,beq_iff_eq] using h

theorem bounded (t : ℕ) : 0 ≤ F t ∧ F t ≤ 10 := by
  have h := (first (t%9000) (by omega)).1
  unfold F
  split <;> omega

theorem unit (t : ℕ) : F (t+1)-F t = 1 ∨ F (t+1)-F t = -1 := by
  by_cases hb : t%9000 = 8999
  · have h : H 8999 = 9 := by decide +kernel
    have h' : H 0 = 0 := by decide +kernel
    unfold F
    rw [hb,h,show (t+1)%9000 = 0 by omega,h']
    split_ifs <;> omega
  · have h := (first (t%9000) (by omega)).2
    unfold F
    rw [show (t+1)%9000 = t%9000+1 by omega,show (t+1)/9000 = t/9000 by omega]
    split <;> omega

theorem sign (i : ℕ) : word i = 1 ∨ word i = -1 := by
  have h := unit (i/2)
  unfold word
  split <;> omega

end Witness
