import Example
namespace Controls
open Witness Keep

def block (a q : ℕ) : ℕ → ℤ
| 0 => 0
| n+1 => block a q n + word (a+n*q)

theorem eq_height (a q n : ℕ) : block a q n = height word a q n := by
  induction n with
  | zero => simp [block,height,Repeat.total]
  | succ n h =>
    rw [block,h,adjacent]
    simp [height,Repeat.total]

def locked (r a j t : ℕ) : Bool :=
  block (a+(4000+181*(j+1)+24*t)*(2*r+1)) (2*r+1) 24 == 0

set_option maxRecDepth 6000
set_option maxHeartbeats 2600000

theorem checked : Witness.all 2 (fun r => Witness.all 6 (fun a =>
    Witness.all 6 (fun i => Witness.all 7 (locked r a i)))) = true := by decide +kernel

theorem stable (r a j t : ℕ) (hr : r < 2) (ha : a < 6) (hj : j < 6) (ht : t < 8) :
    height word a (2*r+1) (4000+181*(j+1)+24*t) =
    height word a (2*r+1) (4000+181*(j+1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hw := get (get (get (get checked hr) ha) hj) (show t < 7 by omega)
    rw [locked,beq_iff_eq,eq_height] at hw
    rw [Nat.mul_succ 24 t,← Nat.add_assoc,adjacent,hw,add_zero]
    exact ih (by omega)

theorem history : Witness.all 48 (fun r => Witness.all 109 (fun i =>
    decide (F (109*r+i) ≤ 8))) = true := by decide +kernel

theorem old_range (m : ℕ) (hm : m ≤ 5232) : height word 0 2 m ≤ 8 := by
  rw [Example.formula,if_pos (by decide), Nat.zero_div,zero_add,
    show F 0 = 0 by decide +kernel,sub_zero]
  by_cases he : m = 5232
  · rw [he]; decide +kernel
  have h := get (get history (show m/109 < 48 by omega)) (show m%109 < 109 by omega)
  simpa only [Nat.div_add_mod,decide_eq_true_eq] using h

end Controls
