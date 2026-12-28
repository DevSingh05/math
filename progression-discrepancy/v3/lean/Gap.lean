import Collisions
import Keep
namespace Gap
open Finset Keep Repeat
theorem no_third {x : ℕ → ℕ} {d a m G i j k r s t : ℕ}
    (hx : StrictMono x) (hi : i < j) (hj : j < k)
    (hr : x i = a+r*d) (hs : x j = a+s*d)
    (ht : x k = a+t*d) (ht' : t < m) (hm : m ≤ G)
    (hgap : d ≤ x j → x j + d*G < x (j+1)) : False := by
  have h₁ := hx hi
  rw [hr,hs] at h₁
  have h₂ : s ≠ 0 := by intro he; rw [he,zero_mul] at h₁; omega
  have h₃ : d ≤ x j := by
    have h := Nat.mul_le_mul_right d (show 1 ≤ s by omega)
    rw [one_mul] at h
    omega
  have h₄ := (hgap h₃).trans_le (hx.monotone hj)
  have h₅ := Nat.mul_le_mul_right d (show t ≤ G by omega)
  rw [Nat.mul_comm G d] at h₅
  omega

theorem repeat_top {x : ℕ → ℤ} {D : ℤ} {a d m n r : ℕ}
    (h : ∀ b l, |height x b d l| ≤ D)
    (hm : height x a d m = D)
    (hr : height x (a+(m+n)*d) d r = D) :
    height x a d (m+n) = 0 ∧ height x a d (m+n+r) = D := by
  have h₁ := (abs_le.mp (h a (m+n+r))).2
  have h₂ := (abs_le.mp (h (a+m*d) n)).1
  have h₃ := adjacent x a d m n
  have h₄ := adjacent x a d (m+n) r
  omega

theorem superpose (x z : ℕ → ℤ) (a d m : ℕ) :
    height (fun i => x i+2*z i) a d m = height x a d m+2*height z a d m := by
  unfold height total
  rw [sum_add_distrib, mul_sum]

theorem exact_record (x z : ℕ → ℤ) (a d m n : ℕ) (D : ℤ)
    (hx : height x a d m = D) (he : height z a d m = n) :
    height (fun i => x i+2*z i) a d m = D+2*n := by
  rw [superpose,hx,he]

theorem all_earlier (x z : ℕ → ℤ) (a d m n : ℕ) (D : ℤ)
    (hx : ∀ t ≤ m, height x a d t ≤ D)
    (he : ∀ t ≤ m, height z a d t ≤ n) (t : ℕ) (ht : t ≤ m) :
    height (fun i => x i+2*z i) a d t ≤ D+2*n := by
  rw [superpose]; have := hx t ht; have := he t ht; omega

theorem control (x z : ℕ → ℤ) (a d m : ℕ) {D E : ℤ}
    (hx : |height x a d m| ≤ D) (hz : |height z a d m| ≤ E) :
    |height (fun i => x i+2*z i) a d m| ≤ D+2*E := by
  rw [superpose,abs_le]; rw [abs_le] at hx hz; omega
end Gap
