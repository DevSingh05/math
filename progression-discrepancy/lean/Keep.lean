import Slice

/-! Reading the index chains in the same word, including interleaved lanes. -/
namespace Keep
open Repeat Finset

def height (x : ℕ → ℤ) (a q n : ℕ) := total x a q n

theorem adjacent (x : ℕ → ℤ) (a d m n : ℕ) :
    height x a d (m+n) = height x a d m + height x (a+m*d) d n := by
  unfold height total
  rw [sum_range_add]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Nat.add_mul, Nat.add_assoc]

theorem two (x : ℕ → ℤ) (a d m : ℕ) :
    height x a d (2*m) = height x a (2*d) m + height x (a+d) (2*d) m := by
  induction m with
  | zero => simp [height,total]
  | succ m ih =>
    rw [Nat.mul_succ,adjacent,ih,adjacent x a (2*d) m 1,adjacent x (a+d) (2*d) m 1]
    have hx : height x (a+2*m*d) d 2 =
        height x (a+m*(2*d)) (2*d) 1 + height x (a+d+m*(2*d)) (2*d) 1 := by
      simp only [height,total,show 2 = 1+1 from rfl,sum_range_succ,sum_range_zero]
      simp [show a+2*m*d = a+m*(2*d) by ring, Nat.add_right_comm a d]

    rw [hx]; ring

theorem visible {κ : Type} {x : ℕ → ℤ} {A D E N i k : ℕ} {s b : ℤ} {c : ℕ → κ}
    (hc : Slice.Chain (fun m => s * height x A D m) (height x A E) c b N i k) :
    ∃ n : ℕ → ℕ, n 0 = i ∧ (∀ t ≤ k, n t < N ∧ c (n t) = c i ∧
      height x A E (n t) = height x A E i ∧
      s * height x A D i + (t:ℤ)*b ≤ s * height x A D (n t)) ∧
      ∀ t < k, n t < n (t+1) ∧
        b ≤ s * height x (A+n t*D) D (n (t+1)-n t) ∧
        height x (A+n t*E) E (n (t+1)-n t) = 0 := by
  obtain ⟨n,hn,hh,hg⟩ := hc
  refine ⟨n,hn,?_,?_⟩
  · intro t ht
    obtain ⟨ha,he,hm⟩ := hh t ht
    refine ⟨ha,hm,he,?_⟩
    clear ha hm he
    induction t with
    | zero => simp [hn]
    | succ t ih =>
      have h := (hg t ht).2
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith [ih (by omega)]
  · intro t ht
    obtain ⟨hs,hd⟩ := hg t ht
    have he : height x A E (n (t+1)) = height x A E (n t) :=
      (hh (t+1) ht).2.1.trans (hh t ht.le).2.1.symm
    have hd' := adjacent x A D (n t) (n (t+1)-n t)
    have he' := adjacent x A E (n t) (n (t+1)-n t)
    rw [Nat.add_sub_of_le hs.le] at hd' he'
    dsimp only at hd
    rw [hd',mul_add] at hd
    exact ⟨hs,by linarith,by linarith⟩

theorem reroute {x : ℕ → ℤ} {a d m n : ℕ} {B : ℤ}
    (hp : height x a d (2*m) = height x a d (2*n))
    (hh : height x a (2*d) m+B ≤ height x a (2*d) n) :
    height x (a+d) (2*d) n+B ≤ height x (a+d) (2*d) m := by
  rw [two,two] at hp
  omega

theorem exact_gain {x : ℕ → ℤ} {a d m n : ℕ} {B : ℤ}
    (hp : height x a (2*d) m = height x a (2*d) n)
    (hh : height x (a+d) (2*d) m+B ≤ height x (a+d) (2*d) n) :
    height x a d (2*m)+B ≤ height x a d (2*n) := by
  rw [two,two]; omega

/-- All extensions between equal states see an even number of signs. -/
theorem parity {x : ℕ → ℤ} (hs : ∀ i, x i = 1 ∨ x i = -1) (a d n : ℕ) :
    ∃ z : ℤ, height x a d n = (n:ℤ)+2*z := by
  induction n with
  | zero => exact ⟨0,by simp [height,total]⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    rw [adjacent,hz]
    have hu : height x (a+n*d) d 1 = x (a+n*d) := by simp [height,total]
    rw [hu,Nat.cast_succ]
    rcases hs (a+n*d) with h|h
    · exact ⟨z,by omega⟩
    · exact ⟨z-1,by omega⟩
end Keep
