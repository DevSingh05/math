import Keep
namespace Surpass
open Keep Repeat Finset
variable {x : ℕ → ℤ} {a d m k t : ℕ} {G : ℤ}

theorem run (x : ℕ → ℤ) (a d n : ℕ)
    (h : ∀ i < n, x (a+i*d) = 1) : height x a d n = n := by
  unfold height total
  rw [sum_congr (g:=fun _ => (1:ℤ)) rfl (fun i hi => h i (mem_range.mp hi))]
  simp

theorem upper (h : height x a d m = G)
    (hr : ∀ i < k, x (a+m*d+i*d) = 1) (ht : t ≤ k) :
    height x a d (m+t) = G+t := by
  rw [adjacent,h,run x _ d t (fun i hi => hr i (hi.trans_le ht))]

theorem beyond (h : height x (a+k*d) d m = G)
    (hl : ∀ i < k, x (a+i*d) = 1)
    (hr : ∀ i < k, x (a+k*d+m*d+i*d) = 1) :
    height x a d (k+(m+k)) = G+2*k := by
  rw [adjacent,run x a d k hl, upper h hr le_rfl]
  omega

theorem pulse (h : height x a d m = G) (hz : height x a d (m+m) = 0)
    (hr : ∀ i < k, x (a+m*d+i*d) = 1) (hk : k ≤ m) :
    height x (a+(m+k)*d) d (m-k) = -(G+k) := by
  have he := adjacent x a d (m+k) (m-k)
  rw [Nat.add_assoc, Nat.add_sub_of_le hk, hz, upper h hr le_rfl] at he
  omega

theorem matched (h : height x a d m = G)
    (hl : ∀ i < k, x (a+i*d) = -1)
    (hr : ∀ i < k, x (a+m*d+i*d) = 1) (ht : t ≤ k) :
    height x (a+t*d) d m = G+2*t := by
  have he := upper h hr ht
  have h₁ : height x a d t = -(t:ℤ) := by
    unfold height total
    rw [sum_congr (g:=fun _ => (-1:ℤ)) rfl (fun i hi => hl i ((mem_range.mp hi).trans_le ht))]
    simp
  rw [Nat.add_comm,adjacent,h₁] at he
  omega

theorem shifted (hx : ∀ i, x i = 1 ∨ x i = -1) (h : height x a d m = G)
    (hr : ∀ i < k, x (a+m*d+i*d) = 1) (ht : t ≤ k) :
    G ≤ height x (a+t*d) d m := by
  have he := upper h hr ht
  have hs : height x a d t ≤ (t:ℤ) := by
    unfold height total
    have le : (∑ i ∈ range t, x (a+i*d)) ≤ ∑ _i ∈ range t, (1:ℤ) := by
      exact sum_le_sum fun i _ => by rcases hx (a+i*d) with p|p <;> omega
    simpa using le
  rw [Nat.add_comm,adjacent] at he
  omega
end Surpass

namespace Surpass
open Keep

theorem move_zero {x : ℕ → ℤ} {a d m k : ℕ}
    (h₀ : height x (a+k*d) d m = 0)
    (ha : ∀ i < k, x (a+i*d) = 1)
    (hb : ∀ i < k, x (a+m*d+i*d) = 1) :
    height x a d m = 0 := by
  have ht := adjacent x a d k m
  rw [run x a d k ha,h₀,Nat.add_comm,adjacent,run x _ d k hb] at ht
  omega

theorem bracket {x : ℕ → ℤ} {a d m n k : ℕ} {G : ℤ} (hk : 2*k ≤ n)
    (hz : height x a d m = 0) (hg : height x a d (m+n+2*k) = G+2*k)
    (he : height x a d (m+n+n) = 0) :
    height x (a+m*d) d (n+2*k) = G+2*k ∧
    height x (a+(m+n+2*k)*d) d (n-2*k) = -(G+2*k) := by
  have ht := adjacent x a d (m+n+2*k) (n-2*k)
  rw [show m+n+2*k+(n-2*k) = m+n+n by omega,he,hg] at ht
  rw [Nat.add_assoc,adjacent,hz] at hg
  omega

theorem left_marker {x : ℕ → ℤ} {a d k m j : ℕ}
    (ha : ∀ i < k, x (a+i*d) = 1)
    (hb : height x (a+k*d) d m = j) :
    height x a d (k+m) = (k:ℤ)+j := by rw [adjacent,run x _ _ _ ha,hb]

end Surpass
