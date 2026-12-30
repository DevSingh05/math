import Mathlib.Tactic

/-! Score parity, phase orders and right translations for compact Lie
extensions. The existence of an eigenvector and the ergodic arguments
are separate inputs. -/

namespace ForcedSteps

theorem height (a b : ℤ → ℤ) (u v x : ℤ)
    (h : ∀ j, b j = a (j+1) - x)
    (l : ∀ j, u ≤ a j) (hu : ∃ j, u = a j)
    (r : ∀ j, v ≤ b j) (hv : ∃ j, v = b j) :
    -v = -u + x := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  have h₁ := r (i-1)
  rw [h, sub_add_cancel] at h₁
  rw [h] at hj
  linarith [l (j+1)]

def phase (a : ℤ) : ℤ := if a%2 = 0 then 1 else -1

theorem flip (a x : ℤ) (h : x = 1 ∨ x = -1) :
    phase (a+x) = -phase a := by
  unfold phase
  split_ifs <;> omega

theorem odd_cancel {G : Type*} [Group G] {u : ℕ} (ho : Odd u) (z : G)
    (h : z^u = 1) (j : ℕ) (hj : z^(2^j:ℕ) = 1) : z = 1 := by
  induction j with
  | zero => simpa using hj
  | succ j ih =>
    have h2 : (z^(2^j:ℕ))^2 = 1 := by rwa [← pow_mul, ← pow_succ]
    have h3 : (z^(2^j:ℕ))^u = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul,h,one_pow]
    obtain ⟨k,hk⟩ := ho
    rw [hk, pow_succ, pow_mul,h2,one_pow,one_mul] at h3
    exact ih h3

theorem component {G : Type*} [Group G] {a u j : ℕ} (ho : Odd u)
    (z : G) (h : z^((2:ℕ)^a*u) = 1) (hj : z^(2^j:ℕ) = 1) :
    z^(2^a:ℕ) = 1 := by
  apply odd_cancel ho _ (by rwa [← pow_mul]) j
  rw [← pow_mul, Nat.mul_comm,pow_mul,hj,one_pow]

theorem extension {G : Type*} [Group G] {a b j : ℕ}
    (z : G) (h : z^(2^j:ℕ) = 1)
    (base : (z^(2^a:ℕ))^(2^j:ℕ) = 1 → (z^(2^a:ℕ))^(2^b:ℕ) = 1) :
    z^(2^(a+b):ℕ) = 1 := by
  rw [pow_add, pow_mul]
  apply base
  rw [← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]

theorem forced {d a : ℕ} (z : ℂ) (h : z^d = -1)
    (ha : (2:ℕ)^a ∣ d) (ht : z^(2^a:ℕ) = 1) : False := by
  obtain ⟨k,rfl⟩ := ha
  rw [pow_mul, ht, one_pow] at h
  norm_num at h

theorem extract {d k u : ℕ} (hd : d = (2:ℕ)^k*u) (z : ℂ) (h : z^d = -1) :
    (z^u)^(2^k:ℕ) = -1 ∧ (z^u)^(2^(k+1):ℕ) = 1 := by
  have e : (z^u)^(2^k:ℕ) = -1 := by
    rw [← pow_mul, Nat.mul_comm, ← hd, h]
  exact ⟨e,by rw [pow_succ, pow_mul, e]; norm_num⟩

theorem translate {G : Type*} [Group G] (a g h : G) :
    (a*g)⁻¹ * (a*h) = g⁻¹*h := by group

theorem constant {G : Type*} [Group G] (g h : G) (f : G → ℂ) (z : ℂ)
    (a : ℕ) (hz : z^(2^a:ℕ) = 1) (hf : f (g*h) = z*f g) :
    (f (g*h))^(2^a:ℕ) = (f g)^(2^a:ℕ) := by
  rw [hf, mul_pow, hz, one_mul]

theorem alternating (x : ℕ → ℤ) (h : ∀ i, x (i+1) = -x i) (n : ℕ) :
    ∑ j ∈ Finset.range (2*n), x j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, h, ih]
    ring

theorem divisible_few {ι : Type*} {z : ι → ℤ} (hz : z ≠ 0) :
    ∃ B : ℕ, ∀ n > B, ¬∃ y : ι → ℤ, ∀ i, z i = (n:ℤ)*y i := by
  have h : ∃ i, z i ≠ 0 := by
    by_contra! he
    exact hz (funext fun i => he i)
  obtain ⟨i,hi⟩ := h
  refine ⟨(z i).natAbs,fun n hn he => ?_⟩
  obtain ⟨y,hy⟩ := he
  have hd : (n:ℤ) ∣ z i := ⟨y i,hy i⟩
  have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natAbs_dvd_natAbs.mpr hd)
  exact hn.not_ge (by simpa using ht)

theorem orientation (a b : ℤ) :
    a-b ≤ 2*a ∨ a-b ≤ 2*(-b) := by omega

theorem chain_start {u v k B : ℤ} (hk : 1 ≤ k)
    (hs : 2*(B+2*k) < u-v) (he : u-v ≤ 2*u) (hb : 0 ≤ B) :
    v < u-2*(k-1) ∧ B < u-2*(k-1) := by omega

#print axioms divisible_few
#print axioms orientation
#print axioms chain_start
#print axioms height
#print axioms flip
#print axioms odd_cancel
#print axioms component
#print axioms extension
#print axioms forced
#print axioms extract
#print axioms translate
#print axioms constant
#print axioms alternating
end ForcedSteps
