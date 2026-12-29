import Mathlib.Tactic

/-! The arithmetic and path identities for changing the tile boundaries. -/
namespace Moving
open Finset

theorem absorb (m w : ℤ) (h : ℕ) {a j b : ℕ} (he : h + j = a + b) :
    m ^ h * (w * m ^ j) = (w * m ^ b) * m ^ a := by
  rw [mul_left_comm, ← pow_add, he, pow_add]
  ring

theorem small {P x : ℤ} (hd : P ∣ x) (hb : -P < x) (ht : x < P) : x = 0 := by
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)

/-- If model lengths are divisible by a large modulus at consecutive
levels, bounded differences from actual lengths evolve exactly. -/
theorem evolve {P M : ℤ} (v : ℕ → ℤ) (k : ℕ)
    (hp : P ∣ M) (hc : ∀ i ∈ range k, P ∣ v i)
    (hB : -P < M - ∑ i ∈ range k, v i)
    (hT : M - ∑ i ∈ range k, v i < P)
    {A : ℤ} {w : ℕ → ℤ} (hw : A = ∑ i ∈ range k, w i) :
    M = ∑ i ∈ range k, v i ∧ M - A = ∑ i ∈ range k, (v i - w i) := by
  have h := sub_eq_zero.mp (small (dvd_sub hp (dvd_sum hc)) hB hT)
  exact ⟨h, by rw [h, hw, sum_sub_distrib]⟩

/-- Start from one tile. Each path of k edges gives a bounded
representative for the difference of phases. -/
theorem path {P E : ℤ} (k : ℕ) (p d : ℕ → ℤ)
    (hp : ∀ i < k, p (i+1) ≡ p i + d i [ZMOD P])
    (hb : ∀ i < k, -E ≤ d i ∧ d i ≤ E) :
    ∃ x : ℤ, p k ≡ p 0 + x [ZMOD P] ∧ -(k:ℤ) * E ≤ x ∧ x ≤ (k:ℤ) * E := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,h₁,h₂⟩ := ih (fun i hi => hp i (by omega)) (fun i hi => hb i (by omega))
    refine ⟨x+d k, ?_, ?_⟩
    · simpa only [add_assoc] using (hp k (by omega)).trans (hx.add_right (d k))
    · push_cast
      obtain ⟨h₃,h₄⟩ := hb k (by omega)
      constructor <;> linarith

/-- On every allowed adjacency the chosen representatives give
an integer potential difference. -/
theorem exact_lift {P E R c x y u v d : ℤ} (hP : 2*R + E < P)
    (hx : x ≡ c + u [ZMOD P]) (hy : y ≡ c + v [ZMOD P])
    (h : y ≡ x + d [ZMOD P])
    (hu : -R ≤ u ∧ u ≤ R) (hv : -R ≤ v ∧ v ≤ R) (hd : -E ≤ d ∧ d ≤ E) :
    v-u = d := by
  have h₀ := Int.modEq_iff_dvd.mp (hy.symm.trans (h.trans (hx.add_right d)))
  have hh := small h₀ (by omega) (by omega)
  omega

/-- The cut potential descends along the first-child map. The
function x lists the children and then the next parent's first child. -/
theorem propagate {ι : Type*} (v e : ι → ℤ) (x : ℕ → ι) (k : ℕ)
    (h : ∀ i < k, v (x (i+1)) - v (x i) = e (x i)) :
    v (x k) - v (x 0) = ∑ i ∈ range k, e (x i) := by
  rw [← sum_range_sub (fun i => v (x i))]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

/-- An endpoint and its successor both move to the right. -/
theorem recut {s t a b err : ℤ} (h : b - a = err) :
    (t+b) - (s+a) = t-s+err := by omega

/-- A return modulo 2^k in an exponent gives the same power at odd base. -/
theorem odd_return {m k a d : ℕ} (hm : m.Coprime 2) :
    (m:ℤ)^(a + 2^k*d) ≡ (m:ℤ)^a [ZMOD (2:ℤ)^(k+1)] := by
  have h := Nat.ModEq.pow_totient (hm.pow_right (k+1))
  rw [Nat.totient_prime_pow_succ Nat.prime_two] at h
  simp only [Nat.reduceSub, mul_one] at h
  have h₁ := Nat.modEq_iff_dvd.mp ((h.pow d).mul_left (m^a))
  simp only [one_pow, mul_one, ← pow_mul, ← pow_add] at h₁
  rw [Int.modEq_iff_dvd]
  push_cast at h₁
  exact h₁

/-- No positive value smaller than the modulus can be the residue of
a cycle sum which is zero modulo that modulus. -/
theorem cycle {ι : Type*} (I : Finset ι) {P e : ℤ} (a x y : ι → ℤ)
    (hv : ∀ i ∈ I, x i ≡ y i [ZMOD P])
    (hz : P ∣ e + ∑ i ∈ I, a i * x i)
    (h₁ : 0 < e + ∑ i ∈ I, a i * y i)
    (h₂ : e + ∑ i ∈ I, a i * y i < P) : False := by
  have h₀ : P ∣ ∑ i ∈ I, (a i * y i - a i * x i) :=
    dvd_sum fun i hi => Int.modEq_iff_dvd.mp ((hv i hi).mul_left (a i))
  rw [sum_sub_distrib] at h₀
  have h := dvd_add hz h₀
  rw [add_assoc, add_sub_cancel] at h
  exact (not_lt.mpr (Int.le_of_dvd h₁ h)) h₂

/-- If the error at the parent and at each of its k children has
magnitude at most E, the additive defect has magnitude at most (k+1)E. -/
theorem defect {E P e : ℤ} (k : ℕ) (v : ℕ → ℤ) (he : -E ≤ e ∧ e ≤ E)
    (h : ∀ i < k, -E ≤ v i ∧ v i ≤ E) (hP : ((k:ℤ)+1)*E < P)
    (hd : P ∣ e - ∑ i ∈ range k, v i) : e = ∑ i ∈ range k, v i := by
  have lo : ∑ _i ∈ range k, -E ≤ ∑ i ∈ range k, v i :=
    sum_le_sum fun i hi => (h i (mem_range.mp hi)).1
  have hi : ∑ i ∈ range k, v i ≤ ∑ _i ∈ range k, E :=
    sum_le_sum fun i hi => (h i (mem_range.mp hi)).2
  simp only [sum_const, card_range, nsmul_eq_mul] at lo hi
  exact sub_eq_zero.mp (small hd (by linarith [he.1]) (by linarith [he.2]))

end Moving
#print axioms Moving.defect
#print axioms Moving.absorb
#print axioms Moving.evolve
#print axioms Moving.path
#print axioms Moving.exact_lift
#print axioms Moving.propagate
#print axioms Moving.recut
#print axioms Moving.odd_return
#print axioms Moving.cycle
