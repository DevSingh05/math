import Mathlib.Tactic

/-! Finite estimates for the spectral test with one parameter per band. -/
namespace FlatRows
open Finset Real

theorem conditional {p u : ℝ} (hp : 1/2 ≤ p) (hu : 0 ≤ u) :
    1-p*u/2 ≤ 1-u/4 := by
  nlinarith

theorem occupation {F G : ℝ} (h : F ≤ G / 8) :
    F - G/4 ≤ -G/8 := by linarith

theorem lower_tail {B S M : ℝ} (hb : 0 ≤ B) (hs : S ≤ B/1024) (hm : B/264 ≤ M) :
    S - 3*M/5 ≤ -B/1024 := by linarith

theorem entropy_loss {B D p : ℝ} (hd : 0 ≤ D) (hu : 16384*(1+D) ≤ B)
    (hp : 0 ≤ p) (h : p*(B/1024-1) ≤ D+1) :
    p < 1/8 := by
  by_contra! hh
  nlinarith

theorem weak_loss {B p : ℝ} (hb : 0 < B) (h : p * (B/2048) ≤ 3*B/65536) :
    p < 1/8 := by nlinarith

theorem harmonic {B M S : ℝ} (h : B/2048*M ≤ S/16) : B/128*M ≤ S := by
  linarith

theorem internal_energy {N L d T U : ℝ} (hn : 16777216*L^2*d ≤ N)
    (hN : 0 ≤ N) (hl : 0 ≤ L) (hh : N*L/262144 ≤ T) (ht : T ≤ U + 16*L^3*d) :
    N*L/524288 ≤ U := by
  nlinarith [mul_le_mul_of_nonneg_right hn hl, mul_nonneg hN hl]

theorem starts {N L U n : ℝ} (hl : 0 < L) (he : N*L/524288 ≤ U)
    (hu : U ≤ N*L/1048576 + n*(2*L)^2) :
    N ≤ 4194304*L*n := by
  apply le_of_mul_le_mul_left _ hl
  linarith

theorem transfer {y : ℕ → ℤ} (T : ℕ) (s t : ℤ)
    (hl : y 0 ≤ s) (hh : t < y T) (hst : s ≤ t)
    (step : ∀ i < T, y (i+1) ≤ y i + 2) :
    ∃ r < T, y r ≤ s ∧ s < y r+2 ∧ ∀ j, r < j → j ≤ T → s < y j := by
  let I := (range (T+1)).filter fun i => y i ≤ s
  have hI : I.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega),hl⟩⟩
  let r := I.max' hI
  have hr := mem_filter.mp (show r ∈ I from max'_mem _ hI)
  have hrt := mem_range.mp hr.1
  have lt : r < T := by
    by_contra! fail
    have eq : r = T := by omega
    have := hr.2
    rw [eq] at this
    omega
  have after (j : ℕ) (h : r < j) (hj : j ≤ T) : s < y j := by
    by_contra! hj'
    have hji : j ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),hj'⟩
    have : j ≤ r := le_max' I j hji
    omega
  refine ⟨r,lt,hr.2,?_,after⟩
  have := after (r+1) (by omega) lt
  have := step r lt
  omega

theorem order {y : ℕ → ℤ} {i j T : ℕ} {s t : ℤ} (it : i ≤ T)
    (lo : y i ≤ s) (sep : s+2 ≤ t) (hi : t < y j+2)
    (past : ∀ r, j < r → r ≤ T → t < y r) : i < j ∧ y i < y j := by
  have : i ≤ j := by
    by_contra! bad
    have := past i bad it
    omega
  have h : y i < y j := by omega
  have : i ≠ j := ne_of_apply_ne y (ne_of_lt h)
  exact ⟨by omega,h⟩

theorem diagonal {N M E P : ℝ} (hlo : 2*E ≤ P)
    (hi : P ≤ E + M*N^2) :
    E ≤ M*N^2 := by linarith

theorem last_visit (y : ℕ → ℤ) (T : ℕ) (s : ℤ)
    (hl : y 0 ≤ s) (hh : s < y T)
    (step : ∀ i < T, y (i+1) ≤ y i + 2)
    (parity : ∀ j, Even (y j-s)) :
    ∃ r < T, y r = s ∧ ∀ j, r < j → j ≤ T → s < y j := by
  obtain ⟨r,hr,hlo,hhi,after⟩ := transfer (y:=y) T s s hl hh le_rfl step
  obtain ⟨k,hk⟩ := parity r
  exact ⟨r,hr,by omega,after⟩

theorem weighted_loss {B p eta : ℝ} (hb : 0 < B) (he : 0 < eta)
    (h : p * (B/2048) ≤ 3*eta^2*B/131072) : p < eta^2/16 := by
  apply lt_of_mul_lt_mul_right _ hb.le
  linarith [show 0 < eta^2*B by positivity]

theorem square_sum {ι : Type*} (s : Finset ι) (w cost : ι → ℝ)
    (hu : ∀ i ∈ s, w i * (1+cost i) = 1) :
    (∑ i ∈ s, w i ^ 2 * cost i) ≤ ∑ i ∈ s, w i := by
  apply sum_le_sum
  intro i hi
  nlinarith [congrArg (· * w i) (hu i hi), sq_nonneg (w i)]

theorem combine {B eta f g k : ℝ} (hb : 0 < B)
    (he : eta^2 ≤ f*g) (hf : f ≤ k*B) (hg : g*B^2 ≤ k)
    (h0 : 0 ≤ g) (hk : 0 ≤ k) : eta^2*B ≤ k^2 := by
  have h := mul_le_mul_of_nonneg_right hf h0
  apply le_trans (mul_le_mul_of_nonneg_right (he.trans h) hb.le)
  nlinarith [mul_le_mul_of_nonneg_left hg hk]

#print axioms last_visit
#print axioms weighted_loss
#print axioms square_sum
#print axioms combine
#print axioms conditional
#print axioms occupation
#print axioms lower_tail
#print axioms entropy_loss
#print axioms weak_loss
#print axioms harmonic
#print axioms internal_energy
#print axioms starts
#print axioms transfer
#print axioms order
#print axioms diagonal
end FlatRows
