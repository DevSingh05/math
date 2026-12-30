import Mathlib.Tactic

/-! Finite estimates for the contrast between two consecutive run lengths. -/
open Finset
namespace ConsecutiveRuns

def score (x : ℕ → ℤ) (d a q : ℕ) := ∑ j ∈ range q, x (a+j*d)

lemma split_last (x : ℕ → ℤ) (d a q : ℕ) :
    score x d a (q+1) = score x d a q + x (a+q*d) := by
  unfold score
  rw [sum_range_succ]

lemma split_first (x : ℕ → ℤ) (d a q : ℕ) :
    score x d a (q+1) = x a + score x d (a+d) q := by
  unfold score
  rw [sum_range_succ', add_comm]
  simp only [Nat.zero_mul, Nat.add_zero]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  ring

def listA (x : ℕ → ℤ) (a d q : ℕ) : ℤ :=
  let e := d+1
  score x d a q + score x e (a+q*d) q +
    score x d (a+q*d+q*e) (q+1) + score x e (a+q*d+q*e+(q+1)*d) (q+1)

def listB (x : ℕ → ℤ) (a d q : ℕ) : ℤ :=
  let e := d+1
  score x d a (q+1) + score x e (a+(q+1)*d) q +
    score x d (a+(q+1)*d+q*e) q + score x e (a+(q+1)*d+q*e+q*d) (q+1)

theorem ends (d q : ℕ) :
    q*d+q*(d+1)+(q+1)*d+(q+1)*(d+1) = (2*q+1)*(2*d+1) ∧
    (q+1)*d+q*(d+1)+q*d+(q+1)*(d+1) = (2*q+1)*(2*d+1) := by
  constructor <;> ring

theorem swap (x : ℕ → ℤ) (a d q : ℕ) :
    listA x a d q - listB x a d q =
       score x (d+1) (a+q*d+d+1) q - score x (d+1) (a+q*d+d) q := by
  dsimp only [listA, listB]
  rw [split_first x d (a+q*d+q*(d+1)), split_last x d a]
  have h := split_first x (d+1) (a+q*d) q
  rw [split_last, ← Nat.add_assoc (a+q*d) d 1] at h
  rw [show a+(q+1)*d = a+q*d+d by ring,
      show a+q*d+d+q*(d+1) = a+q*d+q*(d+1)+d by ring,
      show a+q*d+q*(d+1)+d+q*d = a+q*d+q*(d+1)+(q+1)*d by ring]
  linarith

theorem triangular (D ρ H : ℝ) (hd : 16 ≤ D) (hr : 512 ≤ ρ*D)
    (m : ℝ) (h1 : D/2-1 ≤ m) (h2 : m ≤ D/2)
    (hb : D*m*ρ ≤ m^2*ρ + 8 + 2*H) : ρ*D^2/32 ≤ H := by
  have hp : 0 ≤ ρ := by nlinarith
  have hq : D/4 ≤ m := by linarith
  have ha : D^2/8 ≤ m*(D-m) := by
    nlinarith [mul_le_mul hq (show D/2 ≤ D-m by linarith)
      (show 0 ≤ D/2 by linarith) (show 0 ≤ m by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right ha hp,mul_le_mul_of_nonneg_right hr (show 0 ≤ D by linarith)]

theorem lengths {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    {L : ℝ} (hl : L ≤ ∑ i ∈ s, (x i-y i)^2) :
    L/4 ≤ ∑ i ∈ s, (x i)^2 ∨ L/4 ≤ ∑ i ∈ s, (y i)^2 := by
  have h : (∑ i ∈ s, (x i-y i)^2) ≤ ∑ i ∈ s, (2*(x i)^2+2*(y i)^2) :=
    sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i+y i)]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h
  by_contra! bad
  linarith

theorem gain (x y : ℝ) : 2*max x y = x+y+|x-y| := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem oscillation {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {R : ℝ} (h : ∀ w : ι → Bool, |∑ i ∈ s, if w i then a i else b i| ≤ R) :
    ∑ i ∈ s, |a i-b i| ≤ 2*R := by
  have up := (abs_le.mp (h (fun i => decide (b i ≤ a i)))).2
  have low := (abs_le.mp (h (fun i => decide (a i ≤ b i)))).1
  simp only [decide_eq_true_eq] at up low
  have ew : ∀ i, |a i-b i| = (if b i ≤ a i then a i else b i) -
      (if a i ≤ b i then a i else b i) := by
    intro i
    rw [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  simp_rw [ew]
  rw [sum_sub_distrib]
  linarith

theorem product {ι : Type*} (s : Finset ι) (z : ι → ℝ) {R B k : ℝ}
    (hr : 0 ≤ R) (hb : 0 ≤ B) (hk : 0 ≤ k)
    (h : ∀ i ∈ s, |z i| ≤ 2*min R B)
    (av : k * (∑ i ∈ s, |z i|) ≤ 2*R) :
    k * (∑ i ∈ s,(z i)^2) ≤ 4*R*min R B := by
  have hh : (∑ i ∈ s,(z i)^2) ≤ ∑ i ∈ s, 2*min R B * |z i| := by
    refine sum_le_sum fun i hi => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)
  rw [← mul_sum] at hh
  have h0 := mul_le_mul_of_nonneg_left hh hk
  linarith only [h0,mul_le_mul_of_nonneg_left av (show 0 ≤ 2*min R B by positivity)]

/-- The prefix scan. G is the charge at good sites, and F is the
directed gain after subtracting the desired slope. -/
theorem prefix_scan (F G : ℕ → ℝ) {k : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (hg : ∀ i, 0 ≤ G i) (hm : ∀ i, F i ≤ B)
    (hs : ∀ i, F i ≤ G i ∨
      ∃ j, 0 < j ∧ j ≤ k ∧ (∑ t ∈ range j, F (i+t)) ≤ 0)
    (N i : ℕ) :
    (∑ t ∈ range N, F (i+t)) ≤ (∑ t ∈ range N, G (i+t)) + k*B := by
  induction N using Nat.strong_induction_on generalizing i with
  | h N ih =>
    by_cases hk : N ≤ k
    · have hf : (∑ t ∈ range N, F (i+t)) ≤ ∑ _t ∈ range N, B :=
        sum_le_sum fun t _ => hm _
      rw [sum_const,card_range,nsmul_eq_mul] at hf
      exact hf.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (N:ℝ) ≤ k) hb).trans
        (le_add_of_nonneg_left (sum_nonneg fun t _ => hg _)))
    obtain ⟨j,jpos,jle,hle⟩ : ∃ j, 0 < j ∧ j ≤ N ∧
        (∑ t ∈ range j, F (i+t)) ≤ ∑ t ∈ range j, G (i+t) := by
      rcases hs i with h|⟨j,jpos,jk,hn⟩
      · exact ⟨1,by omega,by omega,by simpa⟩
      · exact ⟨j,jpos,by omega,hn.trans (sum_nonneg fun t _ => hg _)⟩
    have ht := ih (N-j) (by omega) (i+j)
    rw [← Nat.add_sub_of_le jle, sum_range_add, sum_range_add]
    simp only [← Nat.add_assoc]
    linarith

/-- Negative contrast survives the cost of discarding the diagonal.
The variables h,t are the lag correlation and the length divided by D. -/
theorem opposite {h t γ C B : ℝ} (hr : h ≤ -γ) (hg : 0 < γ)
    (ht : t ≤ 1/4) (hc : C^2*t^2 ≤ γ/4)
    (bound : B ≤ (1-t)*h + C^2*t^2) :
    B ≤ -γ/2 := by
  linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 1-t by linarith),
    mul_le_mul_of_nonneg_right ht hg.le]

/-- A large negative product forces both scores to be large and
gives them opposite signs. -/
theorem opposite_scores {s t A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hs : |s| ≤ B) (ht : |t| ≤ B) (hp : s*t ≤ -A) :
    s*t < 0 ∧ A/B ≤ |s| ∧ A/B ≤ |t| := by
  have hst : s*t < 0 := by linarith
  have h : A ≤ |s| * |t| := by rw [← abs_mul,abs_of_neg hst]; linarith
  refine ⟨hst, (div_le_iff₀ hb).mpr ?_, (div_le_iff₀ hb).mpr ?_⟩
  · exact h.trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  · rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right hs (abs_nonneg _))

#print axioms opposite
#print axioms opposite_scores
#print axioms prefix_scan
#print axioms split_last
#print axioms split_first
#print axioms ends
#print axioms swap
#print axioms triangular
#print axioms lengths
#print axioms gain
#print axioms oscillation
#print axioms product
end ConsecutiveRuns
