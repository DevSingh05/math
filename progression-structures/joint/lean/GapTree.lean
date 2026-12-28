import Mathlib.Tactic

/-!
Weighted independent-set bound for an arbitrary finite distribution of
gaps. A split with many children may be encoded by repeated binary splits
with the same label. No independence between decisions is assumed.
-/
namespace GapTree
open Finset
noncomputable section
inductive Tree (P : Type*) where
  | leaf (w : ℝ) (hw : 0 ≤ w)
  | node (p : P) (a b : Tree P)

variable {P Ω : Type*}

def mass : Tree P → ℝ
  | .leaf w _ => w
  | .node _ a b => mass a + mass b

def peak : Tree P → ℝ
  | .leaf w _ => w
  | .node _ a b => max (peak a) (peak b)

/-- An independent set can use both subtrees only at a gap. -/
def best (gap : P → Bool) : Tree P → ℝ
  | .leaf w _ => w
  | .node p a b => if gap p then best gap a + best gap b
                      else max (best gap a) (best gap b)

def toll (gap : P → Bool) : Tree P → ℝ
  | .leaf _ _ => 0
  | .node p a b => toll gap a + toll gap b +
      (if gap p then min (peak a) (peak b) else 0)

theorem peak_nonneg (t : Tree P) : 0 ≤ peak t := by
  induction t with
  | leaf w hw => exact hw
  | node p a b ia ib => exact le_max_of_le_left ia

theorem toll_nonneg (g : P → Bool) (t : Tree P) : 0 ≤ toll g t := by
  induction t with
  | leaf => exact le_rfl
  | node p a b ia ib =>
    simp only [toll]
    exact add_nonneg (add_nonneg ia ib)
      (ite_nonneg (le_min (peak_nonneg a) (peak_nonneg b)) le_rfl)

theorem packing (g : P → Bool) (t : Tree P) :
    best g t ≤ peak t + toll g t := by
  induction t with
  | leaf => simp [toll, peak, best]
  | node p a b ia ib =>
    simp only [peak, best, toll]
    split
    · linarith [max_add_min (peak a) (peak b)]
    · have h1 := toll_nonneg g a
      have h2 := toll_nonneg g b
      apply max_le
      · linarith [le_max_left (peak a) (peak b)]
      · linarith [le_max_right (peak a) (peak b)]

variable (S : Finset Ω) (w : Ω → ℝ) (gap : Ω → P → Bool)
  (δ : ℝ) (rare : ∀ p, (∑ x ∈ S, if gap x p then w x else 0) ≤ δ)

include rare in
theorem expected_toll (t : Tree P) :
    ∑ x ∈ S, w x * toll (gap x) t ≤ δ * (mass t - peak t) := by
  induction t with
  | leaf => simp [mass, peak, toll]
  | node p a b ia ib =>
    have bound : ∑ x ∈ S, w x * (if gap x p then min (peak a) (peak b) else 0)
        ≤ δ * min (peak a) (peak b) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (rare p)
        (le_min (peak_nonneg a) (peak_nonneg b)))
      rw [sum_mul]
      exact sum_le_sum fun i _ => by split <;> simp
    simp only [toll, mul_add, sum_add_distrib, mass, peak]
    linarith [congrArg (fun v => δ * v) (max_add_min (peak a) (peak b))]
include rare in
theorem expected_best (hw : ∀ x ∈ S, 0 ≤ w x) (hw1 : ∑ x ∈ S, w x = 1)
    (t : Tree P) : ∑ x ∈ S, w x * best (gap x) t ≤
      peak t + δ * (mass t - peak t) := by
  calc
    _ ≤ ∑ x ∈ S, w x * (peak t + toll (gap x) t) := by
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (packing _ _) (hw x hx)
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul]
      exact add_le_add le_rfl (expected_toll S w gap δ rare t)

theorem absorb {N D B K δ : ℝ} (hn : 0 ≤ N) (hd : 0 < D)
    (hδ : 2*δ ≤ 1/4) (h : N/2 ≤ K*B/D + 2*δ*N) :
    D*N ≤ 4*K*B := by
  have hh : N/4 ≤ K*B/D := by linarith [mul_le_mul_of_nonneg_right hδ hn]
  linarith [(le_div_iff₀ hd).mp hh]

end
end GapTree
#print axioms GapTree.packing
#print axioms GapTree.expected_toll
#print axioms GapTree.expected_best
#print axioms GapTree.absorb
