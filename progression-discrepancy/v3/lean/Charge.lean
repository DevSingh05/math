import Mathlib.Tactic
import Mathlib.Algebra.Order.Round

namespace Charge
noncomputable section

def charge (c z : ℝ) := min (min z (1-z)) c

theorem concave {u v t c : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1-t)*charge c u + t*charge c v ≤ charge c ((1-t)*u + t*v) := by
  have h (x : ℝ) : charge c x ≤ x ∧ charge c x ≤ 1-x ∧ charge c x ≤ c := by
    unfold charge
    exact ⟨(min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),min_le_right _ _⟩
  have comb {x y : ℝ} (a : charge c u ≤ x) (b : charge c v ≤ y) :
      (1-t)*charge c u + t*charge c v ≤ (1-t)*x+t*y :=
    add_le_add (mul_le_mul_of_nonneg_left a (by linarith)) (mul_le_mul_of_nonneg_left b ht)
  apply le_min
  · apply le_min
    · exact comb (h u).1 (h v).1
    · linarith only [comb (h u).2.1 (h v).2.1]
  · linarith only [comb (h u).2.2 (h v).2.2]

theorem scaled (s h c : ℝ) :
    charge c (2*(s-h)) = 2*min (min (s-h) (h+1/2-s)) (c/2) := by
  unfold charge
  simp only [min_def]
  split_ifs <;> linarith

theorem cap_add {c a b s : ℝ} (h0 : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : s ≤ a+b) :
    min s c ≤ min a c + min b c := by
  simp only [min_def]
  split_ifs <;> linarith

def δ (x : ℝ) := |x - (round x : ℤ)|

theorem charge_add {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    min (δ (x+y)) c ≤ min (δ x) c + min (δ y) c := by
  have h : δ (x+y) ≤ δ x + δ y := by
    unfold δ
    calc
      _ ≤ |x+y - ((round x + round y : ℤ) : ℝ)| := round_le _ _
      _ = |(x - (round x:ℤ)) + (y - (round y:ℤ))| := by rw [Int.cast_add]; congr 1; ring
      _ ≤ _ := abs_add_le _ _
  apply cap_add hc _ _ h <;> exact abs_nonneg _

theorem three {c : ℝ} (hc : 0 ≤ c) (x y z : ℝ) :
    min (δ (x+y+z)) c ≤ min (δ x) c + min (δ y) c + min (δ z) c := by
  exact (charge_add hc (x+y) z).trans (add_le_add_left (charge_add hc x y) _)

theorem cancel {A B : ℝ} (hA : 0 ≤ A) (hB : B = 6*A)
    (x y z s : ℝ) (hs : s ≤ x+y+z) :
    0 ≤ B*((x+y+z)/6)-A*s := by
  subst B
  nlinarith

end
end Charge
