import Mathlib.Tactic

/-! The uniform return argument and its finite combinatorics in Labels.tex. -/
namespace UniformReturn

/-- In a set with density above two thirds, the three translated
tests have a common point. -/
theorem triple {Ω : Type*} [DecidableEq Ω] (A B C : Finset Ω) (n : ℕ)
    (ha : 2*n < 3*A.card) (hb : 2*n < 3*B.card) (hc : 2*n < 3*C.card)
    (h₁ : (A ∪ B).card ≤ n) (h₂ : ((A ∩ B) ∪ C).card ≤ n) :
    ∃ x, x ∈ A ∧ x ∈ B ∧ x ∈ C := by
  have h3 := Finset.card_union_add_card_inter A B
  have h4 := Finset.card_union_add_card_inter (A ∩ B) C
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < ((A ∩ B) ∩ C).card by omega)
  exact ⟨x, by simpa [and_assoc] using hx⟩

/-- Uniformity of a zero discrepancy on every pair in one cell,
given the separation of the other operators. -/
theorem gap {X : Type*} [PseudoMetricSpace X] (A B C D : X) (η : ℝ)
    (ha : dist A C ≤ η) (hb : dist B D ≤ η)
    (h : A = B) (sep : C = D ∨ 10*η < dist C D) : C = D := by
  rcases sep with hs|hs
  · exact hs
  · subst B
    have he := dist_nonneg (x := A) (y := C)
    linarith [dist_triangle C A D, dist_comm A C]

/-- Multiplicative law of return times. The domain can already
exclude the common null set. -/
theorem multiples {Ω : Type*} (pair hit : Ω → ℤ → Prop)
    (t : ℤ) (origin : ∃ x, pair x t ∧ hit x t)
    (uniform : ∀ n x y, pair x n → pair y n → hit x n → hit y n)
    (density : ∀ n m : ℤ, ∃ x y, pair x n ∧ pair y m ∧ pair x (n+m) ∧
      (hit x n → hit y m → hit x (n+m))) :
    ∀ k : ℕ, ∃ x, pair x ((k+1:ℕ)*t) ∧ hit x ((k+1:ℕ)*t) := by
  intro k
  induction k with
  | zero => simpa using origin
  | succ k ih =>
    obtain ⟨a,hp,hh⟩ := ih
    obtain ⟨b,hq,hg⟩ := origin
    obtain ⟨x,y,hx,hy,hxy,h⟩ := density (((k+1:ℕ):ℤ)*t) t
    have hr : ((k.succ+1:ℕ):ℤ)*t = ((k+1:ℕ):ℤ)*t + t := by
      push_cast
      ring
    rw [hr]
    exact ⟨x,hxy,h (uniform _ a x hp hx hh) (uniform _ b y hq hy hg)⟩

/-- A finite average bounded away from zero contradicts the upper bound
from the continuous spectrum argument. -/
theorem average (n : ℕ) (hn : 0 < n) (η : ℝ) (he : 0 < η)
    (y : ℕ → ℝ) (h : ∀ k < n, 6*η ≤ y k)
    (hu : ∑ k ∈ Finset.range n, y k ≤ 5*η*n) : False := by
  have hl : (n:ℝ)*(6*η) ≤ ∑ k ∈ Finset.range n, y k := by
    simpa using Finset.sum_le_sum (s := Finset.range n) (f := fun _ => 6*η)
      (g := y) (fun k hk => h k (Finset.mem_range.mp hk))
  nlinarith [mul_pos he (show 0 < (n:ℝ) by positivity)]

end UniformReturn

#print axioms UniformReturn.triple
#print axioms UniformReturn.gap
#print axioms UniformReturn.multiples
#print axioms UniformReturn.average
