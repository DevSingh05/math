import Basic
import Mathlib.Tactic.LinearCombination
namespace Tetra.Far
set_option maxHeartbeats 3000000

abbrev K := Fin 5
abbrev J := Fin 6
abbrev Vertex := K → ℤ
abbrev Cell := J → Vertex
abbrev Gap := K → ℝ
def D : ℤ := 2500*2^75
def P : ℤ := 99*2^75
theorem den : 0 < (D:ℝ) := by norm_num [D]

def mid (s : Cell) (i j : J) : Vertex := fun k => (s i k + s j k) / 2
def split (s : Cell) (i j : J) : Cell := fun r => if i = r then mid s i j else s r
def halves (s : Cell) (i j : J) : Prop :=
  ∀ k, mid s i j k + mid s i j k = s i k + s j k
instance (s : Cell) (i j : J) : Decidable (halves s i j) := by unfold halves; infer_instance

noncomputable def decode (v : Vertex) : Gap := fun k => (v k:ℝ) / D
def InCell (s : Cell) (x : Gap) : Prop :=
  ∃ w : J → ℝ, (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧
   ∀ k, x k = ∑ r, w r * decode (s r) k

theorem child {s : Cell} {x : Gap} {i j : J} (ne : i ≠ j) (eq : halves s i j)
    (w : J → ℝ) (hw : ∀ r, 0 ≤ w r) (sum : ∑ r, w r = 1)
    (pts : ∀ k, x k = ∑ r, w r * decode (s r) k) (le : w i ≤ w j) :
    InCell (split s i j) x := by
  let z (r : J) := w r + (if i = r then w i else 0) - (if j = r then w i else 0)
  refine ⟨z,?_,?_,?_⟩
  · intro r
    by_cases hr : j = r
    · subst r; simp [z,ne,le]
    · unfold z; rw [ite_eq_right hr,sub_zero]
      exact add_nonneg (hw _) (by split <;> first | apply hw | exact le_rfl)
  · simp [z, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum]
  · intro k
    have he : decode (mid s i j) k + decode (mid s i j) k =
        decode (s i) k + decode (s j) k := by
      unfold decode
      rw [← add_div, ← add_div, ← Int.cast_add, eq k, Int.cast_add]
    have hpt (r : J) :
        z r * decode (split s i j r) k =
          w r * decode (s r) k + (if i = r then w i * decode (s j) k else 0) -
              (if j = r then w i * decode (s j) k else 0) := by
      by_cases hir : i = r
      · subst r; simp [split,z,Ne.symm ne]; linear_combination w i * he
      by_cases hjr : j = r
      · subst r; simp [split,z,ne]; ring
      · simp [split,z,hir,hjr]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp [pts k]

theorem divide {s : Cell} {x : Gap} {i j : J} (ne : i ≠ j) (eq : halves s i j)
    (h : InCell s x) : InCell (split s i j) x ∨ InCell (split s j i) x := by
  obtain ⟨w,hw,hs,hp⟩ := h
  rcases le_total (w i) (w j) with le|le
  · exact Or.inl (child ne eq w hw hs hp le)
  · have h' : halves s j i := by
      intro k
      simpa only [mid, add_comm (s j k) (s i k)] using eq k
    exact Or.inr (child ne.symm h' w hw hs hp le)

end Tetra.Far
