import RadialBox
/-! Exact scope of the interval criterion. Each shape may choose a
different common multiplier. A failed test excludes a guarantee on
the Cartesian product of distance intervals. The offending distance
vector need not be realizable by any set of five points. -/
namespace Five.RadialBox
open Box7.Pack
set_option maxHeartbeats 2400000

/-- An error is attainable exactly when it dominates every two-edge
relative discrepancy. -/
theorem residual {ι : Type} [Fintype ι] [Nonempty ι] {d t : ι → ℝ} {w : ℝ}
    (pw : 0 ≤ w) (pt : ∀ i, w < t i) (pd : ∀ i, 0 < d i) :
    (∃ r : ℝ, 0 < r ∧ ∀ i, |r*d i-t i| ≤ w) ↔
      ∀ i j, |t i*d j-t j*d i|/(d i+d j) ≤ w := by
  rw [intersection pw pt pd]
  constructor
  · intro h i j
    rw [div_le_iff₀ (add_pos (pd i) (pd j)),abs_le]
    by_cases k : i = j
    · subst j
      rw [sub_self]
      exact ⟨neg_nonpos.mpr (mul_nonneg pw (add_pos (pd i) (pd i)).le),
        mul_nonneg pw (add_pos (pd i) (pd i)).le⟩
    constructor <;> linarith only [h i j k,h j i (Ne.symm k)]
  · intro h i j _
    have l := abs_le.mp ((div_le_iff₀ (add_pos (pd i) (pd j))).mp (h i j))
    linarith only [l]

/-- Exact for independent intervals, including intervals containing zero. -/
theorem equivalent {A : Index → Span} (nonempty : ∀ i, (A i).lo ≤ (A i).hi) :
    compatible A ↔
    ∀ d : Index → ℝ, (∀ i, ((A i).lo:ℝ) ≤ d i ∧ d i ≤ ((A i).hi:ℝ)) →
      ∃ r : ℝ, 0 < r ∧ ∀ i, |r*d i-(target i:ℝ)| ≤ tolerance := by
  refine ⟨fun h _ k => common h k,?_⟩
  intro h
  have order (i) : ((A i).lo:ℝ) ≤ ((A i).hi:ℝ) := by exact_mod_cast nonempty i
  have pw : 0 ≤ (tolerance:ℝ) := by norm_num [tolerance]
  have pt (i : Index) : (tolerance:ℝ) < target i := by
    unfold target
    split_ifs <;> norm_num [tolerance]
  have pl (i) : (0:ℝ) < (A i).lo := by
    obtain ⟨r,p,a⟩ := h (fun j => (A j).lo) (fun j => ⟨le_rfl,order j⟩)
    by_contra! k
    linarith only [mul_nonpos_of_nonneg_of_nonpos p.le k,abs_le.mp (a i),pt i]
  refine ⟨fun i => by exact_mod_cast pl i,?_⟩
  intro i j ne
  let d : Index → ℝ := fun k => if k = j then (A k).hi else (A k).lo
  have e (k) : ((A k).lo:ℝ) ≤ d k ∧ d k ≤ ((A k).hi:ℝ) := by
    unfold d
    split_ifs
    · exact ⟨order k,le_rfl⟩
    · exact ⟨le_rfl,order k⟩
  have v := (intersection pw pt (fun k => (pl k).trans_le (e k).1)).mp (h d e) i j ne
  simp only [d,ne,ite_false,ite_true] at v
  exact_mod_cast v
#print axioms residual
#print axioms equivalent
end Five.RadialBox
