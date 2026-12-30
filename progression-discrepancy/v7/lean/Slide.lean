import Mathlib.Tactic

/-! The deterministic selection of starts in Section 15.
Time zero is the beginning of the search. The high interval
begins at m. The variables t and b are in points. -/
open Finset
namespace SlidingScores

theorem last_crossing (z : ℕ → ℝ) (m N : ℕ) (hm : m ≤ N) (t : ℝ)
    (low : ∃ i < m, z i ≤ t)
    (up : ∀ i < N, z (i+1) ≤ z i + 2)
    (high : ∀ j, m ≤ j → j ≤ N → t + 2 < z j) :
    ∃ r < m, t < z r ∧ z r ≤ t+2 ∧ ∀ j, r ≤ j → j ≤ N → z r ≤ z j := by
  let I := (range (N+1)).filter (fun k => z k ≤ t)
  have hI : I.Nonempty := by
    obtain ⟨i,hi,hz⟩ := low
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega),hz⟩⟩
  let i := I.max' hI
  have hi := mem_filter.mp (show i ∈ I from max'_mem _ hI)
  have hiN := mem_range.mp hi.1
  have him : i < m := by
    by_contra! h
    linarith [high i h (by omega), hi.2]
  have hn : i+1 ∈ Icc (i+1) N := mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨r,hr,hmin⟩ := exists_min_image (Icc (i+1) N) z ⟨_,hn⟩
  have hb := mem_Icc.mp hr
  have hu : z r ≤ t+2 := by linarith [hmin _ hn, up i (by omega),hi.2]
  have hrm : r < m := by
    by_contra! h
    linarith [high r h hb.2]
  refine ⟨r,hrm,?_,hu,fun j h₁ h₂ => hmin j (mem_Icc.mpr ⟨by omega,h₂⟩)⟩
  by_contra! h
  have hri : r ∈ I := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  have : r ≤ i := le_max' _ _ hri
  omega

theorem sustain (y : ℕ → ℝ) (m N : ℕ) (hm : m ≤ N)
    (b a t slope : ℝ) (ha : 8 ≤ a) (hs : 0 < slope)
    (hc : slope*N ≤ a/4) (ht : b ≤ t) (ht' : t ≤ b+a/2)
    (low : ∃ i < m, y i ≤ b) (up : ∀ i < N, y (i+1) ≤ y i + 2)
    (high : ∀ j, m ≤ j → j ≤ N → b+5*a < y j) :
    ∃ r < m, b < y r ∧ y r ≤ b+a ∧ t < y r-slope*r ∧ y r-slope*r ≤ t+2 ∧
      (∀ j, r < j → j ≤ N → slope*(j-r : ℝ) ≤ y j-y r) ∧
      ∀ j, m ≤ j → j ≤ N → 4*a < y j-y r := by
  let z : ℕ → ℝ := fun j => y j-slope*j
  have sub (j : ℕ) (hj : j ≤ N) : slope*j ≤ a/4 :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hs.le) hc
  have lo : ∃ i < m, z i ≤ t := by
    obtain ⟨i,hi,hy⟩ := low
    exact ⟨i,hi,sub_le_self (y i) (by positivity) |>.trans (hy.trans ht)⟩
  have step (i : ℕ) (hi : i < N) : z (i+1) ≤ z i+2 := by
    simp only [z,Nat.cast_add,Nat.cast_one]
    linarith [up i hi]
  have stop (j : ℕ) (hj : m ≤ j) (hn : j ≤ N) : t+2 < z j := by
    dsimp [z]
    linarith [high j hj hn, sub j hn]
  obtain ⟨r,hr,l,u,v⟩ := last_crossing z m N hm t lo step stop
  dsimp [z] at l u v
  have hu : y r ≤ b+a := by linarith [sub r (by omega)]
  refine ⟨r,hr,?_,hu,l,u,?_,?_⟩
  · linarith [show 0 ≤ slope*r by positivity]
  · intro j hj hN
    linarith [v j hj.le hN]
  · intro j hj hN
    linarith [high j hj hN]

theorem separated (t : ℝ) (z : ℕ → ℝ) (r : ℕ → ℕ)
    (lo : ∀ i, t + 3*i < z (r i)) (hi : ∀ i, z (r i) ≤ t + 3*i+2) :
    Function.Injective r := by
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · have g : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [lo j, hi i, congrArg z eq]
  · exact h
  · have g : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith [lo i, hi j, congrArg z eq]

theorem parity_floor (x y : ℤ) (h : x < y) (he : Even (y-x)) : 2 ≤ y-x := by
  obtain ⟨k,hk⟩ := he
  omega

theorem ordered {z : ℕ → ℝ} {t u : ℝ} {r i s n : ℕ}
    (gap : t + 3 ≤ u) (cv : z r ≤ t + 2) (hn : r ≤ n)
    (last : ∀ k ≤ n, z k ≤ u → k ≤ i) (after : i < s) : r < s :=
  lt_of_le_of_lt (last r hn (by linarith)) after

theorem both_ends {h g u v d : ℝ} (hh : g+6*d < h)
    (hu : |u| ≤ d/2) (hv : |v| ≤ d/2) :
    g+5*d < h+v-u := by
  linarith [(abs_le.mp hu).2, (abs_le.mp hv).1]

#print axioms ordered
#print axioms both_ends
#print axioms last_crossing
#print axioms sustain
#print axioms separated
#print axioms parity_floor
end SlidingScores
