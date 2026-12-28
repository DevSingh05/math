import SpikePattern
noncomputable section
namespace Tetra.Spike
open Pattern Block
set_option maxHeartbeats 3500000

theorem solve_dot (x : Row) (a : I) (h : Bary x) (hs : ∀ j, 0 < x j → allowed j (dot a)) :
    x = dotRow 1 a := by
  have out (j : I) (hj : a ≠ j) : x j = 0 :=
    le_antisymm (le_of_not_gt fun p => hj (hs j p)) (h.1 j)
  have ha : x a = 1 := by
    rw [← h.2,Finset.sum_eq_single a]
    · intro j _ hj; exact out j (Ne.symm hj)
    · simp
  funext j
  by_cases y : a=j
  · subst j; simp [dotRow,atom,ha]
  · simp [dotRow,atom,y,out j y]

theorem solve_edge (x : Row) (a b : I) (hab : a < b)
    (h : Bary x) (hs : ∀ j, 0 < x j → allowed j (edge a b)) :
    ∃ u, unit u ∧ x = edgeRow 1 u a b := by
  have out (j : I) (ha : a ≠ j) (hb : b ≠ j) : x j = 0 :=
    le_antisymm (le_of_not_gt fun p => (hs j p : a=j ∨ b=j).elim ha hb) (h.1 j)
  have eq : x a+x b=1 := by
    have px : ∑ i ∈ ({a,b} : Finset I), x i = 1 := by
      rw [←h.2]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ nj
      simp at nj
      exact out j (Ne.symm nj.1) (Ne.symm nj.2)
    simpa [hab.ne] using px
  refine ⟨x b, ⟨h.1 b,by linarith [h.1 a]⟩,?_⟩
  funext j
  by_cases ha : a=j
  · subst j; simp [edgeRow,atom,Ne.symm hab.ne];linarith
  by_cases hb : b=j
  · subst j; simp [edgeRow,atom,hab.ne]
  simp [edgeRow,atom,ha,hb,out j ha hb]

theorem solve_face (x : Row) (a b c : I) (hab : a < b) (hbc : b < c)
    (h : Bary x) (hs : ∀ j, 0 < x j → allowed j (face a b c)) :
    ∃ u v, unit u ∧ unit v ∧ x = faceRow 1 u v a b c := by
  have out (j : I) (ha : a ≠ j) (hb : b ≠ j) (hc : c ≠ j) : x j = 0 :=
    le_antisymm (le_of_not_gt fun p =>
      (hs j p : a=j ∨ b=j ∨ c=j).elim ha (fun r => r.elim hb hc)) (h.1 j)
  have hac := hab.trans hbc
  have eq : x a+(x b+x c)=1 := by
    have px : ∑ i ∈ ({a,b,c} : Finset I), x i = 1 := by
      rw [←h.2]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ nj
      simp at nj
      exact out j (Ne.symm nj.1) (Ne.symm nj.2.1) (Ne.symm nj.2.2)
    simpa [hab.ne,hbc.ne,hac.ne] using px
  let u := x b+x c
  have hu : 0 ≤ u := add_nonneg (h.1 b) (h.1 c)
  have hx : ∃ v, unit v ∧ u*v=x c := by
    rcases eq_or_lt_of_le hu with h0|hp
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by unfold u at *;linarith [h.1 b,h.1 c]⟩
    · exact ⟨x c/u,⟨div_nonneg (h.1 c) hu,(div_le_one hp).mpr (le_add_of_nonneg_left (h.1 b))⟩,
          mul_div_cancel₀ _ hp.ne'⟩
  obtain ⟨v,hv,e⟩ := hx
  refine ⟨u,v,⟨hu,by unfold u;linarith [h.1 a]⟩,hv,?_⟩
  funext j
  by_cases ha : a=j
  · subst j; simp [faceRow,atom,Ne.symm hab.ne,Ne.symm hac.ne];unfold u;linarith
  by_cases hb : b=j
  · subst j; simp [faceRow,atom,hab.ne,Ne.symm hbc.ne];unfold u at *;linarith
  by_cases hc : c=j
  · subst j; simp [faceRow,atom,hac.ne,hbc.ne,e]
  simp [faceRow,atom,ha,hb,hc,out j ha hb hc]

theorem solve_rows (W : I → Row) (t : Pattern) (valid : legal t = true)
    (hw : stochastic W) (h : onSlots W t) :
    ∃ x y, unit x ∧ unit y ∧ W = chart t x y := by
  cases t with
  | top i j l a b c =>
    simp [legal] at valid
    have s := solve_dot _ i (hw 0) (h 0)
    have t := solve_dot _ j (hw 1) (h 1)
    have u := solve_dot _ l (hw 2) (h 2)
    obtain ⟨x,y,hx,hy,v⟩ := solve_face _ a b c valid.1 valid.2 (hw 3) (h 3)
    refine ⟨x,y,hx,hy,?_⟩
    funext k; fin_cases k; exact s;exact t;exact u;exact v
  | middle3 i j a b c l =>
    simp [legal] at valid
    have s := solve_dot _ i (hw 0) (h 0)
    have t := solve_dot _ j (hw 1) (h 1)
    obtain ⟨x,y,hx,hy,u⟩ := solve_face _ a b c valid.1 valid.2 (hw 2) (h 2)
    have v := solve_dot _ l (hw 3) (h 3)
    refine ⟨x,y,hx,hy,?_⟩
    funext k; fin_cases k; exact s;exact t;exact u;exact v
  | pair i j a b c d =>
    simp [legal] at valid
    have s := solve_dot _ i (hw 0) (h 0)
    have t := solve_dot _ j (hw 1) (h 1)
    obtain ⟨x,hx,u⟩ := solve_edge _ a b valid.1 (hw 2) (h 2)
    obtain ⟨y,hy,v⟩ := solve_edge _ c d valid.2 (hw 3) (h 3)
    refine ⟨x,y,hx,hy,?_⟩
    funext k; fin_cases k; exact s;exact t;exact u;exact v
  | twins i a b c d l =>
    simp [legal] at valid
    have s := solve_dot _ i (hw 0) (h 0)
    obtain ⟨x,hx,t⟩ := solve_edge _ a b valid.1 (hw 1) (h 1)
    obtain ⟨y,hy,u⟩ := solve_edge _ c d valid.2 (hw 2) (h 2)
    have v := solve_dot _ l (hw 3) (h 3)
    refine ⟨x,y,hx,hy,?_⟩
    funext k; fin_cases k; exact s;exact t;exact u;exact v

end Tetra.Spike
