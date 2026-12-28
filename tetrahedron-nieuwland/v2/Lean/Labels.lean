import Basic
noncomputable section
namespace Tetra

theorem transport {e : Edges} {σ : Equiv.Perm I} {x y z : Row}
    (h : View (ordered e σ) x y z) :
    View e (x ∘ σ.symm) (y ∘ σ.symm) (z ∘ σ.symm) := by
  intro i j
  simpa only [Function.comp_apply,ordered,Equiv.apply_symm_apply] using h (σ.symm i) (σ.symm j)

theorem transport_inside {x y : Row} {u v : ℝ} (h : Inside x y u v) (σ : Equiv.Perm I) :
    Inside (x ∘ σ) (y ∘ σ) u v := by
  obtain ⟨w,⟨p,r⟩,a,b⟩ := h
  exact ⟨w ∘ σ, ⟨fun i => p _, (Equiv.sum_comp σ w).trans r⟩,
    (Equiv.sum_comp σ (fun i => w i*x i)).trans a, (Equiv.sum_comp σ (fun i => w i*y i)).trans b⟩

theorem reorder_two {e : Edges} {σ τ : Equiv.Perm I} {s : ℝ} {x y z u v w : Row}
    (h : View (ordered e σ) x y z) (g : View (ordered e τ) u v w)
    (m : ∀ i, Inside x y (s*u i) (s*v i)) : Fits e s :=
  ⟨_,_,_,_,_,_,transport h, transport g,fun i => transport_inside (m (τ.symm i)) σ.symm⟩

theorem reorder {e : Edges} {σ : Equiv.Perm I} {s : ℝ} (h : Fits (ordered e σ) s) :
    Fits e s := by
  obtain ⟨_,_,_,_,_,_,a,b,c⟩ := h
  exact reorder_two a b c

theorem data_order {e : Edges} (h : RegularData e) (σ : Equiv.Perm I) :
    RegularData (ordered e σ) := ⟨fun _ => h.1 _, fun _ _ => h.2 _ _⟩

def Good (e : Edges) : Prop :=
  ∃ P : I → Space, Realizes e P ∧ AffineIndependent ℝ P

theorem Good.perm {e : Edges} (h : Good e) (σ : Equiv.Perm I) :
    Good (ordered e σ) := by
  obtain ⟨P,g,a⟩ := h
  exact ⟨P ∘ σ,fun _ _ => g _ _,a.comp_embedding σ.toEmbedding⟩

theorem Good.data {e : Edges} (h : Good e) : RegularData e := by
  obtain ⟨P,g,_⟩ := h
  constructor
  · intro i; rw [← g,dist_self]; norm_num
  · intro i j; rw [← g,← g,dist_comm]

theorem edge_first {i j : I} (h : i ≠ j) :
    ∃ σ : Equiv.Perm I, σ 0 = i ∧ σ 1 = j := by
  let π := Equiv.swap (0 : I) i
  have p : π 0 = i := Equiv.swap_apply_left ..
  have a : (0 : I) ≠ π.symm j := by
    intro bad
    exact h (p.symm.trans ((congrArg π bad).trans (π.apply_symm_apply _)))
  refine ⟨(Equiv.swap 1 (π.symm j)).trans π,?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (0:I) ≠ 1) a,p]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.apply_symm_apply]

/-- Either cross edge can be moved into slot 02 without disturbing edge 01. -/
theorem cross_first (e : Edges) (rd : RegularData e) (ab : e 0 1 = 1) :
    ∃ σ : Equiv.Perm I, let f := ordered e σ
    f 0 1 = 1 ∧ f 0 2 ≤ f 0 3 ∧ f 0 2 ≤ f 1 2 ∧ f 0 2 ≤ f 1 3 := by
  by_cases h : min (e 0 2) (e 0 3) ≤ min (e 1 2) (e 1 3)
  · rcases le_total (e 0 2) (e 0 3) with p|p
    · rw [min_eq_left p,le_min_iff] at h
      exact ⟨Equiv.refl _,ab,p,h.1,h.2⟩
    · rw [min_eq_right p,le_min_iff] at h
      exact ⟨Equiv.swap 2 3,ab,p,h.2,h.1⟩
  · have g := le_of_not_ge h
    have ba : e 1 0 = 1 := (rd.2 1 0).trans ab
    rcases le_total (e 1 2) (e 1 3) with p|p
    · rw [min_eq_left p,le_min_iff] at g
      exact ⟨Equiv.swap 0 1,ba,p,g.1,g.2⟩
    · rw [min_eq_right p,le_min_iff] at g
      exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3),ba,p,g.2,g.1⟩

theorem min_after_cross (e : Edges) (rd : RegularData e) (ab : e 0 1 = 1)
    (ha : e 0 2 ≤ e 0 3) (hb : e 0 2 ≤ e 1 2) (hc : e 0 2 ≤ e 1 3)
    (t : ℝ) (hi : ∀ i j, e i j ≤ 1) (short : ∃ i j, i ≠ j ∧ e i j = t)
    (lo : ∀ i j, i ≠ j → t ≤ e i j) : e 0 2 = t ∨ e 2 3 = t := by
  have a := lo 0 2 (by decide)
  have b := lo 2 3 (by decide)
  have aux : min (e 0 2) (e 2 3) ≤ t := by
    obtain ⟨i,j,n,eq⟩ := short
    rw [← eq]
    have c := min_le_left (e 0 2) (e 2 3)
    have d := min_le_right (e 0 2) (e 2 3)
    have f := c.trans ((hi 0 2).trans ab.ge)
    have u := c.trans ha
    have v := c.trans hb
    have w := c.trans hc
    have c' := c.trans (rd.2 _ _).le
    have d' := d.trans (rd.2 _ _).le
    have f' := f.trans (rd.2 _ _).le
    have u' := u.trans (rd.2 _ _).le
    have v' := v.trans (rd.2 _ _).le
    have w' := w.trans (rd.2 _ _).le
    fin_cases i <;> fin_cases j <;> first
      | exact (n rfl).elim
      | assumption

  rcases le_total (e 0 2) (e 2 3) with g|g
  · exact Or.inl (le_antisymm ((min_eq_left g).ge.trans aux) a)
  · exact Or.inr (le_antisymm ((min_eq_right g).ge.trans aux) b)
end Tetra
