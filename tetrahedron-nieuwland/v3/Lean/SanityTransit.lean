import Lower
noncomputable section
namespace Tetra.Sanity
open Real Metric
set_option maxHeartbeats 1200000

theorem compact_shadow (P : I → Space) (g : Motion) : IsCompact (shadow P g) := by
  rw [shadow_hull]
  exact (Set.finite_range _).isCompact_convexHull ℝ

theorem margin {P : I → Space} {s : ℝ} {f g : Motion} {t : Plane}
    (fit : ∀ x ∈ shadow P g, s • x + t ∈ interior (shadow P f)) :
    ∃ ε : ℝ, 0 < ε ∧ cthickening ε ((fun x => s • x+t) '' shadow P g) ⊆
      interior (shadow P f) := by
  have cp : IsCompact ((fun x => s • x+t) '' shadow P g) :=
    (compact_shadow P g).image (by fun_prop)
  exact cp.exists_cthickening_subset_open isOpen_interior (by rintro _ ⟨x,hx,rfl⟩; exact fit x hx)

/-- Strict clearance has slack in the scale, even without rotating or moving the apertures. -/
theorem enlarge {P : I → Space} {s : ℝ} (h : PassageAt P s) :
    ∃ r > s, PassageAt P r := by
  obtain ⟨ps,f,g,t,fp,gp,fit⟩ := h
  obtain ⟨ε,ep,sep⟩ := margin fit
  obtain ⟨C,hC⟩ := (compact_shadow P g).isBounded.exists_norm_le
  let d := ε/(|C|+1)
  have dp : 0 < d := by unfold d; positivity
  refine ⟨s+d,by linarith,add_pos ps dp,f,g,t,fp,gp,?_⟩
  intro x hx
  apply sep
  refine mem_cthickening_of_dist_le _ (s • x+t) _ _ ⟨x,hx,rfl⟩ ?_
  rw [dist_add_right,dist_eq_norm,add_smul,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos dp]
  have h' : d*(|C|+1) = ε := div_mul_cancel₀ _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (by linarith [hC x hx,le_abs_self C] : ‖x‖ ≤ |C|+1) dp.le).trans h'.le

theorem strict_only {P : I → Space} (ind : AffineIndependent ℝ P)
    {s : ℝ} (h : PassageAt P s) : s < nieuwland P := by
  obtain ⟨r,hr,k⟩ := enlarge h
  exact hr.trans_le (le_csSup (bdd ind) k)

theorem endpoint_excluded {P : I → Space} (ind : AffineIndependent ℝ P) :
    ¬ PassageAt P (nieuwland P) := fun h => lt_irrefl _ (strict_only ind h)

/-- In the unscaled host frame, the plug is uniformly enlarged and
translated parallel to the third coordinate with no change of orientation. -/
def atTime (g : Motion) (s : ℝ) (t : Plane) (r : ℝ) (p : Space) : Space :=
  s • g p + !₂[t.1,t.2,r]

theorem drop_axis (g : Motion) (s : ℝ) (t : Plane) (r : ℝ) (p : Space) :
    proj (atTime g s t r p) = s • proj (g p) + t := by
  simp only [atTime,map_add,map_smul]
  rfl

theorem nonexpanding (x y : Space) : dist (proj x) (proj y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,Prod.norm_def]
  exact max_le ((x-y).norm_apply_le 0) ((x-y).norm_apply_le 1)

/-- A straight open convex bore with positive three-dimensional separation
at all times. The plug starts below and finishes above the full host. -/
def Transit (P : I → Space) (s : ℝ) : Prop :=
  0 < s ∧ ∃ (f g : Motion) (t : Plane) (U : Set Plane) (ε R : ℝ),
    Proper f ∧ Proper g ∧ 0 < ε ∧ 0 < R ∧ IsOpen U ∧ Convex ℝ U ∧
    closure U ⊆ interior (shadow P f) ∧
    (∀ p ∈ body P, ∀ r : ℝ, ∀ y : Space, dist y (atTime g s t r p) ≤ ε → proj y ∈ U) ∧
    (∀ p ∈ body P, ∀ x ∈ body P, atTime g s t (-R) p 2 < f x 2 ∧
      f x 2 < atTime g s t R p 2)

theorem transit {P : I → Space} {s : ℝ} (h : PassageAt P s) : Transit P s := by
  obtain ⟨ps,f,g,t,fp,gp,fit⟩ := h
  obtain ⟨ε,ep,sep⟩ := margin fit
  let K := (fun x => s • x+t) '' shadow P g
  have cv : Convex ℝ K := by
    simpa only [K,add_comm t] using (shadow_convex P g).affinity t s
  have cp : IsCompact (body P) := (Set.finite_range _).isCompact_convexHull ℝ
  obtain ⟨C,hC⟩ := (cp.image f.continuous).isBounded.exists_norm_le
  obtain ⟨D,hD⟩ := (cp.image g.continuous).isBounded.exists_norm_le
  let R := |C|+s*|D|+1
  refine ⟨ps,f,g,t,thickening ε K, ε/2,R,fp,gp,half_pos ep,by unfold R; positivity,
    isOpen_thickening,cv.thickening _,(closure_thickening_subset_cthickening ε K).trans sep,?_,?_⟩
  · intro p hp r y hy
    refine mem_thickening_iff.mpr ⟨proj (atTime g s t r p),?_,?_⟩
    · rw [drop_axis]
      exact ⟨proj (g p),⟨g p,⟨p,hp,rfl⟩,rfl⟩,rfl⟩
    · exact (nonexpanding _ _).trans_lt (hy.trans_lt (half_lt_self ep))
  · intro p hp x hx
    have xf := ((f x).norm_apply_le 2).trans ((hC _ ⟨x,hx,rfl⟩).trans (le_abs_self C))
    have pg := ((g p).norm_apply_le 2).trans ((hD _ ⟨p,hp,rfl⟩).trans (le_abs_self D))
    rw [Real.norm_eq_abs] at xf pg
    have l := mul_le_mul_of_nonneg_left (abs_le.mp pg).1 ps.le
    have u := mul_le_mul_of_nonneg_left (abs_le.mp pg).2 ps.le
    change s*g p 2 + -R < f x 2 ∧ f x 2 < s*g p 2 + R
    unfold R
    constructor <;> linarith only [l,u,abs_le.mp xf]

theorem guaranteed_transit (P : I → Space) (ind : AffineIndependent ℝ P)
    (s : ℝ) (pos : 0 < s)
    (lt : s < 2*Real.sqrt 3 - Real.sqrt 6 + Spike.C * (1-shortest P/longest P)) :
    Transit P s := transit (straight_passage P ind s pos lt)

#print axioms guaranteed_transit
#print axioms endpoint_excluded
end Tetra.Sanity
