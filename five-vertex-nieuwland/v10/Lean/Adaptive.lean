import FlexGrid

/-! The comparison margin may use a different center and radius on
every grid cell. A center may also serve a whole block of grid cells. -/
noncomputable section
namespace Five.Adaptive
open Tetra FourVertex Meter Mesh Cells Passage5
set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

def cover (n : ℕ) (Q : Solid) : Prop :=
  ∃ (P : Solid) (c : Space) (R u : ℝ), 0 < R ∧ 0 < u ∧ u < 1 ∧
    Metric.closedBall c R ⊆ hull P ∧
    dist Q P + 0.87/(n:ℝ) ≤ u*R ∧
    Origin.scale * (1+u)/(1-u) ≤ number (hull P)

theorem sound {n : ℕ} {W Q : Solid}
    (d : dist Q W < 0.87/(n:ℝ)) (h : cover n Q) :
    Origin.scale ≤ number (hull W) := by
  obtain ⟨P,c,R,u,r,a,v,b,near,g⟩ := h
  have f : Full P := ⟨c,mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (Metric.closedBall_mem_nhds c r) b)⟩
  have e : dist W P < u*R := (dist_triangle W Q P).trans_lt
    (by rw [dist_comm W Q];linarith only [near,d])
  obtain ⟨i,j⟩ := Bracket.persist a v (Metric.ball_subset_closedBall.trans b) e
  have up := sub_pos.mpr v
  have vp : 0 < 1+u := by linarith
  have fw := Bracket.inflate up f i
  have left := Bracket.converse vp j
  have right := Bracket.shrink up i
  have ceil := Bracket.ceiling fw f (inv_pos.mpr vp) (inv_pos.mpr up) left right
  have z := g.trans ceil
  rw [div_inv_eq_mul,mul_right_comm,← div_eq_mul_inv] at z
  exact le_of_mul_le_mul_right ((div_le_div_iff_of_pos_right up).mp z) vp

def exterior (n : ℕ) : Prop :=
  ∀ q : Fin 8 → ℤ, (∀ i, |q i| ≤ (n:ℤ)) → Full (geom (grid n q)) →
    diameterTest n (geom (grid n q)) →
    ¬Flex.test (geom (grid n q)) → ¬nearNode (geom (grid n q)) →
    Origin.scale * (1+loss n)/(1-loss n) ≤ number (hull (geom (grid n q))) ∨
    cover n (geom (grid n q))

theorem relax {n : ℕ} (h : Flex.exterior n) : exterior n :=
  fun q b f k t z => Or.inl (h q b f k t z)

theorem sufficient (n : ℕ) (hn : 8700000 ≤ (n:ℝ)) (h : exterior n) : Target := by
  apply target_iff_all.mpr
  intro P f
  by_contra! bad
  have cap := (below_cutoff.trans (by norm_num [PassageFive.cutoff] : PassageFive.cutoff < 1.0073)).le
  obtain ⟨q,l,g,r,W,b,m,d⟩ := finite_obstruction cap f bad n (by linarith)
  have near : dist (geom (grid n q)) W < 0.0000001 :=
    d.trans_le ((div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by linarith))
  rcases h q l g (diameter_test m d) (fun k => b.not_ge (Flex.sound near k))
    (fun k => b.not_ge (node_sound near k)) with old|new
  · exact r.not_ge old
  · exact b.not_ge (sound d new)

#print axioms sound
#print axioms relax
#print axioms sufficient
end Five.Adaptive
