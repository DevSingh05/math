import RatGrid
/-! One rational scale and one fixed finite list work for all sufficiently
fine levels if the minimum has the asserted rigidity. -/
noncomputable section
namespace Five.Box7
open Tetra Tetra.Expansion FourVertex Meter Cells Passage5 Five.Open Set Filter Metric
set_option maxHeartbeats 3600000
set_option maxRecDepth 23000

def field (c : RCard) (r : ℚ) : Set Cells.E :=
  {x | Ortho2 (embed c.a) (embed c.b) ∧ Ortho2 (embed c.c) (embed c.d) ∧
    ∀ i, positive (fun j => shot (embed c.a) (embed c.b) (geom x j))
      ((r:ℝ) • shot (embed c.c) (embed c.d) (geom x i)+transQ c.offset)}

lemma open_field (r : ℚ) (c : RCard) : IsOpen (field c r) := by
  unfold field
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine IsOpen.inter (isOpen_const) (IsOpen.inter (isOpen_const) ?_)
  apply isOpen_iInter_of_finite
  intro i
  have a : Continuous (fun x : Cells.E => fun j => shot (embed c.a) (embed c.b) (geom x j)) := by
    have h : Continuous (fun P : Solid => fun j => shot (embed c.a) (embed c.b) (P j)) := by
      apply continuous_pi;intro j;unfold shot;fun_prop
    exact h.comp geom_cont
  have b : Continuous (fun P : Solid => (r:ℝ) • shot (embed c.c) (embed c.d) (P i)+transQ c.offset) := by
    unfold shot;fun_prop
  exact openPositive.preimage (a.prodMk (b.comp geom_cont))

lemma get_field {r : ℚ} {x : Cells.E} (p : passes (hull (geom x)) (r:ℝ)) :
    ∃ c, x ∈ field c r := by
  obtain ⟨a,b,c,d,l,k,A,B,C,D,e⟩ := rational_positive p
  obtain ⟨u,rfl⟩ := represent A
  obtain ⟨v,rfl⟩ := represent B
  obtain ⟨w,rfl⟩ := represent C
  obtain ⟨z,rfl⟩ := represent D
  exact ⟨⟨u,v,w,z,(l,k)⟩,e⟩

def outside (t : ℝ) : Set Cells.E :=
  (closedBall (0:Cells.E) 1 ∩ {x | screen x t}) \ {x | localBox 0.00196 (geom x)}

theorem compact_outside (t : ℝ) : IsCompact (outside t) :=
  ((isCompact_closedBall (0:Cells.E) 1).inter_right
    (isClosed_screen.preimage (continuous_id.prodMk (continuous_const (y:=t))))).diff
    ((isOpen_local _).preimage geom_cont)

theorem at_scale (h : Sharp) :
    ∃ (t : ℝ) (r : ℚ), 0<t ∧ Origin.scale+13000*t < (r:ℝ) ∧
      ∀ x ∈ outside t, passes (hull (geom x)) (r:ℝ) := by
  obtain ⟨δ,u,k⟩ := buffer (by norm_num : (0:ℝ) < 0.00196) h
  let t := min δ 1/3
  have p : 0 < t := by dsimp [t];positivity
  have l : 2*t < δ := by unfold t;linarith only [min_le_left δ 1,u]
  have v : 2*t ≤ 1 := by unfold t;linarith only [min_le_right δ 1]
  obtain ⟨r,a,b⟩ := exists_rat_btwn
    (show Origin.scale+13000*t < Origin.scale+13000*(2*t) by linarith)
  refine ⟨t,r,p,a,?_⟩
  rintro x ⟨⟨m,y⟩,z⟩
  have big : screen x (2*t) := by
    obtain ⟨s,⟨i,d⟩,e⟩ := y
    exact ⟨by linarith,⟨i,by linarith⟩,fun j k => by linarith only [e j k,p]⟩
  have q : good 0.00196 x (2*t) := by
    by_contra no
    exact l.not_ge (k (x,2*t) ⟨⟨⟨m,by exact ⟨by positivity,v⟩⟩,big⟩,no⟩)
  exact Uniform.smaller (by linarith only [endpoints.1,p,a]) b (q.resolve_left z)

end Five.Box7
