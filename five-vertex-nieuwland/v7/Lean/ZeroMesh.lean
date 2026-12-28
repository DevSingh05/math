import GridCriterion
import BoxCore
noncomputable section
namespace Five.Box7
open Tetra FourVertex Cells Passage5 Set Metric Filter Topology
open Nieuwland.Other.LowestNuTriangularBipyramid
set_option maxHeartbeats 3200000
set_option maxRecDepth 21000

theorem isOpen_local (w : ℝ) : IsOpen {P | localBox w P} := by
  unfold localBox edge
  simp only [Set.ofPred_and,Set.ofPred_forall,Set.ofPred_exists]
  repeat' first
    | apply IsOpen.inter
    | apply isOpen_iUnion; intro σ
    | apply isOpen_iInter_of_finite; intro k
    | apply isOpen_lt <;> fun_prop

theorem isOpen_good (w : ℝ) :
    IsOpen {p : Cells.E × ℝ | good w p.1 p.2} := by
  have u : Continuous (fun p : Cells.E × ℝ => geom p.1) := geom_cont.comp continuous_fst
  exact ((isOpen_local w).preimage u).union (Five.Open.open_fits.preimage
    (u.prodMk (show Continuous (fun p : Cells.E × ℝ => Origin.scale+13000*p.2) by fun_prop)))

theorem isClosed_screen : IsClosed {p : Cells.E × ℝ | screen p.1 p.2} := by
  unfold screen
  simp only [Set.ofPred_and,Set.ofPred_forall,Set.ofPred_exists]
  refine IsClosed.inter (isClosed_le continuous_const (by fun_prop)) (IsClosed.inter ?_ ?_)
  · apply isClosed_iUnion_of_finite
    intro i
    have u : Continuous (fun x : Cells.E => ix x 2 i) :=
      continuousOn_univ.mp (coord i 2).continuousOn
    exact isClosed_le continuous_const ((u.comp continuous_fst).abs.add (by fun_prop))
  · apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro j
    have u (k : Vertex) : Continuous (fun p : Cells.E × ℝ => geom p.1 k) :=
      (continuous_apply k).comp (geom_cont.comp continuous_fst)
    exact isClosed_le ((u i).dist (u j)) (by fun_prop)

def failures (w : ℝ) : Set (Cells.E × ℝ) :=
  ((closedBall (0:Cells.E) 1 ×ˢ Icc (0:ℝ) 1) ∩ {p | screen p.1 p.2}) \
    {p | good w p.1 p.2}

theorem compact_failures (w : ℝ) : IsCompact (failures w) :=
  (((isCompact_closedBall (0:Cells.E) 1).prod isCompact_Icc).inter_right
    isClosed_screen).diff (isOpen_good w)

theorem diameter (x : Cells.E) : dist (geom x 0) (geom x 1) = 1 := by
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  norm_num [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,Real.dist_eq,geom,data]

theorem local_of_same {w : ℝ} (p : 0 < w) {x : Cells.E} (m : x ∈ core)
    (h : SameShape (geom x)) : localBox w (geom x) := by
  obtain ⟨σ,a,b,c,u,v,t⟩ := ModelEdges.of_same m.2.2.2 ⟨0,1,diameter x⟩ h
  have e {i j : Vertex} {s : ℝ} (g : ModelEdges.edge (geom x) σ i j s) :
      edge w (geom x) σ i j s := by
    unfold ModelEdges.edge at g
    rw [edge,g,sub_self,abs_zero];exact p
  exact ⟨σ,e a,e b,e c,fun i => e (u i),fun i => e (v i),e t⟩

theorem zero_good {w : ℝ} (p : 0 < w) (h : Sharp) {x : Cells.E}
    (m : x ∈ core) : good w x 0 := by
  rcases le_or_gt (number (hull (geom x))) Origin.scale with l|l
  · exact .inl (local_of_same p m ((h _ (genuine m)).2 l))
  · right
    rw [mul_zero,add_zero]
    exact Uniform.passes_below (genuine m) (by linarith only [endpoints.1]) l

theorem positive_mesh {w : ℝ} (p : 0<w) (h : Sharp) {v : Cells.E × ℝ}
    (m : v ∈ failures w) : 0 < v.2 := by
  rcases v with ⟨x,t⟩
  obtain ⟨⟨⟨l,u⟩,e⟩,b⟩ := m
  change t ∈ Icc (0:ℝ) 1 at u
  refine lt_of_le_of_ne u.1 ?_
  intro z
  change 0 = t at z
  subst t
  apply b
  exact zero_good p h (x:=x) ⟨by simpa only [mem_closedBall,dist_zero_right] using l,
    by simpa only [screen,mul_zero,add_zero] using (show screen x 0 from e)⟩
#print axioms positive_mesh
end Five.Box7
