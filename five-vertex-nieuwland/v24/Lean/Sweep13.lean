import Passage12
/-! A freely rotated moving copy in two oblique triangular openings.
Both support coefficients of vertex 2 are retained, including its
longitudinal coordinate. The horizontal translation is free to vary. -/
namespace Five.Sweep13
open Tetra FourVertex Tetra.Expansion Box7 Box7.Pack Atlas Cells Diamond9
open scoped RealInnerProductSpace
set_option maxHeartbeats 5200000
set_option maxRecDepth 27000

abbrev Frame := Aperture11.Frame

def test (B : Box) (v : View) (f : Frame) (w : ℚ) : Prop :=
  ∀ (e : Pattern) (i j : Bool),
    let a := L B v e i
    let b := U B v e j
    (a+b)*w + R*(Aperture11.sup B (Aperture11.mix f (-1) a) +
      Aperture11.sup B (Aperture11.mix f 1 b)) ≤ 1

def validPose (B : Box) (v : View) (f : Frame) (w : ℚ) : Prop :=
  valid B v ∧ v.k ≠ 0 ∧ orthoQ f.u f.v ∧ test B v f w

instance (B v f w) : Decidable (test B v f w) := by unfold test;dsimp only;infer_instance
instance (B v f w) : Decidable (validPose B v f w) := by unfold validPose;infer_instance

noncomputable section
variable {v : View} {B : Box} {f : Frame} {w : ℚ} {x : Cells.E}
def X (f : Frame) (x : Cells.E) (i : Vertex) := (R:ℝ)*Aperture11.val f.u x i
def Y (f : Frame) (x : Cells.E) (w : ℚ) (i : Vertex) :=
  (R:ℝ)*Aperture11.val f.v x i + w

lemma corners (m : Cam.region B x) (n : v.k ≠ 0)
    (h : test B v f w) (e : Pattern) :
    constraint (endpoint (lowX B v) (highX B v) e)
      (Diamond9.ht B v) (X f x) (Y f x w) := by
  intro i j s u
  have sel : pair v e = e := by funext i; simp [pair,n]
  have l : (L B v e i:ℝ) = endpoint (lowX B v) (highX B v) e i/Diamond9.ht B v i := by
    rw [L,Rat.cast_div,pick_eq,sel,Diamond9.ht]
  have r : (U B v e j:ℝ) = (1-endpoint (lowX B v) (highX B v) e j)/Diamond9.ht B v j := by
    rw [U,Rat.cast_div,Rat.cast_sub,Rat.cast_one,pick_eq,sel,Diamond9.ht]
  rw [←l,←r]
  have c := (Rat.cast_le (K:=ℝ)).mpr (h e i j)
  have left := Aperture11.support m f (-1) (L B v e i) s
  have right := Aperture11.support m f 1 (U B v e j) u
  push_cast at c left right
  have bound := mul_le_mul_of_nonneg_left (add_le_add left right)
    (by norm_num [R] : (0:ℝ) ≤ R)
  unfold X Y
  linarith only [c,bound]

theorem witness (m : Cam.region B x) (h : validPose B v f w) :
    Witness (geom x) (R:ℝ) := by
  obtain ⟨a,n,o,t⟩ := h
  have k := Cam.near_mem m
  have b (i : Bool) : lowX B v i ≤ geom x (pole v i) 0 ∧ geom x (pole v i) 0 ≤ highX B v i := k _ _
  have g := extend (a:=fun i => geom x (pole v i) 0) b (corners m n t)
  obtain ⟨dx,d⟩ := (interval _ _ _ _).mp g
  obtain ⟨j,l⟩ := base_points k v
  have c := apices k a
  refine ⟨axis,tilt v,embed f.u,embed f.v,(dx,w),host_ortho a,(orthoQ_iff _ _).mp o,?_⟩
  intro i
  change (X f x i+dx,Y f x w i) ∈ panel (geom x) axis (tilt v)
  rcases le_or_gt 0 (Y f x w i) with y|y
  · exact top (convex_convexHull ℝ _) j l (c false) (Rat.cast_pos.mpr a.2.2.2.2.1) y (d false i)
  exact bottom (convex_convexHull ℝ _) j l (c true)
    (Rat.cast_lt_zero.mpr (a.2.2.2.2.2 n)) y.le (d true i)

theorem accepted (r : Cam.rich B) (h : validPose B v f w) : Twin11.wins B := by
  intro x m
  have j := VerifiedBoxes.independent_base (Cam.near_mem m)
    (show 0 < (B.lo 1:ℚ)/1000000000000 from div_pos (by exact_mod_cast r.1) (by norm_num))
    (show 0 < (B.lo 4:ℚ)/1000000000000 from div_pos (by exact_mod_cast r.2) (by norm_num))
  have l := Five.lower j (by norm_num [Atlas.R]) (witness m h)
  rw [show (Atlas.R:ℝ)=1.00722384 by norm_num [Atlas.R]] at l
  refine ⟨j,l,Uniform.passes_below j (by linarith only [Origin.scale_interval.1]) ?_⟩
  linarith only [l,Origin.scale_interval.2]
#print axioms corners
#print axioms witness
#print axioms accepted
end
end Five.Sweep13
