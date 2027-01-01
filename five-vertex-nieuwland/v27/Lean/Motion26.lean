import Series26
/-! A certificate allows independent polynomial quaternions in
both views and a moving translation. The shape and translation
share a positive denominator. -/
namespace Five.Path26
open Tetra FourVertex Cam Tetra.Expansion
set_option maxHeartbeats 4200000
set_option maxRecDepth 33000

structure Plan where
  h : Q Z
  m : Q Z
  b : Z × Z
  path : Vertex → Vertex
  next : Vertex → Vertex

def edge (G : Plan) (d r : ℤ) (P : Vertex → V Z) (i k : Vertex) :=
  let A j := project G.h (P (G.path j))
  side (scalar d) (scalar r) (den G.h) (den G.m) G.b
    (A i) (A (G.next i)) (project G.m (P k))

def accepts (G : Plan) (d r : ℤ) (P : Vertex → V Z) :=
  pos (den G.h) ∧ pos (den G.m) ∧ ∀ i k, pos (edge G d r P i k)
instance (G d r P) : Decidable (accepts G d r P) := by unfold accepts;infer_instance

noncomputable section
def read {n : ℕ} (x : ℝ) (f : Fin n → Z) : Fin n → ℝ := fun i => ev x (f i)
def pair (x : ℝ) (q : Z × Z) : Plane := (ev x q.1,ev x q.2)
@[simp] lemma eval_den (x : ℝ) (f : Q Z) : ev x (den f) = den (read x f) := by
  simp only [den,read,ep,em]

lemma eval_proj (x : ℝ) (f : Q Z) (p : V Z) :
    pair x (project f p) = project (read x f) (read x p) := by
  ext <;> simp [pair,project,dot,xx,yy,read,twice]

lemma eval_side (x : ℝ) (d r u v : Z) (b i j p : Z × Z) :
    ev x (side d r u v b i j p) =
      side (ev x d) (ev x r) (ev x u) (ev x v) (pair x b) (pair x i) (pair x j) (pair x p) := by
  simp only [side,Cam.coord,pair,em,ep,es]

variable {x m : ℝ} {P : Vertex → V Z} {G : Plan} {S : Solid} {d r : ℤ}
theorem placement (k : 0≤x) (pm : 0<m) (pd : 0<d)
    (e : ∀ i, read x (P i)=fun j => m*S i j) (c : accepts G d r P) :
    Witness S ((r:ℝ)/d) := by
  have u := positive k c.1
  have v := positive k c.2.1
  rw [eval_den] at u v
  let H := fun i => view (read x G.h) (S (G.path i))
  refine ⟨_,_,_,_,(m*(d:ℝ))⁻¹ • pair x G.b,orthogonal _ u,orthogonal _ v,fun i => ?_⟩
  have sub : convexHull ℝ (Set.range H) ⊆
      panel S (row (xx (read x G.h)) (den (read x G.h))) (row (yy (read x G.h)) (den (read x G.h))) :=
    convexHull_mono (Set.range_subset_iff.mpr fun j => ⟨G.path j,rfl⟩)
  apply sub
  apply Box7.inside_of_signs
  intro j
  right
  refine ⟨G.next j,?_⟩
  have z := positive k (c.2.2 j i)
  simp only [edge,eval_side,eval_proj,ec,eval_den,e] at z
  rw [proj_id _ _ _ u,proj_id _ _ _ u,proj_id _ _ _ v] at z
  exact sign_id _ _ _ _ _ pm (Int.cast_pos.mpr pd) u v z
#print axioms placement
end
end Five.Path26
