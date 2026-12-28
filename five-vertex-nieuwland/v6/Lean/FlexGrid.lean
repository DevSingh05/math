import MeshFlex
import MeshExterior

/-! A local distance test allowing extra scaling. The single-grid
inequality away from the certified regions is still a hypothesis. -/
noncomputable section
namespace Five.Flex
open Tetra FourVertex Meter Mesh Cells Passage5
set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

theorem includes {Q : Solid} (h : Mesh.localTest Q) : test Q := by
  obtain ⟨σ,a,b,c,u,v,w⟩ := h
  have e {i j : Vertex} {y : ℝ} (f : Mesh.localEdge Q σ i j y) : edge 1 Q σ i j y := by
    rw [edge,one_mul]
    exact le_trans f (by norm_num)
  exact ⟨1,zero_lt_one,le_rfl,σ,e a,e b,e c,fun i => e (u i),fun i => e (v i),e w⟩

def exterior (n : ℕ) : Prop :=
  ∀ q : Fin 8 → ℤ, (∀ i, |q i| ≤ (n:ℤ)) → Full (geom (grid n q)) →
    diameterTest n (geom (grid n q)) →
    ¬test (geom (grid n q)) → ¬nearNode (geom (grid n q)) →
    Origin.scale * (1+loss n)/(1-loss n) ≤ number (hull (geom (grid n q)))

theorem relax {n : ℕ} (h : Mesh.exterior n) : exterior n :=
  fun q b f k t => h q b f k (fun e => t (includes e))

theorem sufficient (n : ℕ) (hn : 8700000 ≤ (n:ℝ)) (h : exterior n) : Target := by
  apply target_iff_all.mpr
  intro P f
  by_contra! bad
  have cap := (below_cutoff.trans (by norm_num [PassageFive.cutoff] : PassageFive.cutoff < 1.0073)).le
  obtain ⟨q,l,g,r,W,b,m,d⟩ := finite_obstruction cap f bad n (by linarith)
  have near : dist (geom (grid n q)) W < 0.0000001 :=
    d.trans_le ((div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by linarith))
  exact r.not_ge (h q l g (diameter_test m d) (fun k => b.not_ge (sound near k))
    (fun k => b.not_ge (node_sound near k)))

#print axioms relax
#print axioms sufficient
end Five.Flex
