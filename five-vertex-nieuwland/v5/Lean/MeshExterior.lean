import MeshLoss
import MeshLocal

/-! A sufficient condition for the proposed scalar bound on one finite
grid. The condition is a hypothesis. No claim of full coverage is made. -/
noncomputable section
namespace Five.Mesh
open Cells Tetra Meter FourVertex Passage5
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

def nearNode (Q : Solid) : Prop :=
  ∃ u ∈ nodes, dist Q (geom (grid 5 (unshape u))) ≤ 0.0019

theorem node_sound {P Q : Solid} (d : dist Q P < 0.0000001) (h : nearNode Q) :
    Origin.scale ≤ number (hull P) := by
  obtain ⟨s,k,near⟩ := h
  have r : dist P (geom (grid 5 (unshape s))) < 0.087*(1/45:ℝ) :=
    (dist_triangle P Q _).trans_lt (by rw [dist_comm P Q];linarith only [near,d])
  obtain ⟨_,b⟩ := center_large (z:=unshape s) (nodeConditions s k)
  have t := (tube b (strong s k).1 r).2.1
  exact (below_cutoff.trans ((by norm_num [PassageFive.cutoff] : PassageFive.cutoff < 1.0073).trans t)).le

def diameterTest (n : ℕ) (Q : Solid) : Prop :=
  ∀ i j, dist (Q i) (Q j) ≤ 1 + 1.74/(n:ℝ)

theorem diameter_test {W Q : Solid} {n : ℕ}
    (m : ∀ i j, dist (W i) (W j) ≤ 1) (d : dist Q W < 0.87/(n:ℝ)) :
    diameterTest n Q := by
  intro i j
  have r := (dist_le_pi_dist Q W i).trans_lt d
  have t := (dist_le_pi_dist Q W j).trans_lt d
  rw [dist_comm] at t
  rw [show (1.74:ℝ)/n = 0.87/n + 0.87/n by ring]
  linarith only [dist_triangle (Q i) (W i) (Q j),dist_triangle (W i) (W j) (Q j),r,t,m i j]

def exterior (n : ℕ) : Prop :=
  ∀ q : Fin 8 → ℤ, (∀ i, |q i| ≤ (n:ℤ)) → Full (geom (grid n q)) →
    diameterTest n (geom (grid n q)) →
    ¬localTest (geom (grid n q)) → ¬nearNode (geom (grid n q)) →
    Origin.scale * (1+loss n)/(1-loss n) ≤ number (hull (geom (grid n q)))

/-- A single denominator with the specified slack suffices. -/
theorem sufficient (n : ℕ) (hn : 8700000 ≤ (n:ℝ)) (h : exterior n) : Target := by
  apply target_iff_all.mpr
  intro P f
  by_contra! bad
  have cap := (below_cutoff.trans (by norm_num [PassageFive.cutoff] : PassageFive.cutoff < 1.0073)).le
  obtain ⟨q,l,g,r,W,b,m,d⟩ := finite_obstruction cap f bad n (by linarith)
  have near : dist (geom (grid n q)) W < 0.0000001 :=
    d.trans_le ((div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by linarith))
  exact r.not_ge (h q l g (diameter_test m d) (fun k => b.not_ge (local_sound near k))
    (fun k => b.not_ge (node_sound near k)))

#print axioms node_sound
#print axioms sufficient
end Five.Mesh
