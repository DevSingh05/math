import FlatTransfer
import MeshRound
import MeshCover

/-! A finite one-sided approximation to the global lower bound. Ties and
non-extreme points are deliberately retained on this rounded grid. -/
noncomputable section
namespace Five.Mesh
open Cells Tetra FourVertex Meter Metric
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def loss (n : ℕ) : ℝ := 6090/(n:ℝ)

theorem finite_obstruction {s : ℝ} (cap : s ≤ 1.0073) {P : Solid} (f : Full P)
    (bad : number (hull P) < s) (n : ℕ) (hn : 6090 < (n:ℝ)) :
    ∃ q : Fin 8 → ℤ, (∀ i, |q i| ≤ (n:ℤ)) ∧ Full (geom (grid n q)) ∧
      number (hull (geom (grid n q))) < s * (1 + loss n)/(1 - loss n) ∧
      ∃ W : Solid, number (hull W) < s ∧ (∀ i j, dist (W i) (W j) ≤ 1) ∧
        dist (geom (grid n q)) W < 0.87/(n:ℝ) := by
  have pn : 0 < (n:ℝ) := by linarith
  obtain ⟨x,g,hx,kx⟩ := normalized f (bad.trans_le cap)
  let X := ix x 0
  let Y := ix x 1
  let Z := ix x 2
  let w := vec X Y Z
  have eq : geom w = Flat.geom X Y Z := chart _ _ _ g.1
  have e : geom w = geom x := eq.trans (geom_eq x).symm
  have fw : Full (geom w) := e.symm ▸ hx
  have low : number (hull (geom w)) < s := by rw [e,kx];exact bad
  have thick := Radial.thickness g.1 g.2.1 g.2.2
    (by rw [←eq];exact fw) (by rw [←eq];exact low.trans_le cap)
  obtain ⟨c,b⟩ := Radial.ball (Radon5.ball_control g.1 g.2.1 thick)
  rw [←eq] at b
  obtain ⟨q,d,near⟩ := rounded pn (size _ _ _ g.1)
  have u : 0 < loss n := by unfold loss; positivity
  have v : loss n < 1 := (div_lt_one pn).mpr hn
  have delta : dist (geom (grid n q)) (geom w) < loss n*(1/7000) := by
    rw [show loss n * (1/7000) = 0.87/(n:ℝ) by unfold loss; ring];exact near
  obtain ⟨a,t⟩ := Bracket.persist u v (ball_subset_closedBall.trans b) delta
  have l := sub_pos.mpr v
  have r : 0 < 1+loss n := by positivity
  have fq := Bracket.inflate l fw a
  refine ⟨q,d,fq,(Bracket.ceiling fw fq l r a t).trans_lt
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right low r) l),geom w,low,?_,near⟩
  intro i j
  rw [eq]
  have ds := g.1.2.2.2.2.2.2.2.2.2 i j
  apply le_of_sq_le_sq _ zero_le_one
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,one_pow]
  simp only [Real.dist_eq,sq_abs]
  exact ds

theorem finite_bound {s : ℝ} (cap : s ≤ 1.0073) (n : ℕ) (hn : 6090 < (n:ℝ))
    (test : ∀ q : Fin 8 → ℤ, (∀ i, |q i| ≤ (n:ℤ)) → Full (geom (grid n q)) →
      s * (1 + loss n)/(1 - loss n) ≤ number (hull (geom (grid n q)))) :
    ∀ P : Solid, Full P → s ≤ number (hull P) := by
  intro P f
  by_contra! bad
  obtain ⟨q,h,k,b,_⟩ := finite_obstruction cap f bad n hn
  exact b.not_ge (test q h k)

#print axioms finite_obstruction
#print axioms finite_bound
end Five.Mesh
