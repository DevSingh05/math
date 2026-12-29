import LiftSupport

/-! The moving sight line can vary along transverse segments.
Only the longitudinal coordinates must stay fixed in the interpolation. -/
noncomputable section
namespace Five.Lift10
open Tetra FourVertex Box7 Box7.Pack Atlas Cells CornerHull Diamond9
set_option maxHeartbeats 3200000
set_option maxRecDepth 21000

def tiltFit (v : View) (P Q : Solid) (s u w : ℝ) : Prop :=
  ∀ i, (mappedX v Q i+u, Z v Q s w i) ∈ panel P axis (tilt v)

theorem interpolate {P U V : Solid} {v : View} {s t u d w e α β : ℝ}
    (lo : tiltFit v P U s u w) (hi : tiltFit v P V t d e)
    (a : 0 ≤ α) (b : 0 ≤ β) (unit : α+β=1)
    (line : ∀ i, U i 0 = P i 0 ∧ V i 0 = P i 0)
    (avg : ∀ i j, P i j=α*U i j+β*V i j) :
    tiltFit v P P (α*s+β*t) (α*u+β*d) (α*w+β*e) := by
  intro i
  have k := (convex_convexHull ℝ (Set.range (fun j => shot axis (tilt v) (P j))))
    (lo i) (hi i) a b unit
  suffices z : (mappedX v P i+(α*u+β*d), Z v P (α*s+β*t) (α*w+β*e) i) =
      α • (mappedX v U i+u,Z v U s w i) + β • (mappedX v V i+d,Z v V t e i) by
    rw [z];exact k
  apply Prod.ext
  · simp only [mappedX,Prod.fst_add,Prod.smul_fst,smul_eq_mul,avg i 1,avg i 2]
    ring
  · simp only [Z,mappedY,Prod.snd_add,Prod.smul_snd,smul_eq_mul,avg i 1,avg i 2,
      (line i).1,(line i).2]
    ring

theorem moving {P U V : Solid} {B C D : Box} {v : View} {s t w e : ℚ} {α β : ℝ}
    (p : Enclosed N B P) (a0 : boxX B) (c : valid B v) (n : v.k≠0)
    (k : Enclosed N C U) (l : Enclosed N D V)
    (lo : test B C v s w) (hi : test B D v t e)
    (a : 0 ≤ α) (b : 0 ≤ β) (unit : α+β=1)
    (line : ∀ i, U i 0 = P i 0 ∧ V i 0 = P i 0)
    (avg : ∀ i j, P i j=α*U i j+β*V i j) :
    Witness P (R:ℝ) := by
  obtain ⟨u,r⟩ := host_fit p c n k lo
  obtain ⟨d,z⟩ := host_fit p c n l hi
  have f : tiltFit v P U s u w := r
  have g : tiltFit v P V t d e := z
  exact view p a0 c _ _ _ (interpolate f g a b unit line avg)

#print axioms moving
end Five.Lift10
