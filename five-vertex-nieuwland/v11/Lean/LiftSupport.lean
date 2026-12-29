import VerticalView

/-! Two triangles share a diameter. Keep the opening of the parent box,
but allow different moving views on opposite transverse faces. -/
namespace Five.Lift10
open Tetra FourVertex Box7 Box7.Pack Atlas Cells CornerHull Diamond9
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def linear3 (C : Box) (a b d : ℚ) (i : Vertex) :=
  max (a * lo C i 0) (a * hi C i 0) + linear C b d i

def sup3 (C : Box) (a b d : ℚ) :=
  let z := linear3 C a b d
  max (max (max (max (z 0) (z 1)) (z 2)) (z 3)) (z 4)

def left3 (C : Box) (v : View) (l t : ℚ) :=
  sup3 C (R*l*t) (R*(l*(-v.e*v.b)-v.a)) (R*(l*(v.e*v.a)-v.b))
def right3 (C : Box) (v : View) (l t : ℚ) :=
  sup3 C (R*l*t) (R*(l*(-v.e*v.b)+v.a)) (R*(l*(v.e*v.a)+v.b))

def test (B C : Box) (v : View) (t w : ℚ) : Prop :=
  ∀ (e : Pattern) (i j : Bool),
    let a := L B v e i
    let b := U B v e j
    (a+b)*w + left3 C v a t + right3 C v b t ≤ 1

instance (B C v t w) : Decidable (test B C v t w) := by
  unfold test;dsimp only;infer_instance
instance (B) : Decidable (boxX B) := by unfold boxX;infer_instance

noncomputable section
variable {P Q : Solid} {B C : Box} {v : View} {w t : ℚ}
lemma support3 (m : Enclosed N C Q) (a b d : ℚ) (i : Vertex) :
    (a:ℝ)*Q i 0 + ((b:ℝ)*Q i 1+(d:ℝ)*Q i 2) ≤ sup3 C a b d := by
  have z : (a:ℝ)*Q i 0 ≤ (max (a*lo C i 0) (a*hi C i 0):ℚ) := by
    rcases le_total (a:ℝ) 0 with p|p
    · exact (mul_le_mul_of_nonpos_left (m i 0).1 p).trans
        (by rw [←Rat.cast_mul];exact Rat.cast_le.mpr (le_max_left _ _))
    exact (mul_le_mul_of_nonneg_left (m i 0).2 p).trans
      (by rw [←Rat.cast_mul];exact Rat.cast_le.mpr (le_max_right _ _))
  apply (add_le_add z (point_bound m b d i)).trans
  rw [←Rat.cast_add]
  apply Rat.cast_le.mpr
  change linear3 C a b d i ≤ _
  fin_cases i <;> simp [sup3,le_max_iff]

def Z (v : View) (Q : Solid) (t w : ℝ) (i : Vertex) :=
  mappedY v Q i+(R:ℝ)*t*Q i 0 + w

lemma endpoints (k : Enclosed N C Q) (m : test B C v t w) (n : v.k ≠ 0)
    (e : Pattern) : constraint (endpoint (lowX B v) (highX B v) e)
      (Diamond9.ht B v) (mappedX v Q) (Z v Q t w) := by
  intro i j s u
  have sel : pair v e = e := by funext i; simp [pair,n]
  have l : (L B v e i:ℝ) = endpoint (lowX B v) (highX B v) e i/Diamond9.ht B v i := by
    rw [L,Rat.cast_div,pick_eq,sel,Diamond9.ht]
  have h : (U B v e j:ℝ) = (1-endpoint (lowX B v) (highX B v) e j)/Diamond9.ht B v j := by
    rw [U,Rat.cast_div,Rat.cast_sub,Rat.cast_one,pick_eq,sel,Diamond9.ht]
  rw [←l,←h]
  let a := L B v e i
  let b := U B v e j
  have r := (Rat.cast_le (K:=ℝ)).mpr (m e i j)
  have x := support3 k (R*a*t) (R*(a*(-v.e*v.b)-v.a)) (R*(a*(v.e*v.a)-v.b)) s
  have y := support3 k (R*b*t) (R*(b*(-v.e*v.b)+v.a)) (R*(b*(v.e*v.a)+v.b)) u
  dsimp only [left3,right3] at r
  unfold a at x; unfold b at y
  push_cast at r x y
  unfold Z mappedX mappedY
  linarith only [r,x,y]

theorem host_fit (h : Enclosed N B P) (a : valid B v) (n : v.k ≠ 0)
    (k : Enclosed N C Q) (m : test B C v t w) :
    ∃ dx : ℝ, ∀ i, (mappedX v Q i + dx, Z v Q t w i) ∈ panel P axis (tilt v) := by
  have b (i : Bool) : lowX B v i ≤ P (pole v i) 0 ∧ P (pole v i) 0 ≤ highX B v i := h _ _
  have f := extend (a:=fun i => P (pole v i) 0) b (endpoints k m n)
  obtain ⟨dx,d⟩ := (interval _ _ _ _).mp f
  obtain ⟨j,l⟩ := base_points h v
  have c := apices h a
  refine ⟨dx,fun i => ?_⟩
  rcases le_or_gt 0 (Z v Q t w i) with y|y
  · exact top (convex_convexHull ℝ _) j l (c false) (Rat.cast_pos.mpr a.2.2.2.2.1) y (d false i)
  exact bottom (convex_convexHull ℝ _) j l (c true)
    (Rat.cast_lt_zero.mpr (a.2.2.2.2.2 n)) y.le (d true i)

#print axioms host_fit
end
end Five.Lift10
