import GlobalAttempt
noncomputable section
namespace Five.Shadow9
open Tetra Tetra.Expansion FourVertex Set Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

lemma blend (x y a b : Plane) (u v : ℝ) (s : u+v=1) :
    area (u • x + v • y) a b = u*area x a b + v*area y a b := by
  simp only [area,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination (a.2*b.1-a.1*b.2)*s

lemma cycle (x y z : Plane) : area x y z = area y z x := by unfold area;ring

lemma extend {p : Vertex → Plane} {m : ℝ} {y z : Plane}
    (h : ∀ i, |area (p i) y z| ≤ m) {x : Plane} (u : x ∈ convexHull ℝ (range p)) :
    |area x y z| ≤ m := by
  have cv : Convex ℝ {x | |area x y z| ≤ m} := by
    intro a ha b hb v w pv pw s
    change |area a y z| ≤ m at ha
    change |area b y z| ≤ m at hb
    change |area _ y z| ≤ m
    rw [blend _ _ _ _ _ _ s]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg pv,abs_of_nonneg pw]
    calc
      _ ≤ v*m+w*m := add_le_add (mul_le_mul_of_nonneg_left ha pv) (mul_le_mul_of_nonneg_left hb pw)
      _ = m := by rw [←add_mul,s,one_mul]
  exact convexHull_min (range_subset_iff.mpr h) cv u

lemma inside {p : Vertex → Plane} {m : ℝ}
    (h : ∀ i j k, |area (p i) (p j) (p k)| ≤ m) {x y z : Plane}
    (a : x ∈ convexHull ℝ (range p)) (b : y ∈ convexHull ℝ (range p))
    (c : z ∈ convexHull ℝ (range p)) : |area x y z| ≤ m := by
  refine extend (fun i => ?_) a
  rw [cycle]
  refine extend (fun j => ?_) b
  rw [cycle]
  refine extend (fun k => ?_) c
  exact h k i j

def wedge (x y : Space) : Space :=
  !₂[x 1*y 2 - x 2*y 1, x 2*y 0 - x 0*y 2, x 0*y 1 - x 1*y 0]

lemma dot (a b : Space) : ⟪a,b⟫ = a 0*b 0+a 1*b 1+a 2*b 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  ring

lemma lagrange (a b : Space) :
    ‖wedge a b‖^2 = ‖a‖^2*‖b‖^2-⟪a,b⟫^2 := by
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
  simp only [dot]
  simp [wedge]
  ring

lemma unit {a b : Space} (h : Ortho2 a b) : ‖wedge a b‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [lagrange,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,h.1,h.2.1,h.2.2]
  norm_num

def vec (P : Solid) (i j k : Vertex) := wedge (P j-P i) (P k-P i)

lemma view (P : Solid) (i j k : Vertex) (a b : Space) :
    area (shot a b (P i)) (shot a b (P j)) (shot a b (P k)) =
      ⟪wedge a b,vec P i j k⟫ := by
  simp [shot,area,dot,vec,wedge]
  ring

lemma shadow_limit {P : Solid} {m : ℝ} (h : ∀ i j k, ‖vec P i j k‖ ≤ m)
    {a b : Space} (f : Ortho2 a b) (i j k) :
    |area (shot a b (P i)) (shot a b (P j)) (shot a b (P k))| ≤ m := by
  rw [view]
  exact (abs_real_inner_le_norm _ _).trans (by rw [unit f,one_mul];exact h i j k)

lemma growth (x y z t : Plane) (s : ℝ) :
    area (s • x + t) (s • y + t) (s • z + t) = s^2*area x y z := by
  simp only [area,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem barrier {P : Solid} {m s : ℝ} {a b c d : Space} {t : Plane}
    (h : ∀ i j k, ‖vec P i j k‖ ≤ m)
    (f : Ortho2 a b) (bnd : ∀ i, s • shot c d (P i)+t ∈ panel P a b) (i j k) :
    s^2 * |⟪wedge c d,vec P i j k⟫| ≤ m := by
  have w := inside (shadow_limit h f) (bnd i) (bnd j) (bnd k)
  rwa [growth,view,abs_mul,abs_of_nonneg (sq_nonneg s)] at w
#print axioms barrier
end Five.Shadow9
