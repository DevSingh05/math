import FiniteFive

/-! Rational coverage by shared directional corners. The minimizing
endpoint of each host coordinate depends only on the separating
functional and the camera. Eight host patterns suffice for all vertices
at once. The eight plug patterns can be chosen independently. -/
namespace Five.CornerHull
open Tetra Box7 Box7.Pack
open scoped RealInnerProductSpace
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

abbrev Choice := Fin 3 → Bool

def corner (n : ℕ) (B : Box) (b : Choice) (j : Vertex) (k : Fin 3) : ℚ :=
  if b k then gridQ n B.hi j k else gridQ n B.lo j k

def ok (n : ℕ) (B : Box) (r : ℚ) (c : RCard) : Prop :=
  orthoQ c.a c.b ∧ orthoQ c.c c.d ∧
  ∀ (b d : Choice) (i : Vertex),
    signsQ (fun j => shotQ c.a c.b (corner n B b j))
      (r • shotQ c.c c.d (corner n B d i) + c.offset)

instance (n : ℕ) (B : Box) (r : ℚ) (c : RCard) : Decidable (ok n B r c) := by
  unfold ok
  infer_instance

noncomputable section

def Enclosed (n : ℕ) (B : Box) (P : Solid) : Prop :=
  ∀ i k, (gridQ n B.lo i k : ℝ) ≤ P i k ∧ P i k ≤ (gridQ n B.hi i k : ℝ)

variable {n : ℕ} {B : Box} {P : Solid} {r : ℚ} {c : RCard}

private lemma decompose (f : Plane →ₗ[ℝ] ℝ) (x : Plane) :
    f x = f (1,0)*x.1 + f (0,1)*x.2 := by
  calc
    _ = f (x.1 • ((1,0):Plane) + x.2 • ((0,1):Plane)) := by congr 1;ext <;> simp
    _ = _ := by rw [map_add,map_smul,map_smul]; simp only [smul_eq_mul];ring

private lemma linear (f : Plane →ₗ[ℝ] ℝ) (a b p : Space) :
    f (shot a b p) = ∑ k, (f (1,0)*a k + f (0,1)*b k) * p k := by
  rw [decompose f]
  simp [shot,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  ring

private lemma endpoint (h : Enclosed n B P) (f : Plane →ₗ[ℝ] ℝ) (a b : Space) :
    ∃ v : Choice, ∀ i, f (shot a b (embed (corner n B v i))) ≤ f (shot a b (P i)) := by
  let coeff := fun k => f (1,0)*a k + f (0,1)*b k
  let v : Choice := fun k => decide (coeff k < 0)
  refine ⟨v,?_⟩
  intro i
  rw [linear,linear]
  apply Finset.sum_le_sum
  intro k _
  have eval : embed (corner n B v i) k = (corner n B v i k : ℝ) := by fin_cases k <;> rfl
  rw [eval]
  change coeff k*(corner n B v i k : ℝ) ≤ coeff k*P i k
  unfold corner
  by_cases q : coeff k < 0
  · rw [ite_eq_left (show v k = true from decide_eq_true q)]
    exact mul_le_mul_of_nonpos_left (h i k).2 q.le
  · rw [ite_eq_right (show v k ≠ true by simpa [v] using q)]
    exact mul_le_mul_of_nonneg_left (h i k).1 (le_of_not_gt q)

theorem real_sound (h : Enclosed n B P) (test : ok n B r c) :
    Witness P (r:ℝ) := by
  obtain ⟨a,b,checks⟩ := test
  refine ⟨_,_,_,_,transQ c.offset,(orthoQ_iff _ _).mp a,(orthoQ_iff _ _).mp b,?_⟩
  intro i
  by_contra miss
  obtain ⟨f,t,host,plug⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((Set.finite_range _).isCompact_convexHull ℝ).isClosed miss
  obtain ⟨u,hu⟩ := endpoint h f.toLinearMap (embed c.a) (embed c.b)
  obtain ⟨v,hv⟩ := endpoint h ((-(r:ℝ)) • f.toLinearMap) (embed c.c) (embed c.d)
  let H := fun j => shot (embed c.a) (embed c.b) (embed (corner n B u j))
  have sub : convexHull ℝ (Set.range H) ⊆ {z | f z ≤ t} := by
    apply convexHull_min _ (convex_halfSpace_le f.toLinearMap.isLinear _)
    rintro _ ⟨j,rfl⟩
    exact (hu j).trans (host _ (Five.corner (P:=P) (a:=embed c.a) (b:=embed c.b) j)).le
  have inner := inside_of_signs ((signsQ_iff _ _).mp (checks u v i))
  simp only [transQ_affine,shotQ_cast] at inner
  have upper : f ((r:ℝ) • shot (embed c.c) (embed c.d) (embed (corner n B v i)) +
    transQ c.offset) ≤ t := sub inner
  have lower := hv i
  change -(r:ℝ)*f (shot (embed c.c) (embed c.d) (embed (corner n B v i))) ≤
    -(r:ℝ)*f (shot (embed c.c) (embed c.d) (P i)) at lower
  rw [map_add,map_smul,smul_eq_mul] at upper plug
  linarith only [lower,upper,plug]

theorem sound {q : Node} (h : InBox q B) (test : ok n B r c) :
    Witness (Cells.geom (Cells.grid n q)) (r:ℝ) := by
  apply real_sound _ test
  intro i k
  rw [←gridQ_cast]
  have e : embed (gridQ n q i) k = (gridQ n q i k : ℝ) := by fin_cases k <;> rfl
  rw [e]
  obtain ⟨a,b⟩ := point_has n h i k
  exact ⟨Rat.cast_le.mpr a,Rat.cast_le.mpr b⟩
#print axioms real_sound
#print axioms sound
end
end Five.CornerHull
