import Search14Sharp
/-! Failure of interpolation at the proposed enlargement, despite a
strictly larger available fit throughout the surrounding region. -/
noncomputable section
namespace Five.Search14
open Tetra FourVertex Cells Box7 Box7.Pack Atlas
set_option maxHeartbeats 5300000
set_option maxRecDepth 35000

theorem extreme {x : Cells.E} (h : Cam.region box x) : Passage5.Extreme (geom x) := by
  have m := Cam.near_mem h
  have chk : ∀ i : Vertex, ∃ l : Fin 3,
      (∀ j : Fin 4, gridQ N box.hi (i.succAbove j) l < gridQ N box.lo i l) ∨
      (∀ j : Fin 4, gridQ N box.hi i l < gridQ N box.lo (i.succAbove j) l) := by decide +kernel
  intro i n
  obtain ⟨l,r⟩ := chk i
  let f := EuclideanSpace.proj (𝕜:=ℝ) l
  rcases r with p|p
  · have v (j : Fin 4) : f (geom x (i.succAbove j)) < f (geom x i) :=
      ((m _ _).2.trans_lt (Rat.cast_lt.mpr (p j))).trans_le (m i l).1
    have g : body (geom x ∘ i.succAbove) ⊆ {y | f y < f (geom x i)} :=
      convexHull_min (Set.range_subset_iff.mpr v) (convex_halfSpace_lt f.toLinearMap.isLinear _)
    exact (lt_irrefl (f (geom x i))) (g n)
  have v (j : Fin 4) : f (geom x i) < f (geom x (i.succAbove j)) :=
    ((m i l).2.trans_lt (Rat.cast_lt.mpr (p j))).trans_le (m _ l).1
  have g : body (geom x ∘ i.succAbove) ⊆ {y | f (geom x i) < f y} :=
    convexHull_min (Set.range_subset_iff.mpr v) (convex_halfSpace_gt f.toLinearMap.isLinear _)
  exact (lt_irrefl (f (geom x i))) (g n)

lemma bands {x : Cells.E} (h : Cam.region box x) (i : Fin 8) :
    (box.lo i : ℝ)/1000000000000 ≤ x i ∧ x i ≤ (box.hi i : ℝ)/1000000000000 := by
  constructor <;> linarith only [h i]

theorem region {x : Cells.E} (h : Cam.region box x) :
    Passage5.Extreme (geom x) ∧ Twin11.success (geom x) ∧
    (x 0-1)^2+(x 1)^2 < (x 0)^2+(x 1)^2 ∧ (x 0)^2+(x 1)^2 < 1 ∧
    x 3 < x 6 ∧ 0<x 4 ∧ x 7 < 0 ∧ x 4 < -x 7 := by
  have g := bands h
  have a := g 0
  have b := g 1
  have c := g 3
  have d := g 4
  have e := g 6
  have f := g 7
  norm_num [box] at a b c d e f
  refine ⟨extreme h, clear x h, by linarith only [a],?_,by linarith,by linarith,
      by linarith,by linarith⟩
  nlinarith only [a,b]

def overInside (a h u v : ℝ) : Prop :=
  0<v ∧ a*v<h*u ∧ (1-a)*v < h*(1-u)

lemma triangle {a h u v : ℝ} (pa : 0≤a ∧ a≤1) (ph : 0.84≤h)
    (pu : 0.48≤u ∧ u≤0.52) (pv : 0<v ∧ v≤0.30) : overInside a h u v := by
  have hv := mul_le_of_le_one_left pv.1.le pa.2
  have gv := mul_le_of_le_one_left pv.1.le (show 1-a ≤ 1 by linarith only [pa])
  have hu := mul_le_mul ph pu.1 (by norm_num) (by linarith only [ph])
  have gu := mul_le_mul ph (show 0.48 ≤ 1-u by linarith only [pu]) (by norm_num) (by linarith only [ph])
  exact ⟨pv.1,by linarith only [hv,pv.2,hu],by linarith only [gv,pv.2,gu]⟩

theorem offset {x : Cells.E} (h : Cam.region box x) :
    overInside (x 0) (x 1) (x 2) (x 3) ∧ overInside (x 0) (x 1) (x 5) (x 6) ∧
    x 2<1/2 ∧ x 0^2+x 1^2-x 0 < 2*x 1*x 6 := by
  have a := bands h 0
  have b := bands h 1
  have c := bands h 2
  have d := bands h 3
  have e := bands h 5
  have f := bands h 6
  norm_num [box] at a b c d e f
  have t := @triangle (x 0) (x 1)
  have low : 0.848*0.288 ≤ x 1*x 6 :=
    mul_le_mul (by linarith only [b]) (by linarith only [f]) (by norm_num) (by linarith only [b])
  refine ⟨t (by constructor <;> linarith) (by linarith) (by constructor <;> linarith)
    (by constructor <;> linarith), t (by constructor <;> linarith) (by linarith)
    (by constructor <;> linarith) (by constructor <;> linarith), by linarith, ?_⟩
  nlinarith only [a,b,low]

#print axioms offset

theorem on_segment {t : ℝ} (k : 0.49 ≤ t ∧ t ≤ 0.51) : Cam.region box (profile t) := by
  intro i
  fin_cases i <;> norm_num [profile,box]
  constructor <;> linarith only [k]

theorem separation :
    (∀ t : ℝ, 0.49 ≤ t ∧ t ≤ 0.51 → Passage5.Extreme (solid t) ∧
        Twin11.success (solid t)) ∧
    reaches 0.49 Origin.scale ∧ reaches 0.51 Origin.scale ∧
    ¬ reaches 0.50 Origin.scale ∧
    ¬ Convex ℝ {t : ℝ | reaches t Origin.scale} := by
  have a : 1.004 ≤ Origin.scale := by linarith only [Origin.scale_interval.1]
  have b : Origin.scale ≤ 1.00726 := by linarith only [Origin.scale_interval.2]
  obtain ⟨l,r,n⟩ := gap a b
  exact ⟨fun _ h => ⟨extreme (on_segment h),entire h⟩,l,r,n,nonconvex a b⟩
#print axioms separation
#print axioms region
end Five.Search14
