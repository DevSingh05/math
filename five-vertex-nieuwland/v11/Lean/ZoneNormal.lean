import ZoneOrder

/-! A reduced region of normalized representatives. Both the number
and the implication on the equality shape hold for all ties. -/
noncomputable section
namespace Five.Zone
open Tetra FourVertex Meter Real Passage5
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

variable {X Y Z : Rod.Data}

lemma height_bound (s : Standard X Y Z) (lo : X 2 ≤ 1/2) : Y 2 ≤ 0.867 := by
  obtain ⟨_,x,_,y,_,z,_,_,_,diam⟩ := s
  have g := diam 2 1
  rw [x,y,z,sub_zero,sub_zero] at g
  nlinarith only [lo,g,sq_nonneg (Z 2),sq_nonneg (X 2-1/2)]

lemma normal_info (m : Standard X Y Z) (p : 0 < Y 2)
    (f : Full (Flat.geom X Y Z)) (lo : number (hull (Flat.geom X Y Z)) < 1.0073) :
    1/260 < Y 2 ∧ ∃ i, 1/530 ≤ |Z i| := by
  have reduce : 1/260 < Y 2 ∧ ∃ i, Y 2 /260 < |Z i| := by
    obtain ⟨x0,x1,y0,y1,z0,z1,_,bounds,disk,d⟩ := m
    constructor
    · by_contra! s
      exact lo.not_ge (Rod.Seven.exclude X Y Z x0 x1 y0 y1 z0 z1 p
        (fun i => (bounds i).1) (fun i => (bounds i).2) s disk f)
    · by_contra! s
      apply lo.not_ge
      refine FlatAlt.small_thickness X Y Z (X 2) (Y 2) x0 y0 x1 y1 rfl rfl p ?_ ?_ f
      · intro i j;linarith [d i j,sq_nonneg (Z i-Z j)]
      · intro i j;linarith [abs_le.mp (s i),abs_le.mp (s j)]
  exact ⟨reduce.1,Radial.thickness m reduce.1 reduce.2 f lo⟩

lemma region (m : Standard X Y Z) (p : 0 < Y 2)
    (f : Full (Flat.geom X Y Z)) (lo : number (hull (Flat.geom X Y Z)) < 1.0073)
    (small : X 2 ≤ 1/2) (pair : |Z 4| ≤ Z 3) :
    Reduced (Cells.vec X Y Z) ∧
      Metric.closedBall (Box7.centroid (Flat.geom X Y Z)) (1/7000) ⊆ hull (Flat.geom X Y Z) := by
  obtain ⟨hp,thick⟩ := normal_info m p f lo
  have w := m.2.2.2.2.2.2.2.1
  have r := m.2.2.2.2.2.2.2.2.1
  have z : 1/530 ≤ Z 3 := by
    obtain ⟨i,h⟩ := thick
    obtain ⟨_,_,_,_,z0,z1,z2,_⟩ := m
    fin_cases i
    · norm_num [z0] at h
    · norm_num [z1] at h
    · norm_num [z2] at h
    · have pos := (abs_nonneg _).trans pair
      change 1/530 ≤ |Z 3| at h
      rwa [abs_of_nonneg pos] at h
    · exact le_trans h pair
  refine ⟨⟨?_,⟨(w 2).1,small⟩,⟨hp.le,height_bound m small⟩,w 3,w 4,z,pair,r 3,r 4⟩,?_⟩
  · refine ⟨Cells.size X Y Z m,hp.le,?_,?_⟩
    · rw [(Cells.ix_vec X Y Z m).2.2];exact thick
    · rw [Cells.chart X Y Z m]
      intro i j
      apply le_of_sq_le_sq _ zero_le_one
      rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three,one_pow]
      simp only [Real.dist_eq,sq_abs]
      exact m.2.2.2.2.2.2.2.2.2 i j
  · exact Radon5.ball_control m hp thick (fun _ => 1/5)
      (by norm_num [Fin.sum_univ_five]) 1 zero_lt_one (fun _ => le_rfl)

theorem normalize {P : Solid} (h : Full P) (lo : number (hull P) < 1.0073) :
    ∃ x, Reduced x ∧ number (hull (Cells.geom x)) = number (hull P) ∧
      (SameShape (Cells.geom x) → SameShape P) ∧
      Metric.closedBall (Box7.centroid (Cells.geom x)) (1/7000) ⊆ hull (Cells.geom x) := by
  obtain ⟨Q,s,a,l,p⟩ := ordered h lo
  let X := fun i => Q i 0
  let Y := fun i => Q i 1
  let Z := fun i => Q i 2
  have m : Standard X Y Z := standard s a
  have eq : Flat.geom X Y Z = Q := by
    funext i;ext j;fin_cases j <;> rfl
  obtain ⟨r,b⟩ := region m a.pos (by rw [eq];exact s.full)
    (by rw [eq,s.eq];exact lo) l p
  refine ⟨_,r,?_⟩
  rw [Cells.chart X Y Z m]
  exact ⟨by rw [eq,s.eq],by rw [eq];exact s.back,b⟩
#print axioms normalize
end Five.Zone
