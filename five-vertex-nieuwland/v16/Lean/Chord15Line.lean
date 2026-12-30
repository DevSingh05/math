import Passage14
/-! The pole line can pierce the triangle beyond either pole.
Only intersection of the infinite line with the closed triangle is used. -/
noncomputable section
namespace Five.Chord15
open Tetra FourVertex Tetra.Expansion Real
open scoped RealInnerProductSpace
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

def base : Finset Vertex := {0,1,2}
def Meets (P : Solid) := ∃ t : ℝ, P 3 + t • (P 4-P 3) ∈
  convexHull ℝ (P '' (↑base : Set Vertex))

lemma transfer {P : Solid} (m : Meets P) {n u : Space} {D : ℝ}
    (axis : P 4-P 3 = D • n) (ort : ⟪u,n⟫=0) {r : ℝ}
    (f : ∀ i ∈ base, ⟪u,P i⟫ ≤ r) (i : Vertex) : ⟪u,P i⟫ ≤ r := by
  obtain ⟨t,ht⟩ := m
  have cv : Convex ℝ {z : Space | ⟪u,z⟫ ≤ r} := by
    intro x hx y hy a b ha hb ab
    change ⟪u,x⟫ ≤ r at hx
    change ⟪u,y⟫ ≤ r at hy
    change ⟪u,a • x+b • y⟫ ≤ r
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
      congrArg (fun x => x*r) ab]
  have sub : convexHull ℝ (P '' (↑base : Set Vertex)) ⊆ {z : Space | ⟪u,z⟫ ≤ r} :=
    convexHull_min (by rintro _ ⟨j,hj,rfl⟩;exact f j hj) cv
  have p : ⟪u,P 3+t • (P 4-P 3)⟫ ≤ r := sub ht
  simp only [axis,inner_add_right,real_inner_smul_right,ort,mul_zero,add_zero] at p
  have e : ⟪u,P 4-P 3⟫=0 := by rw [axis,real_inner_smul_right,ort,mul_zero]
  rw [inner_sub_right,sub_eq_zero] at e
  fin_cases i
  · exact f 0 (by decide)
  · exact f 1 (by decide)
  · exact f 2 (by decide)
  · exact p
  · exact e.trans_le p

lemma lift_span {P : Solid} (m : Meets P) {n u : Space} {D : ℝ}
    (axis : P 4-P 3 = D • n) (ort : ⟪u,n⟫=0) {r : ℝ}
    (f : ∀ i ∈ base, ∀ j ∈ base, ⟪u,P i⟫-⟪u,P j⟫ ≤ r)
    (i j : Vertex) : ⟪u,P i⟫-⟪u,P j⟫ ≤ r := by
  apply sub_le_iff_le_add.mpr
  apply transfer m axis ort
  intro k hk
  have t : ⟪-u,n⟫=0 := by rw [inner_neg_left,ort,neg_zero]
  have q : ⟪-u,P j⟫ ≤ r-⟪u,P k⟫ := by
    apply transfer m axis t
    intro l hl
    rw [inner_neg_left]
    linarith only [f k hk l hl]
  rw [inner_neg_left] at q
  linarith only [q]

lemma nonflat {P : Solid} (full : Meter.Full P) {u : Space} (unit : ⟪u,u⟫=1)
    (eq : ∀ i j, ⟪u,P i⟫-⟪u,P j⟫ ≤ 0) : False := by
  have cv : Convex ℝ {z : Space | ⟪u,z⟫ = ⟪u,P 0⟫} := by
    intro x hx y hy a b _ _ ab
    change ⟪u,x⟫ = ⟪u,P 0⟫ at hx
    change ⟪u,y⟫ = ⟪u,P 0⟫ at hy
    change ⟪u,a • x+b • y⟫ = ⟪u,P 0⟫
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hx,hy,←add_mul,ab,one_mul]
  have sub : hull P ⊆ {z : Space | ⟪u,z⟫ = ⟪u,P 0⟫} := by
    refine convexHull_min (Set.range_subset_iff.mpr ?_) cv
    intro i
    exact le_antisymm (sub_nonpos.mp (eq i 0)) (sub_nonpos.mp (eq 0 i))
  obtain ⟨x,hx⟩ := full
  obtain ⟨r,p,e⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have z : ⟪u,x⟫ = ⟪u,P 0⟫ := sub (interior_subset hx)
  have un : ‖u‖=1 := by
    rw [real_inner_self_eq_norm_sq] at unit
    nlinarith [norm_nonneg u]
  have d : x+(r/2) • u ∈ Metric.ball x r := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,un,
      abs_of_pos (half_pos p)]
    linarith
  have y : ⟪u,x+(r/2) • u⟫=⟪u,P 0⟫ := sub (e d)
  rw [inner_add_right,real_inner_smul_right,unit,z] at y
  linarith
#print axioms lift_span
#print axioms nonflat
end Five.Chord15
