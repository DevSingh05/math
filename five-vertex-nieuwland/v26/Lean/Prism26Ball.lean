import Need26Cell
/-! The hull contains the sum of three fifths of its equator and
two fifths of the pole segment. This gives a fixed-radius ball even
when the crossing and the height split are unconstrained. -/
noncomputable section
namespace Five.Prism26Ball
open Tetra FourVertex Real Metric
open Oblique14 (family)
open Need26 (point)
set_option maxRecDepth 24000
set_option maxHeartbeats 5400000

/-- Weighted mean of the equator centroid and the pole midpoint. -/
def center (J : Plane) (r : ℝ) : Space :=
  !₂[3/10+2/5*J.1,433/2500+2/5*J.2,(1-2*r)*(433/2500)]

lemma sloping {x y z : ℝ} (h : x^2+y^2+z^2≤(433/2500)^2) :
    0 ≤ 1/5-x-250/433*y := by
  have f : (x+250/433*y)^2≤(1/5)^2 := by
    linarith only [h,sq_nonneg (250/433*x-y),sq_nonneg z]
  linarith only [f,sq_nonneg (x+250/433*y-1/5)]

theorem prism (J : Plane) (r : ℝ) :
    closedBall (center J r) (433/2500) ⊆ hull (point (433/500) J r) := by
  intro p hp
  let x := p 0-center J r 0
  let y := p 1-center J r 1
  let z := p 2-center J r 2
  have bound : x^2+y^2+z^2≤(433/2500)^2 := by
    have k := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hp) 2
    rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_three] at k
    simpa only [x,y,z,Real.dist_eq,sq_abs] using k
  have y0 : |y|≤433/2500 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs];linarith only [bound,sq_nonneg x,sq_nonneg z]
  have z0 : |z|≤433/2500 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs];linarith only [bound,sq_nonneg x,sq_nonneg y]
  let f : Vertex → ℝ := ![1/5-x-250/433*y,1/5+x-250/433*y,1/5+500/433*y,
    1/5-500/433*z,1/5+500/433*z]
  have tot : ∑ i,f i=1 := by norm_num [Fin.sum_univ_five,f];ring
  have nn : ∀ i ∈ Finset.univ,0≤f i := by
    intro i _
    fin_cases i
    · exact sloping bound
    · simpa [f] using sloping (x:=-x) (y:=y) (z:=z) (by rw [neg_sq];exact bound)
    · change 0 ≤ 1/5+500/433*y
      linarith only [abs_le.mp y0]
    · change 0 ≤ 1/5-500/433*z
      linarith only [abs_le.mp z0]
    change 0 ≤ 1/5+500/433*z
    linarith only [abs_le.mp z0]
  have eq : ∑ i,f i • point (433/500) J r i=p := by
    ext i
    fin_cases i <;> norm_num [Fin.sum_univ_five,f,point,family,x,y,z,center] <;> ring
  rw [←eq]
  exact (convex_convexHull ℝ _).sum_mem nn tot (fun i _ =>
    subset_convexHull _ _ (Set.mem_range_self i))

theorem transfer_strong (J : Plane) (r : ℝ) {Q : Solid}
    (gain : 1.008 ≤ number (hull (point (433/500) J r)))
    (near : dist Q (point (433/500) J r) ≤ 0.00006668) :
    Origin.scale < number (hull Q) := by
  have sub := prism J r
  have full := Radial.full (by norm_num : (0:ℝ)<433/2500) sub
  have p : (0:ℝ)<0.000385 := by norm_num
  have t : (0.000385:ℝ)<1 := by norm_num
  have lim : (1.00722382535:ℝ)*(1+0.000385)/(1-0.000385) < 1.008 := by norm_num
  have u : dist Q (point (433/500) J r)<0.000385*(433/2500) := by linarith only [near]
  obtain ⟨a,d⟩ := Bracket.persist p t (ball_subset_closedBall.trans sub) u
  have fq := Bracket.inflate (sub_pos.mpr t) full a
  have v := Bracket.nested full (by linarith) (by linarith) a d
    (by norm_num : (0:ℝ)<1.00722382535) (lim.trans_le gain)
  exact lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) (le_csSup (bdd fq) v)

theorem transfer (J : Plane) (r : ℝ) {Q : Solid}
    (gain : 1.008 ≤ number (hull (Need26.point (433/500) J r)))
    (near : dist Q (Need26.point (433/500) J r) ≤ 0.000064) :
    Origin.scale < number (hull Q) :=
  transfer_strong J r gain (by linarith only [near])

#print axioms prism
#print axioms transfer_strong
#print axioms transfer
end Five.Prism26Ball
