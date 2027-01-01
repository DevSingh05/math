import Join17
/-! Overlap the enlarged certificate with the coarser height ranges. -/
noncomputable section
namespace Five.Tip17
open Tetra FourVertex Box7 Box7.Pack Cells Trial16
set_option maxHeartbeats 10000000
set_option maxRecDepth 35000

lemma bridge {x : Cells.E} (a : allowed x) (s : small x) (lo : 0.8657824≤x 1)
    (hi : x 1 ≤ 0.8659354) (left : x 0 ≤ 1/2) : Twin11.success (geom x) := by
  have apex : (499579341004:ℝ) ≤ 1000000000000*x 0 := by
    by_contra! k
    nlinarith only [a.2.1,lo,k,sq_nonneg (x 0-0.499579341004),
      pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.8657824) lo 2]
  have lim (i : Fin 8) (p : i≠0) (q : i≠1) :
      |1000000000000*x i-center i|≤10000000 := by
    rw [anchor,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1000000000000)]
    linarith only [s i p q]
  rcases le_total (1000000000000*x 0) 499969625000 with l|l
  · apply Wing.widen2
    intro i
    by_cases e : i=0
    · subst i;norm_num [Wing.wing,center];constructor <;> linarith only [apex,l]
    by_cases f : i=1
    · subst i;norm_num [Wing.wing,center];constructor <;> linarith only [lo,hi]
    have v := abs_le.mp (lim i e f)
    norm_num [Wing.wing,e,f];constructor <;> linarith only [v]
  apply win2
  intro i
  by_cases e : i=0
  · subst i;norm_num [slab,center];constructor <;> linarith only [left,l]
  by_cases f : i=1
  · subst i;norm_num [slab,center];constructor <;> linarith only [lo,hi]
  have v := abs_le.mp (lim i e f)
  norm_num [slab,f];constructor <;> linarith only [v]

theorem lowerBand {x : Cells.E} (a : allowed x) (s : small x) (lo : 0.8657824≤x 1)
    (hi : x 1 ≤ 0.8659354) : 1.00722384≤number (hull (geom x)) := by
  rcases le_total (x 0) (1/2) with b|b
  · exact (bridge a s lo hi b).2.1
  rw [←reflected x]
  have p : 1-mirror x 0=x 0 := by simp [mirror]
  have q : mirror x 1=x 1 := rfl
  have h : mirror x 0≤1/2 := by change 1-x 0≤1/2;linarith
  have k : allowed (mirror x) := by
    refine ⟨a.2.1,?_,a.2.2⟩
    rw [p,q];exact a.1
  exact (bridge k (flip s) lo hi h).2.1

theorem all {x : Cells.E} (a : allowed x) (s : small x) : rigid (geom x) := by
  rcases le_total 0.8659954 (x 1) with h|h
  · exact upper a s h
  have g : 1.00722384 ≤ number (hull (geom x)) := by
    rcases le_total 0.8659354 (x 1) with u|u
    · exact middle a s u h
    rcases le_total 0.8657824 (x 1) with v|v
    · exact lowerBand a s v u
    apply Trial16.lower a _ (by linarith)
    intro i p q
    have k := s i p q
    exact le_min (by linarith only [k]) (by linarith only [v,k])
  exact Shape13.trivial_rigid (lt_of_lt_of_le (by linarith only [Origin.scale_interval.2]) g)
#print axioms lowerBand
#print axioms all
end Five.Tip17
